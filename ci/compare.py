"""Compare independently compiled Lean declarations with Lake.Check, without kernel replay."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "src/Challenge"
SOLUTION = ROOT / "src/Solution"
sys.path.insert(0, str(TARGET))
from test_comparator import NAME, PROFILE, ROOTS, WEAK, fixture  # original fixtures only

EXPORTER = ROOT / ".lake/compare-exporter/.lake/build/bin/lean4export"
CHALLENGE = "LaverReflectionChallenge"
CANDIDATE = "LaverReflectionSolution"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
OK = "Lake.Check accepted the statement, its dependencies and the proof axioms."


def run(*args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, **kwargs)


def sandbox(prefix, work, writable):
    # Keep the sources, build products and exporter isolated from one another.
    # Only the per-module scratch directory is writable during compilation.
    return [
        "bwrap", "--die-with-parent", "--unshare-all", "--new-session",
        "--ro-bind", "/usr", "/usr", "--ro-bind", "/lib", "/lib",
        "--ro-bind-try", "/lib64", "/lib64", "--dev", "/dev", "--proc", "/proc",
        "--tmpfs", "/tmp", "--ro-bind", prefix, "/lean",
        "--ro-bind", ROOT / ".lake/build/lib/lean", "/project",
        "--ro-bind", EXPORTER, "/exporter",
        "--bind" if writable else "--ro-bind", work, "/work", "--chdir", "/work",
        "--clearenv", "--setenv", "PATH", "/lean/bin:/usr/bin",
        "--setenv", "LD_LIBRARY_PATH", "/lean/lib/lean:/lean/lib",
        "--setenv", "LEAN_SYSROOT", "/lean",
        "--setenv", "LEAN_PATH", "/work:/project",
        "--setenv", "LEAN_NUM_THREADS", "2", "--setenv", "HOME", "/tmp",
    ]


def export(prefix, dest, module, source):
    work = dest.with_suffix(".work")
    work.mkdir()
    (work / (module + ".lean")).write_text(source, encoding="utf-8")
    run(*sandbox(prefix, work, True), "lean", "-o", module + ".olean", module + ".lean")
    with dest.open("wb") as out:
        run(*sandbox(prefix, work, False), "/exporter", module, "--",
            *ROOTS, NAME, *AXIOMS, stdout=out)
    print(f"{module} exported {dest.stat().st_size:,} bytes", flush=True)
    return dest


def compare(case, left, right, reject=None):
    cmd = ["lean", "+" + PROFILE, "--run", "ci/CompareExports.lean", left, right]
    result = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(f"{case} (exit {result.returncode})\n{result.stdout}", flush=True)
    if reject is None:
        if result.returncode != 0 or OK not in result.stdout:
            raise SystemExit("The independent comparison failed")
    elif result.returncode != 1 or reject not in result.stdout:
        raise SystemExit("Expected an explicit rejection for " + reject)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("fixtures", "solution"))
    mode = parser.parse_args().mode
    config = json.loads((TARGET / "comparator.json").read_text(encoding="utf-8"))
    if config != {"challenge_module": CHALLENGE, "solution_module": CANDIDATE,
                  "theorem_names": ["LaverReflection.pa_equivalence"], "permitted_axioms": AXIOMS}:
        raise SystemExit("Unexpected comparator configuration")
    if NAME != config["theorem_names"][0] or PROFILE != "leanprover/lean4:v4.35.0-rc3":
        raise SystemExit("Unexpected target or comparator toolchain")
    prefix = run("lean", "--print-prefix", text=True, stdout=subprocess.PIPE).stdout.strip()
    source = (TARGET / (CHALLENGE + ".lean")).read_text(encoding="utf-8")
    if mode == "fixtures":
        run("lake", "build", "LT.PA", "LT.LTForm")
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        left = export(prefix, base / "challenge.ndjson", CHALLENGE, source)
        if mode == "solution":
            candidate = (SOLUTION / (CANDIDATE + ".lean")).read_text(encoding="utf-8")
            right = export(prefix, base / "solution.ndjson", CANDIDATE, candidate)
            compare("PA equivalence", left, right)
            return
        weak = export(prefix, base / "weak.ndjson", CANDIDATE, fixture(source, False))
        compare("weaker theorem", left, weak,
                "Challenge and solution theorem statement do not match: " + repr(NAME))
        changed = export(prefix, base / "changed.ndjson", CANDIDATE, fixture(source, True))
        compare("changed definition", left, changed,
                "Const does not match between challenge and target 'LaverReflection.RFN'")
        compare("open statement as proof", left, left, "Illegal axiom detected: 'sorryAx'")
        control = source.replace("theorem pa_equivalence : PA (Form.iff LT RFN)",
                                 "theorem pa_equivalence : " + WEAK)
        matched = export(prefix, base / "control.ndjson", CHALLENGE, control)
        compare("matching control", matched, weak)


if __name__ == "__main__":
    main()
