"""Compare freshly built fixtures in a temporary project. Requires Python 3 and Lake 4.35.0-rc3."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CONFIG = Path("src/Challenge/comparator.json")
NAME = "LaverReflection.pa_equivalence"
WEAK = "PA (Form.imp (Form.and LT RFN) RFN)"
PROFILE = "leanprover/lean4:v4.35.0-rc3"

# The same root constants as the rc3 exporter, plus the named goal and whitelist.
ROOTS = """Quot Quot.mk Quot.lift Quot.ind
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()


def run(directory, *command, output=None):
    return subprocess.run(command, cwd=directory, check=True, stdout=output)


def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(data, encoding="utf8")


def fixture(source, changed):
    # Use the actual project calculus. Only the independent formula builders
    # are reproduced here. The candidate never imports the Challenge.
    definitions = source[source.index("namespace LaverReflection\n"):source.index("/-- Open challenge.")]
    header = "import LT.PA\nimport LT.LTForm\n\n"
    if changed:
        definitions = definitions[:definitions.index("def RFN :")] + "def RFN : Form 0 := LT\n\n"
        goal = "PA (Form.iff LT RFN)"
        proof = """exact Proof.pair (Proof.intro (Proof.hyp (List.Mem.head _)))
    (Proof.intro (Proof.hyp (List.Mem.head _)))"""
    else:
        goal = WEAK
        proof = "exact Proof.intro (Proof.snd (Proof.hyp (List.Mem.head _)))"
    return header + definitions + f"""theorem pa_equivalence : {goal} := by
  {proof}

set_option maxHeartbeats 2000000 in
example : LT = Laver.Arith.ltSentence := by rfl

#print axioms pa_equivalence
end LaverReflection
"""


def compare(directory, config, args, test):
    run(directory, "lake", "build", config["challenge_module"], config["solution_module"])
    cmd = ["lake", "comparator", "--config", str(CONFIG)]
    if args.exports:
        for role in ("challenge", "solution"):
            export = directory / (role + ".ndjson")
            with export.open("wb") as stream:
                run(directory, "lake", "env", "leanexport", config[role + "_module"], "--",
                    *ROOTS, *config["theorem_names"], *config["permitted_axioms"], output=stream)
            cmd.extend(["--" + role + "-from-export", export.name])
    if test == "control" and args.trusted_local_control:
        cmd.append("--inadvisably-no-sandbox")
    result = subprocess.run(cmd, cwd=directory, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(f"{test} (comparator exit {result.returncode})\n{result.stdout}", flush=True)
    if test == "control":
        if result.returncode != 0 or "Lean default kernel accepts" not in result.stdout:
            raise SystemExit("Matching weak control did not pass kernel replay")
        return
    expected = ("Challenge and solution theorem statement do not match: " + repr(NAME)
                if test == "weakened" else
                "Const does not match between challenge and target 'LaverReflection.RFN'")
    if result.returncode != 1 or expected not in result.stdout:
        raise SystemExit("Expected an explicit mismatch, not a build or environment error")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", action="store_true",
                        help="compare local exports made from the two freshly built modules")
    parser.add_argument("--control", action="store_true",
                        help="also compare the same weak theorem on both sides")
    parser.add_argument("--trusted-local-control", action="store_true",
                        help="disable bwrap only for the matching control in a trusted checkout")
    args = parser.parse_args()
    if args.trusted_local_control and not args.control:
        parser.error("--trusted-local-control requires --control")
    config = json.loads((ROOT / CONFIG).read_text(encoding="utf8"))
    if config["theorem_names"] != [NAME] or config.get("definition_names"):
        raise SystemExit("Expected the single PA goal and no definition holes")
    source = (HERE / (config["challenge_module"] + ".lean")).read_text(encoding="utf8")
    with tempfile.TemporaryDirectory(prefix="laver-check-") as tmp:
        directory = Path(tmp)
        put(directory / "lean-toolchain", PROFILE + "\n")
        version = subprocess.check_output(["lake", "--version"], cwd=directory, text=True)
        if "Lean version 4.35.0-rc3" not in version:
            raise SystemExit("Wrong comparator version: " + version)
        print(version.strip(), flush=True)
        for name in ("lakefile.toml", "lake-manifest.json", CONFIG):
            (directory / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, directory / name)
        shutil.copytree(ROOT / "LT", directory / "LT")
        challenge = directory / "src/Challenge" / (config["challenge_module"] + ".lean")
        candidate = directory / "src/Solution" / (config["solution_module"] + ".lean")
        put(challenge, source)
        for name in ["weakened", "changed-definition"]:
            put(candidate, fixture(source, name == "changed-definition"))
            compare(directory, config, args, name)
        if args.control:
            # This control is strictly a test of the dependency interface.
            # Neither side now asks for the open equivalence.
            put(challenge, source.replace("theorem pa_equivalence : PA (Form.iff LT RFN)",
                                          "theorem pa_equivalence : " + WEAK))
            put(candidate, fixture(source, False))
            compare(directory, config, args, "control")


if __name__ == "__main__":
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    main()
