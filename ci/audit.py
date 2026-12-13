"""Build and reconcile the project inventory for the Lean workflow."""

from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import subprocess
import sys


def git(*args):
    return subprocess.check_output(["git", *args])


def inventory():
    sha = git("rev-parse", "HEAD").decode().strip()
    if sha != os.environ["GITHUB_SHA"]:
        raise ValueError(f"checkout {sha} does not match the workflow commit")
    git("diff", "--exit-code", "--quiet", "HEAD", "--", "LT", "LT.lean",
        "LTF", "LTF.lean", "Audit.lean")
    files = git("ls-files", "-z").decode().split("\0")
    modules = {}
    for path in sorted(files):
        if path not in ("LT.lean", "LTF.lean") and not (
            path.startswith(("LT/", "LTF/")) and path.endswith(".lean")
        ):
            continue
        parts = path[:-5].split("/")
        source = Path(path)
        if source.is_symlink() or not all(p.isidentifier() for p in parts):
            raise ValueError(f"unsupported module path {path!r}")
        name = ".".join(parts)
        if name in modules:
            raise ValueError(f"duplicate module {name}")
        package = ".".join(parts[:2]) if parts[0] == "LTF" and len(parts) >= 3 else parts[0]
        data = source.read_bytes()
        lines = data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))
        modules[name] = {"path": path, "package": package, "lines": lines}
    if not {"LT", "LTF"} <= modules.keys():
        raise ValueError("missing project root")
    return {"sha": sha, "modules": modules}


def require_exact(label, modules, names):
    expected = Counter(modules.keys())
    found = Counter(names)
    if expected != found:
        raise ValueError(f"{label}: missing {sorted((expected - found).elements())}, "
                         f"extra or repeated {sorted((found - expected).elements())}")


def prepare(out, data):
    modules = data["modules"]
    root = Path("Audit.lean").read_text()
    # Only generate extra imports. Package audit imports must come from the
    # driver itself, even if its commented-out lines resemble real imports.
    direct = set()
    for line in root.splitlines():
        if not line.startswith("import "):
            break
        direct.add(line.removeprefix("import "))
    for name in modules:
        if name.endswith(".Audit") and name not in direct:
            raise ValueError(f"missing root audit import {name}")
    joint = "".join(f"import {name}\n" for name in sorted(modules))
    out.mkdir(parents=True, exist_ok=True)
    (out / "inventory.json").write_text(json.dumps(data, indent=2) + "\n")
    (out / "Joint.lean").write_text(joint)
    # The audit command runs in the very environment that imports every source.
    extra = "".join(f"import {m}\n" for m in sorted(modules.keys() - direct))
    (out / "WholeAudit.lean").write_text(extra + root)


def verify(out, data):
    if data != json.loads((out / "inventory.json").read_text()):
        raise ValueError("project inventory changed during the build")
    modules = data["modules"]
    require_exact("joint import", modules, (
        line.removeprefix("import ") for line in (out / "Joint.lean").read_text().splitlines()))
    require_exact("declaration audit", modules, (out / "audited.txt").read_text().splitlines())
    # LeanChecker prints each name before joining its task. The workflow must
    # also require exit code zero from leanchecker itself, including under tee.
    replay = (out / "replay.log").read_text().splitlines()
    require_exact("kernel replay", modules, (
        line.removeprefix("replaying ") for line in replay if line.startswith("replaying ")))


def publish(out, data):
    verify(out, data)
    gates = {key: os.environ[key] for key in
             ("BUILD", "STATEMENT", "JOINT", "AUDIT", "REPLAY", "FRESH", "COMPARATOR")}
    for key, result in gates.items():
        absent = key == "COMPARATOR" and not Path("src/Solution/LaverReflectionSolution.lean").exists()
        if result != ("skipped" if absent else "success"):
            raise ValueError(f"cannot certify {key} with outcome {result}")
    totals = defaultdict(Counter)
    for row in data["modules"].values():
        totals[row["package"]].update(modules=1, lines=row["lines"])
    count = len(data["modules"])
    lines = sum(row["lines"] for row in data["modules"].values())
    sha = data["sha"]
    report = [f"## Verified project at {sha}", "",
              "| Package | Modules | Source lines |", "| --- | ---: | ---: |"]
    for package, row in sorted(totals.items()):
        report.append(f"| {package} | {row['modules']} | {row['lines']} |")
    report.extend([f"| **Total** | **{count}** | **{lines}** |", "",
                   "Git, joint imports, declaration audit and kernel replay agree.", ""])
    report.extend(f"* {name.lower()} — {result}" for name, result in gates.items())
    markdown = "\n".join(report) + "\n"
    print(markdown)
    (out / "ledger.md").write_text(markdown)
    (out / "checks.json").write_text(json.dumps({
        "sha": sha, "gates": gates, "packages": totals, "modules": count, "lines": lines
    }, indent=2) + "\n")


if __name__ == "__main__":
    action = {"prepare": prepare, "verify": verify, "publish": publish}[sys.argv[1]]
    action(Path(sys.argv[2]), inventory())
