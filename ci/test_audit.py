"""Regression tests for the CI inventory, joint imports and declaration audit."""

import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import audit


class WorkflowTest(unittest.TestCase):
    def test_workflows_do_not_invoke_kernel_replay(self):
        directory = Path(__file__).resolve().parents[1] / ".github" / "workflows"
        workflows = [*directory.glob("*.yml"), *directory.glob("*.yaml")]
        self.assertTrue(workflows)
        for workflow in workflows:
            with self.subTest(workflow=workflow.name):
                self.assertNotIn("leanchecker", workflow.read_text(encoding="utf-8").lower())


class AuditTest(unittest.TestCase):
    def setUp(self):
        # Synthetic gate outcomes belong only in temporary test artifacts.
        self.enterContext(patch("builtins.print"))
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(tmp.name)
        paths = {
            "LT.lean": "", "LTF.lean": "import LT\n", "LT/Audit.lean": "import LT\n",
            "LTF/New/Sub/Orphan.lean": "-- tracked\n-- no final LF",
            "LTF/New/Audit.lean": "", "Audit.lean": "import LT.Audit\nimport LTF.New.Audit\n",
            "src/Challenge/Separate.lean": "", "LTF.txt": "",
        }
        for name, content in paths.items():
            path = Path(name)
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(content)
        self.sha = "a" * 40
        self.enterContext(patch.dict(os.environ, GITHUB_SHA=self.sha))
        self.enterContext(patch.object(audit, "git", side_effect=[
            self.sha.encode(), b"", ("\0".join(paths) + "\0").encode()]))
        self.data = audit.inventory()
        self.out = Path("report")
        audit.prepare(self.out, self.data)
        self.modules = ["LT", "LT.Audit", "LTF", "LTF.New.Audit", "LTF.New.Sub.Orphan"]
        self.write("audited.txt", "", self.modules)

    def write(self, name, prefix, modules):
        (self.out / name).write_text("".join(f"{prefix}{m}\n" for m in modules))

    def test_nested_increment(self):
        audit.verify(self.out, self.data)
        row = self.data["modules"][self.modules[-1]]
        self.assertEqual((row["package"], row["lines"]), ("LTF.New", 2))
        whole = (self.out / "WholeAudit.lean").read_text()
        self.assertIn("import LTF.New.Sub.Orphan\n", whole)
        self.assertEqual(whole.count("import LTF.New.Audit\n"), 1)

    def test_missing_root_import(self):
        Path("Audit.lean").write_text("import LT.Audit\n/-\nimport LTF.New.Audit\n-/\n")
        with self.assertRaisesRegex(ValueError, "missing root audit import LTF.New.Audit"):
            audit.prepare(self.out, self.data)

    def test_omissions_duplicates_and_substitutions(self):
        for file, prefix in [("Joint.lean", "import "), ("audited.txt", "")]:
            for names in [self.modules[:-1], self.modules + ["LT"],
                          self.modules[:-1] + ["LTF.Old"], self.modules[:-1] + ["LT"]]:
                with self.subTest(file=file, names=names):
                    self.write(file, prefix, names)
                    with self.assertRaisesRegex(ValueError, "missing"):
                        audit.verify(self.out, self.data)
            self.write(file, prefix, self.modules)

    def test_required_checks(self):
        gates = dict.fromkeys(["BUILD", "STATEMENT", "JOINT", "AUDIT"], "success")
        for name in gates:
            for status in ("failure", "skipped", "cancelled"):
                with self.subTest(name=name, status=status), patch.dict(
                        os.environ, {**gates, name: status, "COMPARATOR": "skipped"}, clear=True):
                    with self.assertRaisesRegex(ValueError, f"cannot certify {name}"):
                        audit.publish(self.out, self.data)
                    self.assertFalse((self.out / "checks.json").exists())

    def test_library_ledger(self):
        gates = dict.fromkeys(["BUILD", "STATEMENT", "JOINT", "AUDIT"], "success")
        gates["COMPARATOR"] = "skipped"
        with patch.dict(os.environ, gates, clear=True):
            audit.publish(self.out, self.data)
        report = json.loads((self.out / "checks.json").read_text())
        self.assertEqual(report["gates"], gates)
        self.assertEqual(report["sha"], self.sha)
        self.assertEqual(report["modules"], len(self.modules))

    def test_solution_requires_real_comparator(self):
        solution = Path("src/Solution/LaverReflectionSolution.lean")
        solution.parent.mkdir(parents=True, exist_ok=True)
        solution.touch()
        gates = dict.fromkeys(["BUILD", "STATEMENT", "JOINT", "AUDIT"], "success")
        with patch.dict(os.environ, gates, clear=True):
            for status in ("failure", "skipped", "cancelled"):
                os.environ["COMPARATOR"] = status
                with self.assertRaisesRegex(ValueError, "cannot certify COMPARATOR"):
                    audit.publish(self.out, self.data)
            os.environ["COMPARATOR"] = "success"
            audit.publish(self.out, self.data)
        report = json.loads((self.out / "checks.json").read_text())
        self.assertEqual(report["gates"]["COMPARATOR"], "success")


if __name__ == "__main__":
    unittest.main()
