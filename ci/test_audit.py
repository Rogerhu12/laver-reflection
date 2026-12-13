"""Regression tests for the CI inventory and its three independent readers."""

import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import audit


class AuditTest(unittest.TestCase):
    def setUp(self):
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
        self.write("replay.log", "replaying ", reversed(self.modules))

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
        for file, prefix in [("Joint.lean", "import "), ("audited.txt", ""),
                             ("replay.log", "replaying ")]:
            for names in [self.modules[:-1], self.modules + ["LT"],
                          self.modules[:-1] + ["LTF.Old"], self.modules[:-1] + ["LT"]]:
                with self.subTest(file=file, names=names):
                    self.write(file, prefix, names)
                    with self.assertRaisesRegex(ValueError, "missing"):
                        audit.verify(self.out, self.data)
            self.write(file, prefix, self.modules)

    def test_no_acceptance_before_fresh_replay(self):
        gates = dict.fromkeys(["BUILD", "STATEMENT", "JOINT", "AUDIT", "REPLAY"], "success")
        with patch.dict(os.environ, **gates, FRESH="skipped", COMPARATOR="skipped"):
            with self.assertRaisesRegex(ValueError, "cannot certify FRESH"):
                audit.publish(self.out, self.data)
        self.assertFalse((self.out / "checks.json").exists())


if __name__ == "__main__":
    unittest.main()
