"""Exercise verification routing without generating the large Q120 proofs."""
from contextlib import redirect_stdout, redirect_stderr
from io import StringIO
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from scripts import check_q120 as check


class VerificationTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.out = Path(scratch.name).resolve() / "run"
        self.log = StringIO()
        self.commands = []

    def invoke(self, *args, fail_at=None):
        def record(command, **options):
            self.assertTrue(options["check"])
            self.assertEqual(options["env"]["LEAN_NUM_THREADS"], "1")
            self.commands.append(command)
            if len(self.commands) == fail_at:
                raise subprocess.CalledProcessError(1, command)
            if command[0] == "lake":
                self.assertEqual(options["cwd"], check.ROOT / "formal")
                options["stdout"].write(b"export")

        with patch.object(check.subprocess, "run", side_effect=record), redirect_stdout(self.log):
            check.main(["--out", str(self.out), *args])

    def test_default_runs_audit_controls_export_then_stream(self):
        self.invoke()
        audit, controls, export, verify = self.commands
        self.assertEqual(audit[2:], (check.Q / "audit.py",))
        self.assertEqual(controls[2:], (check.SMALL / "controls.py", self.out / "controls"))
        self.assertEqual(export, ("lake", "env", "lean", "--run", check.Q / "export.lean"))
        self.assertEqual((self.out / "export").read_bytes(), b"export")
        self.assertEqual(verify[2:], (check.SMALL / "verify.py", "stream", self.out / "export",
                                      self.out / "stream", "--jobs", "4"))
        self.assertIn("classification PASS", self.log.getvalue())

    def test_reference_uses_the_original_serial_checker(self):
        self.invoke("--original")
        audit, export, verify = self.commands
        self.assertEqual(audit[2], check.Q / "audit.py")
        self.assertEqual(export[0], "lake")
        self.assertEqual(verify[2:], (check.Q / "replay.py", "all", self.out / "export", self.out / "original"))

    def test_failed_replay_never_reports_success(self):
        with self.assertRaises(subprocess.CalledProcessError):
            self.invoke("--jobs", "1", fail_at=4)
        self.assertEqual(self.commands[-1][-2:], ("--jobs", "1"))
        self.assertNotIn("classification PASS", self.log.getvalue())

    def test_failed_controls_stop_before_export(self):
        with self.assertRaises(subprocess.CalledProcessError):
            self.invoke(fail_at=2)
        self.assertEqual(len(self.commands), 2)
        self.assertFalse((self.out / "export").exists())

    def test_rejects_bad_worker_counts_conflicting_modes_and_reused_output(self):
        for args in [("--jobs", "0"), ("--jobs", "2", "--original")]:
            with self.assertRaises(SystemExit), redirect_stderr(StringIO()):
                self.invoke(*args)
        self.out.mkdir()
        with self.assertRaises(SystemExit), redirect_stderr(StringIO()):
            self.invoke()
        self.assertFalse(self.commands)
