"""Exercise CI routing with real commit graphs and changed paths."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "ci_scope.py"


class PaperOnlyTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.repo = Path(folder.name)
        self.git("init", "-b", "main")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.invalid")
        self.git("config", "commit.gpgsign", "false")
        self.git("config", "core.hooksPath", "/dev/null")
        self.base = self.commit({"paper/note.tex": "before", "formal/Proof.lean": "proof"})

    def git(self, *args):
        return subprocess.run(
            ["git", *args], cwd=self.repo, check=True, capture_output=True, text=True
        ).stdout.strip()

    def commit(self, changes):
        for name, content in changes.items():
            path = self.repo / name
            path.parent.mkdir(parents=True, exist_ok=True)
            if content is None:
                path.unlink()
            else:
                path.write_text(content)
        self.git("add", "-A")
        self.git("commit", "-m", "fixture")
        return self.git("rev-parse", "HEAD")

    def scope(self, event, base, head):
        result = subprocess.run(
            [sys.executable, str(SCRIPT), event, base, head],
            cwd=self.repo, check=True, capture_output=True, text=True,
        )
        return result.stdout.strip()

    def test_paper_only_and_mixed_push(self):
        paper = self.commit({"paper/note.tex": "after", "paper/new\nname": "notes"})
        self.assertEqual(self.scope("push", self.base, paper), "true")
        lean = self.commit({"formal/Proof.lean": "new proof"})
        self.assertEqual(self.scope("push", paper, lean), "false")
        self.assertEqual(self.scope("push", self.base, lean), "false")

    def test_moves_across_boundary(self):
        moved_in = self.commit({"formal/Proof.lean": None, "paper/proof": "proof"})
        self.assertEqual(self.scope("push", self.base, moved_in), "false")
        moved_out = self.commit({"paper/proof": None, "formal/Proof.lean": "proof"})
        self.assertEqual(self.scope("push", moved_in, moved_out), "false")

    def test_pull_request_uses_its_branch_point(self):
        self.git("switch", "-c", "topic")
        paper = self.commit({"paper/note.tex": "branch edit"})
        self.git("switch", "main")
        main = self.commit({"formal/Proof.lean": "base branch edit"})
        self.assertEqual(self.scope("pull_request", main, paper), "true")
        self.assertEqual(self.scope("push", main, paper), "false")
        self.git("switch", "topic")
        mixed = self.commit({"README.md": "outside paper/"})
        self.assertEqual(self.scope("pull_request", main, mixed), "false")

    def test_manual_empty_and_unknown_ranges_use_full_audit(self):
        paper = self.commit({"paper/note.tex": "after"})
        for event, base, head in [
            ("workflow_dispatch", self.base, paper), ("push", self.base, self.base),
            ("push", "0" * 40, paper), ("pull_request", "f" * 40, paper),
            ("push", "", paper), ("push", self.base, ""),
        ]:
            with self.subTest(event=event, base=base, head=head):
                self.assertEqual(self.scope(event, base, head), "false")

    def test_mixed_change_after_three_hundred_paper_paths(self):
        changes = {f"paper/{n:03}.tex": "paper" for n in range(305)}
        changes["standalone/Proof.lean"] = "proof"
        head = self.commit(changes)
        self.assertEqual(self.scope("push", self.base, head), "false")
