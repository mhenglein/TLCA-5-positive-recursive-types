"""Exercise pinned references and stale PDFs without calling external services."""
from collections import Counter
from pathlib import Path
import io
import zipfile
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_paper


class PaperLinkTests(unittest.TestCase):
    def test_pinned_sources_and_repository_links(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            source = root / "standalone/Problem5/Foo.lean"
            source.parent.mkdir(parents=True)
            source.write_text("theorem good : True := by trivial\n")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            subprocess.run(
                ["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                 "-c", "core.hooksPath=/dev/null", "-c", "commit.gpgsign=false",
                 "commit", "-qm", "fixture"], cwd=root, check=True,
            )
            revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
            prefix = check_paper.REPO + revision + "/standalone/Problem5/"
            (root / "only-here.md").write_text("absent at the cited revision\n")
            paper = (
                r"\newcommand{\hrefrepo}[2]{\href{" + check_paper.REPO + revision + r"/#1}{#2}}" + "\n"
                + r"\newcommand{\leanref}[3]{\href{" + prefix + r"#1.lean\#L#2}{#3}}" + "\n"
                + r"\leanref{Foo}{1}{\code{good}}" + "\n"
                + r"\hrefrepo{standalone/Problem5/Foo.lean}{source}"
            )
            expected = {prefix + "Foo.lean#L1", prefix + "Foo.lean"}
            self.assertEqual(check_paper.checked_source_urls(root, paper), expected)
            for old, new, error in [
                ("{standalone/Problem5/Foo.lean}", "{only-here.md}", "missing repository file at"),
                (revision + "/#1", "main/#1", "pinned canonical"),
                ("{good}", "{missing}", "does not declare"),
                (check_paper.REPO, "https://github.com/wrong/repo/blob/", "canonical repository"),
                ("{1}", "{3}", "invalid line range"),
                ("{standalone/Problem5/Foo.lean}", "{missing.md}", "missing repository file"),
            ]:
                with self.subTest(change=new), self.assertRaisesRegex(check_paper.PaperCheckError, error):
                    check_paper.checked_source_urls(root, paper.replace(old, new))


class PaperOutputTests(unittest.TestCase):
    def test_stale_page_and_moved_link(self):
        pages = ("one", "two", "three", "four")
        urls = Counter({"https://example.invalid/paper": 1})
        check_paper.compare_outputs(pages, pages, {4: urls}, {4: urls})
        with self.assertRaisesRegex(check_paper.PaperCheckError, "text differs.*page 1"):
            check_paper.compare_outputs(("old", *pages[1:]), pages, {4: urls}, {4: urls})
        with self.assertRaisesRegex(check_paper.PaperCheckError, "links differ.*page 3"):
            check_paper.compare_outputs(pages, pages, {4: urls}, {3: urls})

    def test_page_count_follows_the_source(self):
        pages = tuple(f"page {i}" for i in range(7))
        check_paper.compare_outputs(pages, pages, {}, {})
        with self.assertRaisesRegex(check_paper.PaperCheckError, "different page counts"):
            check_paper.compare_outputs(pages, pages[:-1], {}, {})

    def test_standalone_package(self):
        content = b"manuscript"
        data = check_paper.source_package(content)
        self.assertEqual(data, check_paper.source_package(content))
        self.assertNotEqual(data, check_paper.source_package(b"edited"))
        with zipfile.ZipFile(io.BytesIO(data)) as package:
            self.assertEqual(package.namelist(), ["separation.tex", "BUILD.txt"])
            self.assertEqual(package.read("separation.tex"), content)
            self.assertIn(b"tectonic separation.tex", package.read("BUILD.txt"))
