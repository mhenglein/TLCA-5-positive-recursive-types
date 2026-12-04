"""Verify local proof references without relying on publisher availability."""
import csv
import hashlib
from pathlib import Path
import re
import unittest


SOURCES = Path(__file__).resolve().parents[1] / "sources"


class SourceArchiveTests(unittest.TestCase):
    def test_archived_editions_match_bibliography_and_checksums(self):
        archive = SOURCES / "originals"
        keys = re.findall(r"^@\w+\{([^,]+),", (SOURCES / "references.bib").read_text(), re.M)
        self.assertEqual(len(keys), len(set(keys)), "duplicate citation key")
        with (archive / "manifest.tsv").open() as handle:
            entries = list(csv.DictReader(handle, delimiter="\t"))
        self.assertTrue(entries)
        self.assertEqual({p.name for p in archive.glob("*.pdf")}, {e["filename"] for e in entries})
        for entry in entries:
            with self.subTest(key=entry["key"]):
                self.assertIn(entry["key"], keys)
                content = (archive / entry["filename"]).read_bytes()
                self.assertTrue(content.startswith(b"%PDF-"))
                self.assertEqual(hashlib.sha256(content).hexdigest(), entry["sha256"])
