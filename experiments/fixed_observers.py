"""Replay the complete necessary-site census for fixed observers through size 17."""
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "research/work/Q034"


def main():
    canonical = (WORK / "results/sites-through-17.jsonl").read_text()
    found = subprocess.run(
        [sys.executable, "-B", str(WORK / "site_search.py"), "--min", "2", "--max", "17"],
        cwd=ROOT, stdout=subprocess.PIPE, text=True, check=True)
    if found.stdout != canonical:
        raise ValueError("The regenerated counts or literal witness lists differ.")
    subprocess.run([sys.executable, "-B", str(WORK / "check_census.py")], cwd=ROOT, check=True)
    print(json.dumps({"status": "PASS", "summary":
          "The size 2–17 counts and witnesses reproduce. A second grammar and simple-type checker agree."}))


if __name__ == "__main__":
    main()
