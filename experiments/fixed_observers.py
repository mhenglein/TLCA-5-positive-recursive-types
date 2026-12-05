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
    subprocess.run([sys.executable, "-B", str(ROOT / "research/work/Q035/let-replay/replay.py"),
                    "--input", str(WORK / "results/sites-through-17.jsonl"), "--check"],
                   cwd=ROOT, check=True)
    print(json.dumps({"status": "PASS", "summary":
          "The size 2–17 counts and witnesses reproduce. Both grammars and the 35 System F proof rows agree."}))


if __name__ == "__main__":
    main()
