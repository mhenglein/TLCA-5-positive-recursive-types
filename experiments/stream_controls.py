"""Replay the literal stream graphs and finite reductions from the fourth pass."""

import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
CHECKS = (
    "research/work/Q005/round-four/replay.py",
    "research/work/Q014/translation/check_controls.py",
    "research/work/Q018/graph.py",
)


def main() -> None:
    for check in CHECKS:
        # These mathematical controls use Python assertions.
        subprocess.run([sys.executable, "-E", check], cwd=ROOT, check=True)
    print(json.dumps({
        "status": "PASS",
        "summary": "Every registered stream graph and finite reduction matched its expected result.",
        "checks": list(CHECKS),
    }))


if __name__ == "__main__":
    main()
