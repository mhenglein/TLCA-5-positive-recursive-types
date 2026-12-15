#!/usr/bin/env python3
"""Verify the complete TLCA 5 minimum and classification, including both witnesses."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
Q = ROOT / "research/work/Q120"
SMALL = Q / "simplification"


def main(argv=None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    route = parser.add_mutually_exclusive_group()
    route.add_argument("--original", action="store_true",
                       help="run the original serial replay instead of the smaller proof")
    route.add_argument("--jobs", type=int, default=4,
                       help="parallel workers for the smaller proof (default 4)")
    parser.add_argument("--out", type=Path, help="new directory for receipts (default: temporary directory)")
    args = parser.parse_args(argv)
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.out is None:
        out = Path(tempfile.mkdtemp(prefix="q120-")).resolve()
    else:
        out = args.out.resolve()
        if out.exists():
            parser.error("--out must name a new directory")
        out.mkdir(parents=True)

    env = dict(os.environ, LEAN_NUM_THREADS="1")
    python = [sys.executable, "-Bu"]

    def run(*command, cwd=ROOT, stdout=None):
        subprocess.run(command, cwd=cwd, env=env, stdout=stdout, check=True)

    print("Verification directory", out, flush=True)
    run(*python, Q / "audit.py")
    if not args.original:
        run(*python, SMALL / "controls.py", out / "controls")
    export = out / "export"
    with export.open("xb") as data:
        run("lake", "env", "lean", "--run", Q / "export.lean", cwd=ROOT / "formal", stdout=data)
    if args.original:
        run(*python, Q / "replay.py", "all", export, out / "original")
    else:
        run(*python, SMALL / "verify.py", "stream", export, out / "stream", "--jobs", str(args.jobs))
    print("Q120 complete classification PASS", out, flush=True)


if __name__ == "__main__":
    main()
