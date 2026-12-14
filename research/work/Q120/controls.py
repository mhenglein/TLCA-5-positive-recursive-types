"""A positive control and deliberate corruptions of one inexpensive bucket."""
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2] / "formal"


def run(table, out):
    out = out.resolve()
    out.mkdir()
    data = (table / "6-6").read_text().splitlines()
    if len(data) != 18 or data[0] == data[1] or data[7] != "N0":
        raise ValueError("wrong control input")
    tests = [
        ("intact", data, "PASS 6-6 (18)"),
        ("omitted", data[:-1], "length mismatch at 6-6, 18 terms and 17 certificates"),
        ("extra", data + ["D"], "length mismatch at 6-6, 18 terms and 19 certificates"),
        ("wrong erasure", [data[1]] + data[1:], "failed 6-6 at offset 0"),
        ("wrong cycle", ["N0"] + data[1:], "failed 6-6 at offset 0"),
        ("even walk", data[:7] + ["N1"] + data[8:], "failed 6-6 at offset 7"),
        ("wrong direct", ["D"] + data[1:], "failed 6-6 at offset 0"),
        ("malformed", [data[0]+"a"] + data[1:], "invalid evidence in 6-6"),
    ]
    for label, rows, message in tests:
        (out / "6-6").write_text("".join(row + "\n" for row in rows))
        result = subprocess.run(["lake", "env", "lean", "--run", HERE / "run.lean", out, "6", "6"],
                                cwd=FORMAL, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120)
        if (result.returncode == 0) != (label == "intact") or message not in result.stdout:
            raise ValueError((label, result.returncode, result.stdout))
        print("PASS", label, flush=True)


if __name__ == "__main__":
    run(*map(Path, sys.argv[1:]))
