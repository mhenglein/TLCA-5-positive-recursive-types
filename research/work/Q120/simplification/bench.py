"""Measure individual Lean/leanchecker invocations. Run after the general Q120 audit."""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
Q = HERE.parent
sys.path.insert(0, str(Q))
from replay import BASE, FORMAL, LIMIT, Replay, checksum
from partition import read, block_source
from hints import answer, cases, proof_source


class Bench:
    """No cached decisions. Each module is built once into an empty output tree."""

    def __init__(self, out):
        self.out = out.resolve()
        self.out.mkdir(parents=True)
        self.src = self.out / "src/Problem5/Work"
        self.lib = self.out / "lib/Problem5/Work"
        self.src.mkdir(parents=True)
        shutil.copytree(FORMAL / ".lake/build/lib/lean", self.out / "lib")
        self.prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=FORMAL,
                                                   text=True).strip())
        self.lean = self.prefix / "bin/lean"
        self.kernel = self.prefix / "bin/leanchecker"
        self.env = dict(os.environ, LEAN_NUM_THREADS="1",
                        LEAN_PATH=str(self.out / "lib"),
                        PATH=str(self.prefix / "bin") + os.pathsep + os.environ["PATH"])
        self.version = subprocess.check_output([self.lean, "--version"], text=True).strip()
        if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in self.version:
            raise ValueError(self.version)
        print(self.version, flush=True)

    def measure(self, name, stage, args, cwd):
        mac = platform.system() == "Darwin"
        timing = ["/usr/bin/time", "-l" if mac else "-v"]
        log = self.out / f"{name}.{stage}.log"
        start = time.monotonic()
        with log.open("w") as f:
            result = subprocess.run(timing + args, cwd=cwd, env=self.env, timeout=LIMIT,
                                    stdout=f, stderr=subprocess.STDOUT)
        elapsed = time.monotonic() - start
        report = log.read_text()
        if result.returncode:
            raise RuntimeError(f"{name} {stage}\n{report[:2500]}")
        pattern = r"(\d+)\s+maximum resident set size" if mac else r"Maximum resident set size \(kbytes\): (\d+)"
        peak = int(re.search(pattern, report)[1]) * (1 if mac else 1024)
        return dict(seconds=round(elapsed, 4), peak_rss_bytes=peak)

    def module(self, name, source):
        path = self.src / (name + ".lean")
        obj = self.lib / (name + ".olean")
        path.write_text(source)
        build = self.measure(name, "compile", [self.lean, "-DwarningAsError=true", path, "-o", obj],
                             self.out / "src")
        check = self.measure(name, "kernel", [self.kernel, BASE + name], self.out)
        result = dict(name=name, lean=self.version, source=checksum(path), object=checksum(obj),
                      source_bytes=path.stat().st_size, object_bytes=obj.stat().st_size,
                      compile=build, kernel=check, status="PASS")
        (self.out / (name + ".json")).write_text(json.dumps(result, indent=2) + "\n")
        print(name, result["source_bytes"], result["object_bytes"], build, check, flush=True)
        return result

    audit = Replay.audit


def baseline(export, out, ids):
    grid, blocks = read(export)
    bench = Bench(out)
    counts = Counter()
    direct = cases()
    for i in ids:
        b = blocks[i]
        print(i, "split", b.k, b.i, "piece", b.p,
              "shapes, assignments, residuals per batch",
              [(len(batch), sum(n for _, n, _ in batch), sum(len(ts) for _, _, ts in batch))
               for batch in b.batches], flush=True)
        bench.module(b.name, block_source(b))
        prev = counts.copy()
        source = proof_source(b, direct, counts)
        print(i, counts - prev, flush=True)
        bench.module(answer(b), source)


if __name__ == "__main__":
    baseline(Path(sys.argv[1]), Path(sys.argv[2]), [int(i) for i in sys.argv[3:]])
