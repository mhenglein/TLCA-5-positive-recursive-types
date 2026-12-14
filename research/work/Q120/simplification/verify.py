"""Run the baseline or the smaller proof from scratch, with separate timed phases."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import time

from bench import BASE, HERE, Q, Bench, checksum
from partition import block_source, read
from hints import answer, cases, proof_source
from join import rows_source, split_name, split_source

BASELINE = "604081c69b20a538fd53d941079a5e5d987c5a1dfe57d7a2850f16972d400f4f"


def old(grid, blocks):
    direct, counts = cases(), Counter()
    yield [(b.name, block_source(b)) for b in blocks]
    yield [(answer(b), proof_source(b, direct, counts)) for b in blocks]
    if counts != Counter(cycle=108473, strict=79876, unary=261, direct=25):
        raise ValueError(counts)
    yield [(split_name(k, i), split_source(k, i, grid))
           for (k, i), groups in grid.items() if any(groups)]
    yield [("Q120Rows", rows_source(grid))]


def run(route, export, out, jobs):
    start = time.monotonic()
    grid, blocks = read(export)
    ctx = Bench(out)
    if route == "baseline":
        layers = old(grid, blocks)
    else:
        from stream import reduced
        layers = reduced(grid, blocks)
    digest = sha256()
    names, stages, stats = [], [], {}
    for layer in [*layers, [("Q120Complete", (Q / "Q120Complete.lean").read_text())]]:
        stages.append([])
        for name, source in layer:
            path = ctx.src / (name + ".lean")
            if path.exists() or (ctx.lib / (name + ".olean")).exists():
                raise ValueError("duplicate or stale module " + name)
            data = source.encode()
            path.write_bytes(data)
            digest.update(path.name.encode() + b"\0" + data)
            stats[name] = dict(source=checksum(path), source_bytes=len(data),
                               decisions=source.count("decide +kernel"))
            names.append(name)
            stages[-1].append(name)
    if route == "baseline" and digest.hexdigest() != BASELINE:
        raise ValueError(digest.hexdigest())
    report = dict(mode=route, lean=ctx.version, workers=jobs, export=checksum(export),
                  sha256=digest.hexdigest(), modules=len(names),
                  prepare_seconds=round(time.monotonic() - start, 3))
    print(report, flush=True)
    (ctx.out / "plan.json").write_text(json.dumps(stages, indent=2) + "\n")

    def measure(name, stage, cmd, cwd):
        entry = stats[name]
        entry[stage] = ctx.measure(name, stage, cmd, cwd)
        (ctx.out / (name + ".json")).write_text(json.dumps(entry, indent=2) + "\n")
        print(stage, name, entry[stage], flush=True)

    def build(name):
        path = ctx.src / (name + ".lean")
        obj = ctx.lib / (name + ".olean")
        measure(name, "compile", [ctx.lean, "-DwarningAsError=true", path, "-o", obj],
                ctx.out / "src")
        stats[name].update(object=checksum(obj), object_bytes=obj.stat().st_size)

    def check(name):
        measure(name, "kernel", [ctx.kernel, BASE + name], ctx.out)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        before = time.monotonic()
        for stage in stages:
            order = sorted(stage, key=lambda n: -stats[n]["source_bytes"])
            list(pool.map(build, order))
        report["compile_wall"] = round(time.monotonic() - before, 3)
        print("Compile PASS", report["compile_wall"], flush=True)
        before = time.monotonic()
        order = sorted(names, key=lambda n: -stats[n]["compile"]["seconds"])
        list(pool.map(check, order))
        report["kernel_wall"] = round(time.monotonic() - before, 3)
    for name, record in stats.items():
        if (record["source"] != checksum(ctx.src / (name + ".lean")) or
                record["object"] != checksum(ctx.lib / (name + ".olean"))):
            raise ValueError("files changed during replay " + name)
    ctx.audit()
    for key in ["source_bytes", "object_bytes", "decisions"]:
        report[key] = sum(r[key] for r in stats.values())
    for phase in ["compile", "kernel"]:
        report[phase + "_sum"] = round(sum(r[phase]["seconds"] for r in stats.values()), 3)
        report[phase + "_peak_rss"] = max(r[phase]["peak_rss_bytes"] for r in stats.values())
    report["status"] = "PASS"
    (ctx.out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(report, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("route", choices=["baseline", "stream"])
    parser.add_argument("export", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    run(args.route, args.export, args.out, args.jobs)
