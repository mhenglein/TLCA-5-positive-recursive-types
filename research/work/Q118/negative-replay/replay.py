"""Reproduce the complete Q118 negative Lean replay in a fresh temp tree.

The runner builds the checked prerequisite, regenerates 64 source parts, copies
the prerequisite Lean library into an isolated import overlay, compiles with at
most four source jobs, and invokes the Lean 4.33.1 ``leanchecker`` on every
part and the aggregate.  The output directory and a progress receipt are kept
for inspection; nothing generated is written into the repository.
"""

from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading

from certify_fifteen import RECORDS_SHA, ensure_export


ROOT = Path(__file__).resolve().parents[4]
FORMAL = ROOT / "formal"
GENERATOR = ROOT / "research/work/Q118/negative-replay/certify_fifteen.py"
EXPECTED_SHA = RECORDS_SHA
EXPECTED_NEGATIVE = 27724
PART_PREFIX = "Q118NegativeFifteenPart"
AGGREGATE = "Q118NegativeFifteen"


def timestamp() -> str:
    return datetime.now(timezone.utc).isoformat()


def export_digest(path: Path) -> tuple[str, int, int]:
    record_lines = [line for line in path.read_bytes().splitlines()
                    if line.startswith(b"{")]
    rows = [json.loads(line) for line in record_lines]
    negatives = [row for row in rows if row["verdict"] == "negative_cycle"]
    keys = {json.dumps(row["term"], separators=(",", ":")) for row in negatives}
    records = b"\n".join(record_lines) + b"\n"
    return hashlib.sha256(records).hexdigest(), len(negatives), len(keys)


def write_receipt(path: Path, receipt: dict, lock: threading.Lock) -> None:
    with lock:
        path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")


def logged_run(command: list[str], cwd: Path, env: dict[str, str], log: Path) -> None:
    with log.open("w") as stream:
        result = subprocess.run(
            command, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT
        )
    if result.returncode != 0:
        with log.open("rb") as stream:
            stream.seek(max(0, log.stat().st_size - 3000))
            tail = stream.read().decode(errors="replace").strip()
        raise RuntimeError(f"command failed ({result.returncode}): {' '.join(command)}\n{tail}")


def resolve_toolchain() -> tuple[Path, Path, str, Path]:
    prefix = Path(subprocess.check_output(
        ["lake", "env", "lean", "--print-prefix"], cwd=FORMAL, text=True
    ).strip())
    lean = prefix / "bin/lean"
    checker = prefix / "bin/leanchecker"
    if not lean.exists() or not checker.exists():
        raise RuntimeError(f"Lean toolchain is missing lean or leanchecker under {prefix}")
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    match = re.search(r"version ([^,]+)", version)
    if match is None or match.group(1) != "4.33.1":
        raise RuntimeError(f"expected Lean version 4.33.1, got {version}")
    return lean, checker, version, prefix


def compile_one(
    source: Path,
    source_root: Path,
    library_root: Path,
    lean: Path,
    log_root: Path,
) -> str:
    relative = source.relative_to(source_root)
    stem = relative.with_suffix("")
    output = library_root / relative.with_suffix(".olean")
    ilean = library_root / relative.with_suffix(".ilean")
    output.parent.mkdir(parents=True, exist_ok=True)
    log = log_root / f"{stem.name}.compile.log"
    env = os.environ.copy()
    env["LEAN_PATH"] = str(library_root)
    logged_run(
        [
            str(lean),
            "--root",
            str(source_root),
            str(source),
            "-o",
            str(output),
            "-i",
            str(ilean),
        ],
        source_root,
        env,
        log,
    )
    return relative.with_suffix("").as_posix().replace("/", ".")


def main() -> None:
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, default=Path("/tmp/q120-final15.jsonl"),
                        help="canonical scout export; wrong same-count inputs are rejected")
    parser.add_argument("--out-dir", type=Path,
                        help="fresh output directory (default: a new /tmp directory)")
    parser.add_argument("--jobs", type=int, default=4,
                        help="parallel source jobs, capped at four")
    args = parser.parse_args()
    if not 1 <= args.jobs <= 4:
        parser.error("--jobs must be between 1 and 4")

    if args.out_dir is None:
        out = Path(tempfile.mkdtemp(prefix="q118-negative-replay-"))
    else:
        out = args.out_dir.resolve()
        if out.exists() and any(out.iterdir()):
            raise SystemExit(f"output must be a fresh empty directory: {out}")
        out.mkdir(parents=True, exist_ok=True)
    logs = out / "logs"
    logs.mkdir()
    receipt_path = out / "replay-receipt.json"
    lock = threading.Lock()
    receipt = {
        "status": "RUNNING",
        "started_at": timestamp(),
        "output": str(out),
        "export": str(args.export),
        "expected_export_sha256": EXPECTED_SHA,
        "jobs": args.jobs,
        "compiled_parts": [],
        "checked_parts": [],
    }
    write_receipt(receipt_path, receipt, lock)

    try:
        ensure_export(args.export)
        digest, negative_count, distinct_count = export_digest(args.export)
        receipt.update({
            "export_sha256": digest,
            "negative_count": negative_count,
            "distinct_negative_count": distinct_count,
        })
        write_receipt(receipt_path, receipt, lock)
        if digest != EXPECTED_SHA:
            raise RuntimeError(
                f"wrong canonical JSON-record hash: expected {EXPECTED_SHA}, got {digest}"
            )
        if negative_count != EXPECTED_NEGATIVE or distinct_count != EXPECTED_NEGATIVE:
            raise RuntimeError(
                f"expected {EXPECTED_NEGATIVE} distinct negatives, "
                f"got {negative_count} rows and {distinct_count} distinct subjects"
            )

        prerequisite_log = logs / "prerequisite.log"
        logged_run(
            ["lake", "build", "Problem5.Work.Q112GraphThirteen"],
            FORMAL,
            os.environ.copy(),
            prerequisite_log,
        )
        receipt["prerequisite"] = "PASS"
        write_receipt(receipt_path, receipt, lock)
        lean, checker, version, prefix = resolve_toolchain()
        receipt.update({
            "toolchain_prefix": str(prefix),
            "lean": str(lean),
            "leanchecker": str(checker),
            "lean_version": version,
        })
        write_receipt(receipt_path, receipt, lock)

        source_root = out / "formal"
        library_root = out / "lib"
        subprocess.run(
            [sys.executable, "-B", str(GENERATOR), "--export", str(args.export),
             "--out-dir", str(out)],
            cwd=ROOT,
            check=True,
        )
        # The generated sources import the checked Q112 graph module.  Copying
        # the built library creates one complete import root, so replay never
        # depends on links or stale output from an earlier run.
        shutil.copytree(FORMAL / ".lake/build/lib/lean", library_root)
        parts = sorted(source_root.glob(f"Problem5/Work/{PART_PREFIX}*.lean"))
        aggregate = source_root / f"Problem5/Work/{AGGREGATE}.lean"
        if len(parts) != 64 or not aggregate.exists():
            raise RuntimeError(f"expected 64 parts and one aggregate, found {len(parts)}")
        banned = ("sorry", "native_decide", "axiom")
        for source in [*parts, aggregate]:
            text = source.read_text()
            if any(word in text for word in banned):
                raise RuntimeError(f"banned proof escape found in {source}")

        print(f"Compiling {len(parts)} parts with {args.jobs} workers.", flush=True)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futures = {
                pool.submit(compile_one, source, source_root, library_root,
                            lean, logs): source
                for source in parts
            }
            for future in as_completed(futures):
                module = future.result()
                receipt["compiled_parts"].append(module)
                receipt["compiled_parts"].sort()
                write_receipt(receipt_path, receipt, lock)
                count = len(receipt["compiled_parts"])
                if count % 8 == 0:
                    print(f"Compiled {count}/{len(parts)} parts.", flush=True)
        if len(receipt["compiled_parts"]) != 64:
            raise RuntimeError("not all parts compiled")
        receipt["aggregate_compile"] = "RUNNING"
        write_receipt(receipt_path, receipt, lock)
        print("Compiling the combined proof.", flush=True)
        compile_one(aggregate, source_root, library_root, lean, logs)
        receipt["aggregate_compile"] = "PASS"
        write_receipt(receipt_path, receipt, lock)

        env = os.environ.copy()
        env["LEAN_PATH"] = str(library_root)
        print("Replaying each part in the Lean kernel.", flush=True)
        for count, source in enumerate(parts, start=1):
            module = source.relative_to(source_root).with_suffix("").as_posix().replace("/", ".")
            logged_run([str(checker), module], source_root, env,
                       logs / f"{source.stem}.checker.log")
            receipt["checked_parts"].append(module)
            write_receipt(receipt_path, receipt, lock)
            if count % 8 == 0:
                print(f"Kernel checked {count}/{len(parts)} parts.", flush=True)
        print("Replaying the combined proof in the Lean kernel.", flush=True)
        logged_run([str(checker), f"Problem5.Work.{AGGREGATE}"], source_root, env,
                    logs / f"{AGGREGATE}.checker.log")
        receipt["aggregate_checker"] = "PASS"
        receipt["status"] = "PASS"
        receipt["finished_at"] = timestamp()
        write_receipt(receipt_path, receipt, lock)
        print(json.dumps(receipt, indent=2, sort_keys=True))
        print(f"Replay output: {out}")
    except Exception as error:
        receipt["status"] = "FAIL"
        receipt["error"] = str(error)
        receipt["finished_at"] = timestamp()
        write_receipt(receipt_path, receipt, lock)
        raise


if __name__ == "__main__":
    main()
