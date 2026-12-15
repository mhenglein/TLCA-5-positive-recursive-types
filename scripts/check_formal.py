#!/usr/bin/env python3
"""Build Lean proofs, check exact axiom sets and replay the combined audit by default."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
TOOLCHAIN = "v4.33.1"


def run(command: list[str], *, cwd: Path, source: str | None = None,
        profile: bool = False) -> str:
    started = time.perf_counter()
    try:
        completed = subprocess.run(
            command,
            cwd=cwd,
            text=True,
            input=source,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            check=False,
        )
    except FileNotFoundError as exc:
        raise SystemExit(f"required command is unavailable: {command[0]}") from exc
    if completed.returncode:
        print(completed.stdout, end="")
        raise SystemExit(f"command failed ({completed.returncode}): {' '.join(command)}")
    if profile:
        if command[:2] == ["lake", "build"]:
            phase = command[2] if len(command) == 3 else ("audit roots" if len(command) > 3 else "package")
            # Lake reports times only for jobs it rebuilt. Preserve its own units.
            for line in completed.stdout.splitlines():
                job = re.search(r"\bBuilt (Problem5[\w.']*) \(([\d.]+m?s)\)$", line)
                if job:
                    print(f"module {job[1]} {job[2]}", flush=True)
        else:
            phase = command[2] + " " + command[-1]
        print(f"phase {phase} {time.perf_counter() - started:.3f}s", flush=True)
    return completed.stdout


def large_current(formal: Path, modules: list[str], profile: bool) -> bool:
    """Ask Lake about the whole import closure without launching any builds."""
    if not modules or not (formal / ".lake/build").is_dir():
        return False
    started = time.perf_counter()
    probe = subprocess.run(["lake", "--no-build", "build", *("+" + m for m in modules)],
                           cwd=formal, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    # Pinned Lake exits with code 3 when a target needs rebuilding.
    if probe.returncode not in (0, 3):
        print(probe.stdout, end="")
        raise SystemExit(f"Lake freshness check failed ({probe.returncode})")
    if profile:
        result = "current" if probe.returncode == 0 else "rebuild"
        print(f"phase large dependencies {result} {time.perf_counter() - started:.3f}s", flush=True)
    return probe.returncode == 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", action="store_true",
                        help="print phase times and Lake timings for each rebuilt module")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--edit", action="store_true",
                      help="use Lake's local cache and audit axioms without kernel replay")
    mode.add_argument("--verify", action="store_true",
                      help="build, audit and replay with the local Lake cache (default)")
    mode.add_argument("--release", action="store_true",
                      help="build, audit and replay in a clean temporary copy")
    args = parser.parse_args()
    if args.release:
        with tempfile.TemporaryDirectory(prefix="lean-release-") as temp:
            fresh = shutil.copytree(FORMAL, Path(temp) / "formal",
                                    ignore=shutil.ignore_patterns(".lake", ".elan"))
            return check(fresh, edit=False, profile=args.profile)
    return check(FORMAL, edit=args.edit, profile=args.profile)


def check(formal: Path, *, edit: bool, profile: bool = False) -> int:
    for command in ("lake", "lean"):
        if shutil.which(command) is None:
            raise SystemExit(f"{command} is required; install the pinned Lean toolchain {TOOLCHAIN}")

    declared = (formal / "lean-toolchain").read_text(encoding="utf-8").strip()
    if declared != TOOLCHAIN:
        raise SystemExit(f"formal/lean-toolchain must pin {TOOLCHAIN}, found {declared!r}")

    runtime = run(["lake", "env", "lean", "--version"], cwd=formal)
    match = re.search(r"Lean \(version ([0-9]+\.[0-9]+\.[0-9]+)(?:,|\))", runtime)
    if not match or match.group(1) != TOOLCHAIN.removeprefix("v"):
        raise SystemExit(
            f"runtime Lean version mismatch; expected {TOOLCHAIN.removeprefix('v')}, "
            f"got {runtime.strip()!r}"
        )

    try:
        inventory = json.loads((formal / "audit.json").read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise SystemExit(f"cannot read formal audit inventory {formal / 'audit.json'}: {exc}") from exc
    version = inventory.get("version") if isinstance(inventory, dict) else None
    declarations = inventory.get("declarations") if isinstance(inventory, dict) else None
    if version != 1 or not isinstance(declarations, list) or not declarations:
        raise SystemExit("formal/audit.json must contain version 1 and a non-empty declarations list")
    names: set[str] = set()
    modules: set[str] = set()
    for entry in declarations:
        if not isinstance(entry, dict) or not isinstance(entry.get("name"), str):
            raise SystemExit("every formal audit declaration needs a name")
        if not isinstance(entry.get("module"), str) or not isinstance(entry.get("allowed_axioms"), list):
            raise SystemExit(f"malformed formal audit declaration: {entry!r}")
        name = entry["name"]
        module = entry["module"]
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name):
            raise SystemExit(f"invalid formal audit declaration name: {name!r}")
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", module):
            raise SystemExit(f"invalid formal audit module name: {module!r}")
        if not (name == module or name.startswith(module + ".")):
            raise SystemExit(f"audit declaration {name!r} is outside module {module!r}")
        if any(not isinstance(axiom, str) or not re.fullmatch(
            r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", axiom
        ) for axiom in entry["allowed_axioms"]):
            raise SystemExit(f"malformed allowed_axioms for {name!r}")
        if "sorryAx" in entry["allowed_axioms"]:
            raise SystemExit(f"sorryAx cannot be allowlisted for {name}")
        module_path = formal / (module.replace(".", "/") + ".lean")
        if not module_path.is_file():
            raise SystemExit(f"formal audit module does not exist: {module}")
        if name in names:
            raise SystemExit(f"duplicate formal audit declaration: {name}")
        names.add(name)
        modules.add(module)

    # A single size-14 coverage module can use 4 GB. Build its large dependencies
    # first and serialize the three covers so a clean build fits the hosted runner.
    large = sorted(m for m in modules if m.startswith("Problem5.Work.Q115NegativeFourteenPart"))
    large += sorted(m for m in modules if m.startswith("Problem5.Work.Q115Coverage"))
    if not large_current(formal, large, profile):
        for module in large:
            run(["lake", "build", f"+{module}"], cwd=formal, profile=profile)
    run(["lake", "build"], cwd=formal, profile=profile)

    # The default target builds every Problem5 module. Check the remaining
    # inventory roots in one cached invocation after the large proofs finish.
    run(["lake", "build", *("+" + m for m in sorted(modules.difference(large)))], cwd=formal, profile=profile)

    # Compile the file that imports and names every audited declaration. Its
    # import closure lets one fresh kernel replay cover all of their proofs.
    audit = run(["lake", "env", "lean", "-o", ".lake/build/lib/lean/AxiomAudit.olean",
                 "AxiomAudit.lean"], cwd=formal, profile=profile)

    # Parse each report once instead of scanning the entire log for every name.
    reports = {}
    for match in re.finditer(
        r"'([A-Za-z0-9_.']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", audit
    ):
        name, items = match.groups()
        if name in reports:
            raise SystemExit(f"duplicate axiom report for {name}")
        reports[name] = {x.strip() for x in (items or "").split(",") if x.strip()}

    for entry in declarations:
        name = entry["name"]
        allowed = set(entry["allowed_axioms"])
        actual = reports.get(name)
        if actual is not None and "sorryAx" in actual:
            print(audit, end="")
            raise SystemExit(f"axiom audit failed for {name}; sorryAx is never permitted")
        if actual is None or actual != allowed:
            print(audit, end="")
            raise SystemExit(
                f"axiom audit failed for {name}; expected {sorted(allowed)}, "
                f"found {sorted(actual) if actual is not None else 'unreported'}"
            )

    extra = reports.keys() - names
    if extra:
        raise SystemExit(f"unexpected axiom reports outside formal/audit.json: {sorted(extra)}")

    if edit:
        print(f"edit checks: PASS ({TOOLCHAIN}; {len(names)} audited declaration(s); kernel replay SKIPPED)")
        return 0

    # Query the compiled import closure in Lean. A namespace alone cannot
    # establish that a declaration came from the module named in the inventory.
    imports = run(["lake", "env", "lean", "--stdin"], cwd=formal, profile=profile, source="""
import Lean.Environment
#eval do
  Lean.withImportModules #[{module := `AxiomAudit}] {} fun env => do
    for name in env.header.moduleNames do
      IO.println name
""")
    missing = modules.difference(imports.splitlines())
    if missing:
        raise SystemExit(f"modules outside the AxiomAudit replay: {sorted(missing)}")

    run(["lake", "env", "leanchecker", "--fresh", "AxiomAudit"], cwd=formal, profile=profile)
    print(f"formal checks: PASS ({TOOLCHAIN}; {len(names)} audited declaration(s); kernel replay)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
