from __future__ import annotations

import os
import json
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest
from contextlib import contextmanager
from collections.abc import Iterator


ROOT = Path(__file__).resolve().parents[1]
CHECK = ROOT / "scripts" / "check_formal.py"


FAKE_LAKE = r'''#!/usr/bin/env python3
import os
import sys

args = sys.argv[1:]
log = os.environ.get("FAKE_LAKE_LOG")
if log:
    with open(log, "a", encoding="utf-8") as handle:
        handle.write(" ".join(args) + "\n")
if os.environ.get("FAKE_LAKE_MODE") == "fail-build" and args == ["build"]:
    print("simulated build failure")
    raise SystemExit(7)
if args[:2] == ["--no-build", "build"]:
    raise SystemExit(int(os.environ.get("FAKE_PROBE", "0")))
if args == ["env", "lean", "--version"]:
    print("Lean (version " + os.environ.get("FAKE_LEAN_VERSION", "4.33.1") + ")")
elif args == ["env", "lean", "-o", ".lake/build/lib/lean/AxiomAudit.olean", "AxiomAudit.lean"]:
    if os.environ.get("FAKE_MODULES"):
        for m in os.environ["FAKE_MODULES"].split():
            print(f"'{m}.checked' does not depend on any axioms")
    elif os.environ.get("FAKE_LAKE_MODE") == "unexpected-axiom":
        print("'FrontierResearch.infrastructure_smoke' depends on axioms: [propext]")
    elif os.environ.get("FAKE_LAKE_MODE") == "sorry-axiom":
        print("'FrontierResearch.infrastructure_smoke' depends on axioms: [sorryAx]")
    elif os.environ.get("FAKE_LAKE_MODE") == "extra-report":
        print("'FrontierResearch.infrastructure_smoke' does not depend on any axioms")
        print("'FrontierResearch.unknown' depends on axioms: [sorryAx]")
    elif os.environ.get("FAKE_LAKE_MODE") == "missing-report":
        print("'FrontierResearch.infrastructure_smoke_extra' does not depend on any axioms")
    elif os.environ.get("FAKE_LAKE_MODE") == "duplicate-report":
        print("'FrontierResearch.infrastructure_smoke' depends on axioms: [sorryAx]")
        print("'FrontierResearch.infrastructure_smoke' does not depend on any axioms")
    elif os.environ.get("FAKE_LAKE_MODE") == "second-module":
        print("'FrontierResearch.infrastructure_smoke' does not depend on any axioms")
        print("'ExtraModule.infrastructure_smoke' does not depend on any axioms")
    else:
        print("'FrontierResearch.infrastructure_smoke' does not depend on any axioms")
elif args == ["env", "lean", "--stdin"]:
    if "env.header.moduleNames" not in sys.stdin.read():
        raise SystemExit(11)
    if os.environ.get("FAKE_LAKE_MODE") != "missing-import":
        print("FrontierResearch")
    if os.environ.get("FAKE_LAKE_MODE") == "second-module":
        print("ExtraModule")
elif args == ["env", "leanchecker", "--fresh", "AxiomAudit"]:
    if os.environ.get("FAKE_LAKE_MODE") == "fail-replay":
        raise SystemExit(9)
elif args == ["build"] or (args[0] == "build" and all(x.startswith("+") for x in args[1:])):
    if os.environ.get("FAKE_TIME"):
        print("✔ [2/3] Built Problem5.Work.CaseA (6.9s)")
        print("✔ [3/3] Built Problem5.Work.CaseB (740ms)")
    if os.environ.get("FAKE_LAKE_MODE") == "clean-only" and os.path.exists(".lake/sentinel"):
        raise SystemExit(10)
else:
    print("unexpected fake lake command", args, file=sys.stderr)
    raise SystemExit(8)
'''


class FormalCheckTests(unittest.TestCase):
    @contextmanager
    def fixture(self, *, lake_mode: str = "", lean_version: str = "4.33.1") -> Iterator[tuple[Path, dict[str, str]]]:
        temporary = tempfile.TemporaryDirectory()
        root = Path(temporary.name)
        (root / "scripts").mkdir()
        (root / "formal").mkdir()
        shutil.copy2(CHECK, root / "scripts" / "check_formal.py")
        # The fake compiler reports a fixed smoke theorem. Keep this fixture
        # independent of the evolving scientific audit inventory.
        (root / "formal" / "lean-toolchain").write_text("v4.33.1\n")
        (root / "formal" / "FrontierResearch.lean").write_text(
            "theorem FrontierResearch.infrastructure_smoke (p : Prop) : p → p := id\n")
        (root / "formal" / "audit.json").write_text(json.dumps({
            "version": 1, "declarations": [{"name": "FrontierResearch.infrastructure_smoke",
            "module": "FrontierResearch", "allowed_axioms": []}]}))
        fake_bin = root / "fake-bin"
        fake_bin.mkdir()
        lake = fake_bin / "lake"
        lake.write_text(FAKE_LAKE, encoding="utf-8")
        lake.chmod(lake.stat().st_mode | stat.S_IXUSR)
        lean = fake_bin / "lean"
        lean.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        lean.chmod(lean.stat().st_mode | stat.S_IXUSR)
        environment = os.environ.copy()
        environment["PATH"] = str(fake_bin) + os.pathsep + environment.get("PATH", "")
        environment["FAKE_LAKE_MODE"] = lake_mode
        environment["FAKE_LEAN_VERSION"] = lean_version
        try:
            yield root, environment
        finally:
            temporary.cleanup()

    def run_check(self, root: Path, environment: dict[str, str],
                  *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(root / "scripts" / "check_formal.py"), *args],
            cwd=root,
            env=environment,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            check=False,
        )

    def test_large_proofs_use_one_probe_and_rebuild_serially_if_stale(self) -> None:
        with self.fixture() as (root, env):
            log = root / "lake.log"
            env["FAKE_LAKE_LOG"] = str(log)
            formal = root / "formal"
            data = json.loads((formal / "audit.json").read_text())
            modules = ["Problem5.Work.Q115NegativeFourteenPart01", "Problem5.Work.Q115CoverageA"]
            env["FAKE_MODULES"] = " ".join(modules)
            data["declarations"] = [
                {"module": m, "name": m + ".checked", "allowed_axioms": []}
                for m in reversed(modules)
            ]
            (formal / "audit.json").write_text(json.dumps(data))
            for module in modules:
                source = formal / (module.replace(".", "/") + ".lean")
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text("import FrontierResearch\n")
            (formal / ".lake/build").mkdir(parents=True)
            for code in ("0", "3", "1"):
                with self.subTest(code=code):
                    log.write_text("")
                    result = self.run_check(root, dict(env, FAKE_PROBE=code), "--edit")
                    lines = log.read_text().splitlines()
                    self.assertEqual(lines.count("--no-build build +" + " +".join(modules)), 1, result.stdout)
                    if code == "1":
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn("freshness check failed", result.stdout)
                        self.assertNotIn("build", lines)
                        continue
                    self.assertEqual(result.returncode, 0, result.stdout)
                    self.assertEqual([x for x in lines if x.startswith("build +")],
                                     ["build +" + m for m in modules] if code == "3" else [])
                    self.assertIn("build", lines)
                    self.assertIn("AxiomAudit.lean", log.read_text())

    def test_profile_does_not_change_replay_or_edit_scope(self) -> None:
        with self.fixture() as (root, env):
            env["FAKE_TIME"] = "yes"
            for mode in ("--edit", "--release"):
                result = self.run_check(root, env, mode, "--profile")
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertIn("module Problem5.Work.CaseA 6.9s", result.stdout)
                self.assertIn("module Problem5.Work.CaseB 740ms", result.stdout)
                self.assertEqual("phase leanchecker" in result.stdout, mode == "--release")
            self.assertNotIn("phase ", self.run_check(root, env).stdout)

    def test_edit_audits_without_replay(self) -> None:
        with self.fixture() as (root, env):
            log = root / "lake.log"
            env["FAKE_LAKE_LOG"] = str(log)
            result = self.run_check(root, env, "--edit")
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertIn("kernel replay SKIPPED", result.stdout)
            self.assertNotIn("leanchecker", log.read_text())
            env["FAKE_LAKE_MODE"] = "unexpected-axiom"
            result = self.run_check(root, env, "--edit")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("axiom audit failed", result.stdout)

    def test_edit_requires_exactly_one_report_per_theorem(self) -> None:
        for mode, reason in [
            ("missing-report", "unreported"),
            ("duplicate-report", "duplicate axiom report"),
            ("extra-report", "unexpected axiom reports"),
        ]:
            with self.subTest(mode=mode), self.fixture(lake_mode=mode) as (root, env):
                result = self.run_check(root, env, "--edit")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(reason, result.stdout)

    def test_full_check_rejects_module_missing_from_compiled_audit(self) -> None:
        with self.fixture(lake_mode="missing-import") as (root, env):
            result = self.run_check(root, env)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("modules outside the AxiomAudit replay: ['FrontierResearch']", result.stdout)

    def test_release_ignores_local_cache_and_preserves_it(self) -> None:
        with self.fixture(lake_mode="clean-only") as (root, env):
            cache = root / "formal/.lake"
            cache.mkdir()
            (cache / "sentinel").touch()
            result = self.run_check(root, env, "--release")
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertTrue((cache / "sentinel").exists())
            self.assertNotEqual(self.run_check(root, env, "--verify").returncode, 0)

    def test_full_modes_require_kernel_replay(self) -> None:
        with self.fixture(lake_mode="fail-replay") as (root, env):
            for args in [(), ("--verify",), ("--release",)]:
                result = self.run_check(root, env, *args)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("command failed (9)", result.stdout)

    def test_rejects_conflicting_modes_and_invalid_inventory(self) -> None:
        with self.fixture() as (root, env):
            result = self.run_check(root, env, "--edit", "--release")
            self.assertNotEqual(result.returncode, 0)
            (root / "formal/audit.json").write_text("{")
            result = self.run_check(root, env, "--edit")
            self.assertIn("cannot read formal audit inventory", result.stdout)
            self.assertNotIn("Traceback", result.stdout)

    def test_passes_with_isolated_fake_toolchain_and_runs_kernel_checker(self) -> None:
        with self.fixture() as (root, environment):
            log = root / "lake.log"
            environment["FAKE_LAKE_LOG"] = str(log)
            result = self.run_check(root, environment)
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertIn("kernel replay", result.stdout)
            self.assertIn("env leanchecker --fresh AxiomAudit", log.read_text(encoding="utf-8"))

    def test_rejects_an_unpinned_toolchain_without_touching_checkout(self) -> None:
        with self.fixture() as (root, environment):
            toolchain = root / "formal" / "lean-toolchain"
            toolchain.write_text("uncontrolled\n", encoding="utf-8")
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("must pin v4.33.1", result.stdout)

    def test_rejects_missing_lake(self) -> None:
        with self.fixture() as (root, environment):
            environment["PATH"] = str(root / "fake-bin") + os.pathsep + "/usr/bin"
            (root / "fake-bin" / "lake").unlink()
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("lake is required", result.stdout)

    def test_rejects_runtime_version_mismatch(self) -> None:
        with self.fixture(lean_version="4.32.0") as (root, environment):
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("runtime Lean version mismatch", result.stdout)

    def test_rejects_runtime_release_candidate(self) -> None:
        with self.fixture(lean_version="4.33.1-rc1") as (root, environment):
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("runtime Lean version mismatch", result.stdout)

    def test_rejects_build_command_failure(self) -> None:
        with self.fixture(lake_mode="fail-build") as (root, environment):
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("command failed (7): lake build", result.stdout)

    def test_rejects_unexpected_axiom(self) -> None:
        with self.fixture(lake_mode="unexpected-axiom") as (root, environment):
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("axiom audit failed", result.stdout)

    def test_builds_every_inventory_module_and_replays_their_audit_once(self) -> None:
        with self.fixture(lake_mode="second-module") as (root, environment):
            (root / "formal" / "ExtraModule.lean").write_text(
                "theorem ExtraModule.infrastructure_smoke (p : Prop) : p → p := id\n",
                encoding="utf-8",
            )
            audit_path = root / "formal" / "audit.json"
            inventory = json.loads(audit_path.read_text(encoding="utf-8"))
            inventory["declarations"].append(
                {
                    "name": "ExtraModule.infrastructure_smoke",
                    "module": "ExtraModule",
                    "allowed_axioms": [],
                }
            )
            audit_path.write_text(json.dumps(inventory), encoding="utf-8")
            log = root / "lake.log"
            environment["FAKE_LAKE_LOG"] = str(log)
            result = self.run_check(root, environment)
            self.assertEqual(result.returncode, 0, result.stdout)
            commands = log.read_text(encoding="utf-8")
            self.assertEqual([line for line in commands.splitlines() if line.startswith("build +")],
                             ["build +ExtraModule +FrontierResearch"])
            self.assertIn("env leanchecker --fresh AxiomAudit", commands)
            self.assertEqual(commands.count("leanchecker"), 1)

    def test_large_proofs_build_in_order_before_regular_batch(self) -> None:
        with self.fixture() as (root, env):
            log = root / "lake.log"
            env["FAKE_LAKE_LOG"] = str(log)
            path = root / "formal/audit.json"
            inventory = json.loads(path.read_text())
            part = "Problem5.Work.Q115NegativeFourteenPart01"
            cover = "Problem5.Work.Q115CoverageB"
            for module in [cover, part]:
                source = root / "formal" / (module.replace(".", "/") + ".lean")
                source.parent.mkdir(parents=True, exist_ok=True)
                source.touch()
                inventory["declarations"].append({
                    "name": module + ".test", "module": module, "allowed_axioms": [],
                })
            path.write_text(json.dumps(inventory))
            result = self.run_check(root, env, "--edit")
            # The fake audit omits these theorems, so only the build should succeed.
            self.assertIn("unreported", result.stdout)
            builds = [line for line in log.read_text().splitlines() if line.startswith("build")]
            self.assertEqual(builds, [f"build +{part}", f"build +{cover}", "build", "build +FrontierResearch"])

    def test_sorry_axiom_cannot_be_allowlisted(self) -> None:
        with self.fixture(lake_mode="sorry-axiom") as (root, environment):
            audit_path = root / "formal" / "audit.json"
            inventory = json.loads(audit_path.read_text(encoding="utf-8"))
            inventory["declarations"][0]["allowed_axioms"] = ["sorryAx"]
            audit_path.write_text(json.dumps(inventory), encoding="utf-8")
            result = self.run_check(root, environment)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("sorryAx cannot be allowlisted", result.stdout)


if __name__ == "__main__":
    unittest.main()
