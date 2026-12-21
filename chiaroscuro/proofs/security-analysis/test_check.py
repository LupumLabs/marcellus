#!/usr/bin/env python3
"""Regression tests for proofs/security-analysis/check.py."""

from __future__ import annotations

import io
import json
from pathlib import Path
import shutil
import signal
import sys
import tempfile
import unittest
from unittest import mock

PROOF_DIR = Path(__file__).resolve().parent
if str(PROOF_DIR) not in sys.path:
    sys.path.insert(0, str(PROOF_DIR))

import check  # noqa: E402


class FakeProcess:
    """Process stub that exits 0 while a termination signal arrives during wait."""

    def __init__(self, signum: int) -> None:
        self.pid = -1
        self.returncode: int | None = None
        self._signum = signum
        self._polled = False

    def poll(self) -> int | None:
        return self.returncode

    def wait(self, timeout: float | None = None) -> int:
        if self.returncode is None:
            check.cancel(self._signum, None)
            self.returncode = 0
        return self.returncode


class CheckRegressionTests(unittest.TestCase):
    def tearDown(self) -> None:
        check._cancelled_signal = None

    def _copy_proof_sources(self, target: Path) -> None:
        for path in check.proof_source_paths(PROOF_DIR):
            rel = path.relative_to(PROOF_DIR)
            dest = target / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dest)

    def test_rejects_imported_helper_with_forbidden_sorry(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            copy_dir = Path(tmp)
            self._copy_proof_sources(copy_dir)
            helper = copy_dir / "SecurityAnalysis/HelperHole.lean"
            helper.write_text("theorem bad_hole : True := by sorry\n")
            with self.assertRaises(check.CheckError) as ctx:
                check.check_proof_files(copy_dir)
            self.assertIn("SecurityAnalysis/HelperHole.lean", str(ctx.exception))
            self.assertIn("sorry", str(ctx.exception))

    def test_rejects_unexpected_generated_file(self) -> None:
        artifacts = check.read_json(PROOF_DIR / "artifacts.json")
        with tempfile.TemporaryDirectory() as tmp:
            copy_dir = Path(tmp)
            self._copy_proof_sources(copy_dir)
            extra = copy_dir / "SecurityAnalysis/Generated/Nested/Extra.lean"
            extra.parent.mkdir(parents=True, exist_ok=True)
            extra.write_text("def extra : Nat := 0\n")
            with self.assertRaises(check.CheckError) as ctx:
                check.check_generated(copy_dir, artifacts)
            self.assertIn("unexpected generated Lean file set", str(ctx.exception))

    def test_rejects_unlisted_generated_type_definition(self) -> None:
        artifacts = check.read_json(PROOF_DIR / "artifacts.json")
        omitted = artifacts["required_type_definitions"].pop()
        with self.assertRaises(check.CheckError) as ctx:
            check.check_generated(PROOF_DIR, artifacts)
        self.assertIn("unlisted concrete generated type definitions", str(ctx.exception))
        self.assertIn(omitted, str(ctx.exception))

    def test_rejects_rust_entries_scope_mismatch(self) -> None:
        real_read_json = check.read_json

        def altered_read_json(path: Path) -> dict:
            doc = real_read_json(path)
            if path.name == "artifacts.json":
                doc["scope"]["rust_entries"] = doc["scope"]["rust_entries"][:-1]
            return doc

        with mock.patch.object(check, "read_json", side_effect=altered_read_json):
            with self.assertRaises(check.CheckError) as ctx:
                check.validate_integrity(PROOF_DIR.parent.parent, PROOF_DIR)
        self.assertIn("scope.rust_entries", str(ctx.exception))

    def test_runner_rejects_cancellation_during_final_successful_wait(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            evidence = Path(tmp)
            runner = check.Runner(evidence)
            fake = FakeProcess(signal.SIGTERM)
            with mock.patch.object(check.subprocess, "Popen", return_value=fake):
                with mock.patch.object(check, "stop_group"):
                    with self.assertRaises(check.CheckError) as ctx:
                        runner.run("final-step", ["true"], evidence)
            self.assertIn(f"cancelled by signal {signal.SIGTERM}", str(ctx.exception))
            self.assertIn("error", runner.commands[0])

    def test_main_rejects_cancellation_during_final_validation(self) -> None:
        real_validate = check.validate_integrity

        def cancelling_validate(repo: Path, proof: Path) -> tuple[dict, dict, dict]:
            result = real_validate(repo, proof)
            check.cancel(signal.SIGTERM, None)
            return result

        stdout = io.StringIO()
        with mock.patch.object(check, "validate_integrity", side_effect=cancelling_validate):
            with mock.patch.object(sys, "stdout", stdout):
                code = check.main([])
        report = json.loads(stdout.getvalue())
        self.assertEqual(code, 1)
        self.assertEqual(report["status"], "failed")
        self.assertIn(f"cancelled by signal {signal.SIGTERM}", report["error"])

    def test_llbc_size_cap_distinct_from_manifest_json_cap(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            manifest = tmp_path / "manifest.json"
            manifest.write_text(json.dumps({"pad": "x" * 64}))
            llbc = tmp_path / "sample.llbc"
            llbc.write_text(json.dumps({
                "has_errors": True,
                "charon_version": "0.1.232",
                "pad": "x" * 64,
            }))
            with mock.patch.object(check, "MAX_JSON_BYTES", 32), \
                 mock.patch.object(check, "MAX_LLBC_BYTES", 256):
                with self.assertRaises(check.CheckError) as ctx_manifest:
                    check.read_json(manifest)
                self.assertIn("JSON exceeds 32 bytes", str(ctx_manifest.exception))

                # LLBC above MAX_JSON_BYTES but within MAX_LLBC_BYTES parses and reaches semantic validation.
                with self.assertRaises(check.CheckError) as ctx_llbc_ok_size:
                    check.audit_llbc(llbc, "0.1.232")
                self.assertIn("extraction errors", str(ctx_llbc_ok_size.exception))

            with mock.patch.object(check, "MAX_LLBC_BYTES", 32):
                with self.assertRaises(check.CheckError) as ctx_llbc_too_big:
                    check.audit_llbc(llbc, "0.1.232")
                self.assertIn("JSON exceeds 32 bytes", str(ctx_llbc_too_big.exception))


if __name__ == "__main__":
    unittest.main()
