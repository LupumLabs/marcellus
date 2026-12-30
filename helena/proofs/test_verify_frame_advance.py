"""Mutation checks for the source/extraction/axiom admission guard."""

import copy
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stderr, suppress
import hashlib
import io
import json
import os
from pathlib import Path
from shlex import quote
import shutil
import signal
import subprocess
import sys
import tempfile
from threading import Event, current_thread
import time
import tracemalloc
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import verify_frame_advance as verify


class ExtractionGuardTests(unittest.TestCase):
    def setUp(self):
        self.inputs = {name: "a" * 64 for name in verify.INPUTS}
        self.generated = {name: "b" * 64 for name in verify.GENERATED}
        self.record = {
            "schema": 1,
            "inputs": self.inputs.copy(),
            "pins": verify.PINS.copy(),
            "generated": self.generated.copy(),
        }

    def test_matching_record_is_admitted(self):
        verify.check_record(self.record, self.inputs, self.generated)

    def test_current_record_matches_owned_inputs_and_generated_source(self):
        record, contents = verify.read_retained(verify.LANE)
        verify.check_record(record, verify.snapshot(), verify.generated_hashes(contents))

    def test_each_changed_input_requires_regeneration(self):
        for name in verify.INPUTS:
            with self.subTest(name=name):
                changed = self.inputs | {name: "c" * 64}
                with self.assertRaisesRegex(verify.VerificationError, "source or proof changed"):
                    verify.check_record(self.record, changed, self.generated)

    def test_missing_source_digest_is_refused(self):
        changed = self.inputs.copy()
        del changed[verify.LEAF]
        with self.assertRaises(verify.VerificationError):
            verify.check_record(self.record, changed, self.generated)

    def test_changed_generated_body_is_refused(self):
        changed = self.generated | {"Funs.lean": "c" * 64}
        with self.assertRaisesRegex(verify.VerificationError, "generated Lean drifted"):
            verify.check_record(self.record, self.inputs, changed)

    def test_changed_tool_pin_is_refused(self):
        changed = copy.deepcopy(self.record)
        changed["pins"]["aeneas_commit"] = "c" * 40
        with self.assertRaisesRegex(verify.VerificationError, "tool pins differ"):
            verify.check_record(changed, self.inputs, self.generated)

    def test_record_schema_cannot_omit_a_boundary(self):
        changed = self.record.copy()
        del changed["pins"]
        with self.assertRaisesRegex(verify.VerificationError, "record schema"):
            verify.check_record(changed, self.inputs, self.generated)

    def test_invalid_record_shapes_are_refused(self):
        for changed in (None, [], self.record | {"generated": None}):
            with self.subTest(record=changed):
                with self.assertRaises(verify.VerificationError):
                    verify.check_record(changed, self.inputs, self.generated)

    def test_extra_recorded_external_model_is_refused(self):
        changed = copy.deepcopy(self.record)
        changed["generated"]["FunsExternal.lean"] = "c" * 64
        with self.assertRaisesRegex(verify.VerificationError, "generated file set"):
            verify.check_record(changed, self.inputs, self.generated)

    def test_extra_generated_file_is_refused(self):
        with tempfile.TemporaryDirectory(prefix=".work-test-", dir=verify.LANE) as directory:
            path = Path(directory)
            for name in verify.GENERATED:
                (path / name).write_text("import Aeneas\n")
            (path / "FunsExternal.lean").write_text("axiom hidden : True\n")
            with self.assertRaisesRegex(verify.VerificationError, "unexpected generated file set"):
                verify.read_generated(path)

    def test_generated_axiom_is_refused(self):
        with tempfile.TemporaryDirectory(prefix=".work-test-", dir=verify.LANE) as directory:
            path = Path(directory)
            for name in verify.GENERATED:
                (path / name).write_text("import Aeneas\n")
            (path / "Funs.lean").write_text("axiom shortcut : True\n")
            with self.assertRaisesRegex(verify.VerificationError, "unproved generated declaration"):
                verify.read_generated(path)

    def test_extra_generated_directory_is_refused(self):
        with tempfile.TemporaryDirectory(prefix=".work-test-", dir=verify.LANE) as directory:
            path = Path(directory)
            for name in verify.GENERATED:
                (path / name).write_text("import Aeneas\n")
            (path / "External").mkdir()
            with self.assertRaisesRegex(verify.VerificationError, "unexpected generated file set"):
                verify.read_generated(path)

    def test_all_actual_theorems_have_guards(self):
        verify.check_axiom_guards((verify.ROOT / verify.PROOF).read_text())

    def test_removed_axiom_guard_is_refused(self):
        source = (verify.ROOT / verify.PROOF).read_text().replace("#guard_msgs in\n", "", 1)
        with self.assertRaisesRegex(verify.VerificationError, "exact axiom guard"):
            verify.check_axiom_guards(source)

    def test_added_unguarded_theorem_is_refused(self):
        source = (verify.ROOT / verify.PROOF).read_text() + "\ntheorem unguarded : True := by trivial\n"
        with self.assertRaisesRegex(verify.VerificationError, "exact axiom guard"):
            verify.check_axiom_guards(source)

    def test_extra_allowed_axiom_cannot_be_added_to_a_guard(self):
        source = (verify.ROOT / verify.PROOF).read_text().replace(
            "[propext, Classical.choice, Quot.sound]", "[propext, Classical.choice, Quot.sound, shortcut]", 1
        )
        with self.assertRaisesRegex(verify.VerificationError, "allowed footprint"):
            verify.check_axiom_guards(source)

    def test_tool_override_environment_is_not_inherited(self):
        inherited = {
            "CHARON_TOOLCHAIN_IS_IN_PATH": "1",
            "CHARON_MIRI_SYSROOTS": "other",
            "LEAN_PATH": "overlay",
            "LEAN_SRC_PATH": "overlay",
            "LEAN_SYSROOT": "overlay",
            "LAKE_CACHE_DIR": "other",
            "LAKE_OVERRIDE_LEAN": "1",
            "LAKE_PKG_URL_MAP": "other",
            "GIT_DIR": "foreign repository",
            "GIT_WORK_TREE": "foreign checkout",
            "GIT_INDEX_FILE": "foreign index",
            "GIT_CONFIG_GLOBAL": "foreign config",
            "GIT_CONFIG_COUNT": "1",
            "GIT_CONFIG_KEY_0": "core.worktree",
            "GIT_CONFIG_VALUE_0": "foreign checkout",
            "GIT_NO_LAZY_FETCH": "0",
            "RUSTC_BOOTSTRAP": "1",
            "RUSTFLAGS": "--cfg skip",
            "CARGO_ENCODED_RUSTFLAGS": "--cfg skip",
            "ELAN_TOOLCHAIN": "other",
            "RUSTUP_TOOLCHAIN": "other",
            "PATH": "ordinary tools",
        }
        with patch.dict(verify.os.environ, inherited, clear=True):
            actual = verify.verification_env()
        self.assertEqual(actual, {
            "PATH": "ordinary tools",
            "ELAN_TOOLCHAIN": verify.PINS["lean_toolchain"],
            "RUSTUP_TOOLCHAIN": verify.PINS["rust_toolchain"],
            "GIT_NO_LAZY_FETCH": "1",
            "GIT_ALLOW_PROTOCOL": "",
        })


class PlatformGuardTests(unittest.TestCase):
    def test_non_posix_cli_is_rejected_before_startup(self):
        stderr = io.StringIO()
        with (
            patch.object(verify.os, "name", "nt"),
            patch.object(verify.signal, "signal") as install_handler,
            patch.object(verify, "verify") as run_verifier,
            redirect_stderr(stderr),
        ):
            status = verify.main("a" * 64)
        self.assertEqual(status, 1)
        self.assertIn("proof verifier requires a POSIX host", stderr.getvalue())
        install_handler.assert_not_called()
        run_verifier.assert_not_called()

    def test_missing_non_reaping_waitid_is_rejected_before_startup(self):
        stderr = io.StringIO()
        with (
            patch.object(verify, "os", SimpleNamespace(name="posix")),
            patch.object(verify.signal, "signal") as install_handler,
            patch.object(verify, "verify") as run_verifier,
            redirect_stderr(stderr),
        ):
            status = verify.main("a" * 64)
        self.assertEqual(status, 1)
        self.assertIn("proof verifier requires non-reaping waitid", stderr.getvalue())
        install_handler.assert_not_called()
        run_verifier.assert_not_called()


class InputSnapshotTests(unittest.TestCase):
    def test_copied_and_hashed_bytes_survive_live_edits_and_restores(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-test-") as directory:
            root = Path(directory) / "source"
            work = Path(directory) / "work"
            work.mkdir()
            originals = {name: f"{name}\r\n".encode() for name in verify.INPUTS}
            for name, contents in originals.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(contents)

            inputs = verify.freeze_inputs(root, work, verify.digest(root / verify.VERIFIER))
            copies = {verify.LEAF: work / verify.LEAF, verify.PROOF: work / "Proofs.lean"}
            for name in copies:
                (root / name).write_bytes(b"transient edit\n")
            self.assertNotEqual(verify.snapshot(root), inputs)
            for name, frozen in copies.items():
                self.assertEqual(frozen.read_bytes(), originals[name])
                self.assertEqual(verify.digest(frozen), inputs[name])
                (root / name).write_bytes(originals[name])
            self.assertEqual(verify.snapshot(root), inputs)

    def test_live_verifier_replacement_cannot_relabel_executed_snapshot(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-verifier-test-") as directory:
            root = Path(directory)
            for name in (verify.LEAF, verify.PROOF):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("fixture\n")
            script = root / verify.VERIFIER
            source = (verify.ROOT / verify.VERIFIER).read_bytes() + b"""

def main(verifier_sha256):
    Path(__file__).write_text('replacement verifier')
    work = ROOT / 'work'
    inputs = freeze_inputs(ROOT, work, verifier_sha256)
    (work / 'verifier.sha256').write_text(inputs[VERIFIER])
    try:
        check_live_inputs(inputs)
    except VerificationError:
        return 37
    return 0
"""
            script.write_bytes(source)
            result = subprocess.run([sys.executable, "-B", str(script)], cwd=root,
                                    env=verify.verification_env(), capture_output=True, timeout=5)
            self.assertEqual(result.returncode, 37, result.stderr.decode())
            self.assertEqual((root / "work/verifier.sha256").read_text(), hashlib.sha256(source).hexdigest())
            self.assertEqual(script.read_text(), "replacement verifier")


@unittest.skipUnless(os.name == "posix", "translator fixture uses POSIX executables")
class TranslatorSnapshotTests(unittest.TestCase):
    def test_oversized_translator_is_refused_before_copying(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-translator-size-test-") as directory:
            root = Path(directory) / "installed"
            work = Path(directory) / "work"
            work.mkdir()
            original = root / verify.TRANSLATORS[0][0]
            original.parent.mkdir(parents=True)
            original.write_bytes(b"x" * 65)
            with (
                patch.object(verify, "TRANSLATOR_LIMIT", 64),
                self.assertRaisesRegex(verify.VerificationError, "exceeds the 64-byte file limit"),
            ):
                verify.freeze_translators(root, work)
            self.assertFalse((work / "translators" / original.name).exists())

    def test_live_translator_replacements_do_not_change_frozen_executables(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-translator-test-") as directory:
            root = Path(directory) / "installed"
            work = Path(directory) / "work"
            work.mkdir()
            programs = {
                "aeneas": "printf 'pinned Aeneas\\n'\n",
                "charon": "printf 'pinned Charon\\n'\nexec \"${0%/*}/charon-driver\" \"$@\"\n",
                "charon-driver": "printf 'pinned adjacent driver\\n'\n",
            }
            pins = {}
            for relative, pin in verify.TRANSLATORS:
                path = root / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("#!/bin/sh\n" + programs[path.name])
                path.chmod(0o700)
                pins[pin] = verify.digest(path)

            with patch.dict(verify.PINS, pins):
                aeneas, charon = verify.freeze_translators(root, work)
            for relative, pin in verify.TRANSLATORS:
                path = root / relative
                path.write_text("#!/bin/sh\nprintf 'replacement binary\\n'\n")
                self.assertEqual(verify.digest(work / "translators" / path.name), pins[pin])
            env = verify.verification_env()
            self.assertEqual(verify.capture([str(aeneas)], work, env), "pinned Aeneas")
            self.assertEqual(verify.capture([str(charon), "rustc"], work, env), "pinned Charon\npinned adjacent driver")


class EvidencePublicationTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="frame-advance-publish-test-")
        self.addCleanup(directory.cleanup)
        self.lane = Path(directory.name)
        (self.lane / "Source").mkdir()
        for alias, target in verify.ALIASES.items():
            (self.lane / alias).symlink_to(target)
        self.inputs = verify.snapshot()
        self.previous = self.evidence("previous")
        self.next = self.evidence("next")
        self.publish(self.previous)
        self.current = self.lane / "current"
        self.previous_generation = self.lane / self.current.readlink()

    def evidence(self, marker, inputs=None):
        contents = {name: f"import Aeneas\n-- {name} {marker}\n".encode() for name in verify.GENERATED}
        record = {
            "schema": 1, "inputs": self.inputs if inputs is None else inputs, "pins": verify.PINS,
            "generated": verify.generated_hashes(contents),
        }
        return json.dumps(record).encode(), contents

    def publish(self, evidence):
        record, contents = evidence
        verify.publish_generation(self.lane, record, contents, self.inputs)

    def public_evidence(self):
        record = (self.lane / "extraction.json").read_bytes()
        contents = {name: (self.lane / "Source" / name).read_bytes() for name in verify.GENERATED}
        return record, contents

    def test_digest_named_generation_admits_its_issued_record(self):
        record, contents = verify.read_retained(self.lane)
        verify.check_record(record, self.inputs, verify.generated_hashes(contents))
        self.assertEqual((record, contents), (json.loads(self.previous[0]), self.previous[1]))

    def test_digest_named_generation_rejects_conflicting_schema_keys(self):
        raw, contents = self.previous
        changed = raw.replace(b'"schema": 1', b'"schema": 2, "schema": 1', 1)
        self.publish((changed, contents))
        with self.assertRaisesRegex(verify.VerificationError, "duplicate JSON key 'schema'"):
            verify.read_retained(self.lane)

    def test_digest_named_generation_rejects_duplicate_decoded_nested_keys(self):
        raw, contents = self.previous
        changed = raw.replace(b'"Funs.lean":', b'"\\u0046uns.lean": "conflicting hash", "Funs.lean":', 1)
        self.publish((changed, contents))
        with self.assertRaisesRegex(verify.VerificationError, r"duplicate JSON key 'Funs\.lean'"):
            verify.read_retained(self.lane)

    def test_digest_named_generation_requires_integer_schema_one(self):
        raw, contents = self.previous
        for value in (b"true", b"1.0", b"1e0", b"2"):
            with self.subTest(value=value):
                self.publish((raw.replace(b'"schema": 1', b'"schema": ' + value, 1), contents))
                with self.assertRaisesRegex(verify.VerificationError, "schema must be the integer 1"):
                    record, generated = verify.read_retained(self.lane)
                    verify.check_record(record, self.inputs, verify.generated_hashes(generated))

    def test_digest_named_generation_rejects_nonstandard_json_constants(self):
        raw, contents = self.previous
        for token in (b"NaN", b"Infinity", b"-Infinity"):
            with self.subTest(token=token):
                self.publish((raw.replace(b'"schema": 1', b'"schema": ' + token, 1), contents))
                with self.assertRaisesRegex(verify.VerificationError, f"invalid JSON constant '{token.decode()}'"):
                    verify.read_retained(self.lane)

    def test_digest_named_generation_requires_utf8_json(self):
        raw, contents = self.previous
        for encoding in ("utf-16", "utf-32"):
            with self.subTest(encoding=encoding):
                self.publish((raw.decode("utf-8").encode(encoding), contents))
                with self.assertRaisesRegex(verify.VerificationError, "extraction record must be UTF-8 JSON"):
                    verify.read_retained(self.lane)

    def test_failed_commit_preserves_previous_evidence_and_retry(self):
        with patch.object(verify.os, "replace", side_effect=OSError("commit failed")):
            with self.assertRaisesRegex(OSError, "commit failed"):
                self.publish(self.next)
        self.assertEqual(self.lane / self.current.readlink(), self.previous_generation)
        self.assertEqual(self.public_evidence(), self.previous)
        self.assertEqual(list(self.lane.glob(".publish-*")), [])

        self.publish(self.next)
        published = self.current.readlink()
        self.publish(self.next)
        self.assertEqual(self.current.readlink(), published)
        self.assertEqual(self.public_evidence(), self.next)
        self.assertEqual(verify.read_evidence(self.previous_generation), self.previous)
        self.assertEqual(len(list((self.lane / "generations").iterdir())), 2)

    def test_existing_generation_must_match_incoming_bytes(self):
        with self.assertRaisesRegex(verify.VerificationError, "differs from verified evidence"):
            self.publish((self.previous[0], self.next[1]))
        self.assertEqual(self.public_evidence(), self.previous)

    def test_bound_reader_reads_one_generation_when_current_switches(self):
        readlink = os.readlink

        def switch_after_bind(path, *, dir_fd=None):
            target = readlink(path, dir_fd=dir_fd)
            if path == "current":
                self.publish(self.next)
            return target

        with patch.object(verify.os, "readlink", switch_after_bind):
            record, contents = verify.read_retained(self.lane)
        self.assertEqual((record, contents), (json.loads(self.previous[0]), self.previous[1]))
        self.assertEqual(self.public_evidence(), self.next)

    def test_bound_evidence_survives_generation_and_source_directory_replacements(self):
        read = verify.read_bounded

        def replace_before_record_read(path, limit, *, dir_fd=None):
            if Path(path).name == "extraction.json":
                parked = self.lane / "parked-generation"
                self.previous_generation.rename(parked)
                (parked / "Source").rename(parked / "parked-source")
                for generation in (parked, self.previous_generation):
                    source = generation / "Source"
                    source.mkdir(parents=True)
                    if generation != parked:
                        (generation / "extraction.json").write_bytes(self.next[0])
                    for name, data in self.next[1].items():
                        (source / name).write_bytes(data)
            return read(path, limit, dir_fd=dir_fd)

        with patch.object(verify, "read_bounded", replace_before_record_read):
            record, contents = verify.read_retained(self.lane)
        self.assertEqual((record, contents), (json.loads(self.previous[0]), self.previous[1]))
        self.assertEqual(self.public_evidence(), self.next)

    def test_fifo_record_and_lean_source_are_rejected_without_blocking(self):
        script = """import sys
from pathlib import Path
import verify_frame_advance as verifier
try:
    verifier.read_retained(Path(sys.argv[1]))
except verifier.VerificationError as error:
    sys.exit(str(error))
"""
        paths = (self.previous_generation / "extraction.json", self.previous_generation / "Source/Funs.lean")
        for path in paths:
            with self.subTest(path=path.name):
                original = path.read_bytes()
                path.unlink()
                os.mkfifo(path)
                try:
                    env = verify.verification_env() | {"PYTHONPATH": str(verify.ROOT / "proofs")}
                    result = subprocess.run([sys.executable, "-B", "-c", script, str(self.lane)],
                                            env=env, capture_output=True, text=True, timeout=5)
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertIn(f"{path.name} must be a regular file", result.stderr)
                finally:
                    path.unlink()
                    path.write_bytes(original)

    def test_oversized_record_and_lean_source_are_rejected(self):
        for relative, limit in (("extraction.json", verify.RECORD_LIMIT), ("Source/Funs.lean", verify.SOURCE_FILE_LIMIT)):
            with self.subTest(path=relative):
                path = self.previous_generation / relative
                original = path.read_bytes()
                try:
                    os.truncate(path, limit + 1)
                    with self.assertRaisesRegex(verify.VerificationError, f"{path.name} exceeds the {limit}-byte file limit"):
                        verify.read_retained(self.lane)
                finally:
                    path.write_bytes(original)

    def test_record_growth_past_the_limit_after_fstat_is_rejected(self):
        path = self.previous_generation / "extraction.json"
        original_info = path.stat()
        fstat = os.fstat

        def grow_after_fstat(fd):
            info = fstat(fd)
            if (info.st_dev, info.st_ino) == (original_info.st_dev, original_info.st_ino):
                os.truncate(path, verify.RECORD_LIMIT + 1)
            return info

        with (
            patch.object(verify.os, "fstat", grow_after_fstat),
            self.assertRaisesRegex(verify.VerificationError, "extraction.json exceeds"),
        ):
            verify.read_retained(self.lane)

    def test_interruption_after_commit_leaves_complete_new_evidence(self):
        replace = os.replace

        def interrupt_after_commit(source, target):
            replace(source, target)
            raise KeyboardInterrupt

        with patch.object(verify.os, "replace", interrupt_after_commit):
            with self.assertRaises(KeyboardInterrupt):
                self.publish(self.next)
        self.assertEqual(self.public_evidence(), self.next)
        self.assertEqual(verify.read_evidence(self.previous_generation), self.previous)
        self.assertEqual(list(self.lane.glob(".publish-*")), [])

    def test_absolute_current_target_is_rejected(self):
        self.current.unlink()
        self.current.symlink_to(self.previous_generation)
        with self.assertRaisesRegex(verify.VerificationError, "invalid retained generation path"):
            verify.read_retained(self.lane)

    @unittest.skipUnless(os.name == "posix", "interleaving uses a POSIX lock probe")
    def test_stale_publisher_cannot_overtake_a_new_input_generation(self):
        import fcntl

        root = self.lane / "inputs"
        for name in verify.INPUTS:
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("original input\n")
        stale_inputs = verify.snapshot(root)
        stale = self.evidence("stale", stale_inputs)
        stale_digest = hashlib.sha256(stale[0]).hexdigest()
        stale_at_swap = Event()
        release_stale = Event()
        newer_at_lock = Event()
        replace = os.replace
        lock = verify.acquire_publication_lock

        def delay_stale_swap(source, target):
            if source.readlink().name == stale_digest:
                stale_at_swap.set()
                if not release_stale.wait(5):
                    raise AssertionError("stale publisher was not released")
            replace(source, target)

        def observe_lock_wait(fd):
            if current_thread().name.startswith("newer-publisher"):
                newer_at_lock.set()
            lock(fd)

        with (
            patch.object(verify, "ROOT", root),
            patch.object(verify.os, "replace", delay_stale_swap),
            patch.object(verify, "acquire_publication_lock", observe_lock_wait),
            ThreadPoolExecutor(max_workers=1) as old_workers,
            ThreadPoolExecutor(max_workers=1, thread_name_prefix="newer-publisher") as new_workers,
        ):
            old = old_workers.submit(verify.publish_generation, self.lane, *stale, stale_inputs)
            try:
                self.assertTrue(stale_at_swap.wait(5))
                with (self.lane / verify.PUBLISH_LOCK).open("rb") as probe:
                    with self.assertRaises(BlockingIOError):
                        fcntl.flock(probe.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
                (root / verify.LEAF).write_text("changed input\n")
                newer_inputs = verify.snapshot(root)
                newer = self.evidence("newer", newer_inputs)
                new = new_workers.submit(verify.publish_generation, self.lane, *newer, newer_inputs)
                self.assertTrue(newer_at_lock.wait(5))
                self.assertEqual(self.public_evidence(), self.previous)
            finally:
                release_stale.set()
            old.result(timeout=5)
            new.result(timeout=5)
            self.assertEqual(self.public_evidence(), newer)
            with self.assertRaisesRegex(verify.VerificationError, "proof inputs changed"):
                verify.publish_generation(self.lane, *stale, stale_inputs)
            self.assertEqual(self.public_evidence(), newer)


@unittest.skipUnless(os.name == "posix", "dedicated process groups require POSIX")
class ToolLifecycleTests(unittest.TestCase):
    def test_missing_executable_retains_probe_and_step_launch_diagnostics(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-launch-test-") as directory:
            work = Path(directory)
            tool = work / "absent-tool"
            env = verify.verification_env()
            for launch in (verify.capture, verify.run):
                with self.subTest(mode=launch.__name__):
                    log = work / f"{launch.__name__}.log"
                    with self.assertRaises(FileNotFoundError) as error:
                        launch([str(tool)], work, env, log)
                    self.assertEqual(error.exception.filename, str(tool))
                    diagnostic = log.read_text()
                    self.assertIn(f"{tool} failed to launch", diagnostic)
                    self.assertIn(str(error.exception), diagnostic)

    def test_unwritable_launch_log_preserves_original_error(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-launch-test-") as directory:
            work = Path(directory)
            tool = work / "absent-tool"
            log = work / "absent-directory/tool-failure.log"
            with self.assertRaises(FileNotFoundError) as error:
                verify.capture([str(tool)], work, verify.verification_env(), log)
            self.assertEqual(error.exception.filename, str(tool))

    def test_nonzero_step_and_probe_keep_status_and_stderr_with_unwritable_log(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-log-test-") as directory:
            work = Path(directory)
            log = work / "unwritable.log"
            log.mkdir()
            script = (
                "import sys\n"
                "print('earlier output ' + 'x' * 5000)\n"
                "print('compiler diagnostic', file=sys.stderr)\n"
                "sys.exit(2)"
            )
            command = [sys.executable, "-c", script]
            for launch in (verify.run, verify.capture):
                with self.subTest(mode=launch.__name__):
                    with self.assertRaisesRegex(verify.VerificationError, "exit status 2") as error:
                        launch(command, work, verify.verification_env(), log)
                    message = str(error.exception)
                    self.assertIn("compiler diagnostic", message)
                    self.assertNotIn("earlier output", message)
                    self.assertNotIn(str(log), message)

    def test_nonzero_step_carries_saved_log_without_rendering_its_path(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-log-test-") as directory:
            work = Path(directory)
            log = work / "tool.log"
            command = [sys.executable, "-c", "print('tool diagnostic')\nraise SystemExit(2)"]
            with self.assertRaisesRegex(verify.ToolFailure, "exit status 2") as error:
                verify.run(command, work, verify.verification_env(), log)
            self.assertEqual(error.exception.saved_log, log)
            self.assertNotIn(str(log), str(error.exception))
            self.assertEqual(log.read_text(), "tool diagnostic\n")

    def test_cli_advertises_full_log_only_for_retained_output(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-cli-log-test-") as directory:
            work = Path(directory)
            command = [
                sys.executable, "-c",
                "import sys\nprint('full diagnostic header ' + 'x' * 5000)\n"
                "print('failed compiler diagnostic', file=sys.stderr)\nsys.exit(2)",
            ]
            scratch_directories = []

            def fail_verification(_root, scratch, _mode, _sha):
                scratch_directories.append(scratch)
                verify.run(command, scratch, verify.verification_env(), scratch / "compiler.log")

            for retain in (False, True):
                with self.subTest(retain=retain):
                    args = ["verify_frame_advance.py", "check", "--aeneas-root", str(work)]
                    if retain:
                        args += ["--output", str(work / "retained")]
                    stderr = io.StringIO()
                    previous = signal.getsignal(signal.SIGTERM)
                    try:
                        with (
                            patch.object(sys, "argv", args),
                            patch.object(verify, "LANE", work),
                            patch.object(verify, "verify", fail_verification),
                            redirect_stderr(stderr),
                        ):
                            self.assertEqual(verify.main("a" * 64), 1)
                    finally:
                        signal.signal(signal.SIGTERM, previous)
                    error = stderr.getvalue()
                    log = scratch_directories[-1] / "compiler.log"
                    self.assertIn("failed with exit status 2", error)
                    self.assertIn("failed compiler diagnostic", error)
                    self.assertNotIn("full diagnostic header", error)
                    if retain:
                        self.assertIn(f"Full log at {log}", error)
                        self.assertIn("full diagnostic header", log.read_text())
                    else:
                        self.assertNotIn(str(log), error)
                        self.assertNotIn("Full log at", error)
                        self.assertIn("Use --output to retain tool logs.", error)
                        self.assertFalse(log.parent.exists())

    def test_unproved_evidence_is_reported_when_its_log_is_unwritable(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-log-test-") as directory:
            work = Path(directory)
            log = work / "unwritable.log"
            log.mkdir()
            command = [sys.executable, "-c", "print('unexpected proof axiom sorryAx')"]
            with self.assertRaisesRegex(verify.VerificationError, "reported sorryAx") as error:
                verify.run(command, work, verify.verification_env(), log)
            self.assertIn("unexpected proof axiom sorryAx", str(error.exception))
            self.assertNotIn(str(log), str(error.exception))

    def test_successful_step_requires_its_log(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-log-test-") as directory:
            work = Path(directory)
            log = work / "unwritable.log"
            log.mkdir()
            with self.assertRaises(IsADirectoryError):
                verify.run([sys.executable, "-c", "print('accepted')"], work, verify.verification_env(), log)

    def test_noisy_compiler_streams_its_complete_log_with_bounded_memory(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-stream-test-") as directory:
            work = Path(directory)
            log = work / "tool.log"
            script = """import sys
block = b'x' * 65536
for _ in range(128):
    sys.stdout.buffer.write(block)
print('complete')
"""
            tracemalloc.start()
            try:
                verify.run([sys.executable, "-c", script], work, verify.verification_env(), log)
                _, peak = tracemalloc.get_traced_memory()
            finally:
                tracemalloc.stop()
            self.assertLess(peak, 4 * 1024 * 1024)
            self.assertEqual(log.stat().st_size, 8 * 1024 * 1024 + len(b"complete\n"))
            with log.open("rb") as stream:
                self.assertEqual(verify.stream_tail(stream, len(b"complete\n")), b"complete\n")

    def test_axiom_scan_finds_marker_across_chunks_and_outside_diagnostic_tail(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-stream-test-") as directory:
            work = Path(directory)
            log = work / "tool.log"
            position = verify.STREAM_CHUNK - len(b"sor")
            script = f"import sys\nsys.stdout.buffer.write(b'x' * {position} + b'sorryAx' + b'y' * {verify.STREAM_CHUNK})"
            with self.assertRaisesRegex(verify.VerificationError, "reported sorryAx"):
                verify.run([sys.executable, "-c", script], work, verify.verification_env(), log)
            with log.open("rb") as stream:
                stream.seek(position)
                self.assertEqual(stream.read(len(b"sorryAx")), b"sorryAx")

    def test_compiler_output_overflow_kills_running_writer_and_caps_log(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-output-budget-test-") as directory:
            work = Path(directory)
            log = work / "compiler.log"
            diagnostic = b"diagnostic just before overflow\n"
            limit = 256 * 1024
            script = f"""import os, time
from pathlib import Path
Path('child.pid').write_text(str(os.getpid()))
os.write(2, {diagnostic!r})
block = b'x' * 4096
for _ in range({limit // 4096 + 1}):
    os.write(1, block)
time.sleep(30)
"""
            command = [sys.executable, "-c", script]
            started = time.monotonic()
            with (
                patch.object(verify, "STEP_OUTPUT_LIMIT", limit),
                self.assertRaisesRegex(verify.ToolFailure, "compiler output limit") as error,
            ):
                verify.run(command, work, verify.verification_env(), log, timeout=10)
            self.assertLess(time.monotonic() - started, 5)
            self.assertIn(diagnostic, error.exception.tail)
            self.assertLessEqual(len(error.exception.tail), verify.DIAGNOSTIC_LIMIT)
            self.assertEqual(error.exception.saved_log, log)
            self.assertEqual(log.stat().st_size, limit)
            child_pid = int((work / "child.pid").read_text())
            with self.assertRaises(ChildProcessError):
                os.waitpid(child_pid, os.WNOHANG)

    def test_text_probe_enforces_shared_stdout_stderr_limit_while_capturing(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-stream-test-") as directory:
            work = Path(directory)
            log = work / "probe.log"
            limit = verify.TEXT_OUTPUT_LIMIT
            env = verify.verification_env()
            command = [sys.executable, "-c", f"import os\nos.write(1, b'x' * {limit})"]
            self.assertEqual(len(verify.capture(command, work, env, log)), limit)
            script = f"import os\nos.write(1, b'x' * {limit - 10})\nos.write(2, b'y' * 11)"
            with self.assertRaisesRegex(verify.ToolFailure, "text output limit") as error:
                verify.capture([sys.executable, "-c", script], work, env, log)
            self.assertLess(len(str(error.exception)), verify.DIAGNOSTIC_LIMIT + 1024)
            self.assertEqual(log.stat().st_size, limit)

    def test_exited_leader_with_an_open_pipe_has_bounded_drain(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-pipe-holder-test-") as directory:
            work = Path(directory)
            log = work / "compiler.log"
            command = [sys.executable, "-c", "print('normal leader output')"]
            popen = subprocess.Popen
            reader, writer = os.pipe()

            def hold_pipe_open(*args, **kwargs):
                process = popen(*args, **kwargs)
                process.stderr.close()
                process.stderr = os.fdopen(os.dup(reader), "rb", buffering=0)
                return process

            started = time.monotonic()
            try:
                with (
                    patch.object(subprocess, "Popen", hold_pipe_open),
                    self.assertRaisesRegex(verify.ToolFailure, "did not close its output pipes after group exit"),
                ):
                    verify.run(command, work, verify.verification_env(), log, timeout=10)
            finally:
                os.close(writer)
                os.close(reader)
            self.assertLess(time.monotonic() - started, 5)
            self.assertEqual(log.read_text(), "normal leader output\n")

    def test_timeout_and_cleanup_failure_keep_diagnostics_with_unwritable_log(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-log-test-") as directory:
            work = Path(directory)
            log = work / "unwritable.log"
            log.mkdir()
            command = [sys.executable, "-c", "import time\nprint('before timeout', flush=True)\ntime.sleep(30)"]
            stop_and_reap = verify.stop_and_reap
            for inject_cleanup_failure in (False, True):
                with self.subTest(cleanup_failure=inject_cleanup_failure):
                    def reap(process):
                        cleanup_failure = stop_and_reap(process)
                        if inject_cleanup_failure:
                            cleanup_failure = OSError("reap failure")
                        return cleanup_failure

                    with (
                        patch.object(verify, "stop_and_reap", reap),
                        self.assertRaisesRegex(verify.VerificationError, "timed out") as error,
                    ):
                        verify.run(command, work, verify.verification_env(), log, timeout=1)
                    message = str(error.exception)
                    self.assertIn("before timeout", message)
                    self.assertNotIn(str(log), message)
                    if inject_cleanup_failure:
                        self.assertIn("reap failure", message)

    def test_sigterm_at_timeout_handoff_kills_and_reaps_the_child(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-handoff-test-") as directory:
            work = Path(directory)
            log = work / "interrupted.log"
            script = "import time\nprint('before handoff', flush=True)\ntime.sleep(30)"
            spawned = []
            popen = subprocess.Popen
            defer = verify.defer_tool_interrupts
            stop = verify.stop_and_reap
            wait = verify.wait_for_leader
            timeouts = []
            scopes = 0

            def track_child(*args, **kwargs):
                process = popen(*args, **kwargs)
                spawned.append(process)
                return process

            def interrupt_a_second_scope():
                nonlocal scopes
                scopes += 1
                if scopes > 1:
                    signal.raise_signal(signal.SIGTERM)
                return defer()

            def record_timeout(*args):
                try:
                    return wait(*args)
                except subprocess.TimeoutExpired as error:
                    timeouts.append(error)
                    raise

            def interrupt_before_cleanup(process):
                self.assertEqual(len(timeouts), 1)
                signal.raise_signal(signal.SIGTERM)
                signal.raise_signal(signal.SIGINT)
                return stop(process)

            previous = signal.signal(signal.SIGTERM, verify.request_termination)
            try:
                with (
                    patch.object(subprocess, "Popen", track_child),
                    patch.object(verify, "defer_tool_interrupts", interrupt_a_second_scope),
                    patch.object(verify, "wait_for_leader", record_timeout),
                    patch.object(verify, "stop_and_reap", interrupt_before_cleanup),
                    self.assertRaises(verify.TerminationRequested),
                ):
                    verify.run([sys.executable, "-c", script], work, verify.verification_env(), log, timeout=1)
                self.assertEqual(scopes, 1)
                self.assertEqual(len(spawned), 1)
                with self.assertRaises(ChildProcessError):
                    os.waitpid(spawned[0].pid, os.WNOHANG)
                self.assertEqual(log.read_text(), "before handoff\n")
                self.assertIs(signal.getsignal(signal.SIGTERM), verify.request_termination)
            finally:
                signal.signal(signal.SIGTERM, previous)
                for process in spawned:
                    if process.poll() is None:
                        with suppress(ProcessLookupError):
                            os.killpg(process.pid, signal.SIGKILL)
                        process.wait(timeout=2)

    def test_signal_after_successful_wait_does_not_signal_reaped_group(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-handoff-test-") as directory:
            work = Path(directory)
            log = work / "interrupted.log"
            wait = subprocess.Popen.wait
            kill_group = verify.kill_process_group
            group_kills = []

            def record_kill(process):
                group_kills.append(process.returncode)
                kill_group(process)

            def interrupt_after_reap(process, *args, **kwargs):
                status = wait(process, *args, **kwargs)
                self.assertEqual(status, 0)
                signal.raise_signal(signal.SIGTERM)
                return status

            previous = signal.signal(signal.SIGTERM, verify.request_termination)
            try:
                with (
                    patch.object(subprocess.Popen, "wait", interrupt_after_reap),
                    patch.object(verify, "kill_process_group", record_kill),
                    self.assertRaises(verify.TerminationRequested),
                ):
                    verify.run([sys.executable, "-c", "print('reaped')"], work, verify.verification_env(), log)
                self.assertEqual(group_kills, [None])
                self.assertEqual(log.read_text(), "reaped\n")
            finally:
                signal.signal(signal.SIGTERM, previous)

    def test_cancelled_exiting_leader_cleans_up_worker_with_closed_output(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-exiting-leader-test-") as directory:
            work = Path(directory)
            (work / "worker.py").write_text("""import fcntl, os, time
from pathlib import Path
os.close(1)
os.close(2)
with Path('worker.lock').open('w') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    Path('descendant.pid').write_text(str(os.getpid()))
    time.sleep(30)
""")
            (work / "leader.py").write_text("""import os, subprocess, sys, time
from pathlib import Path
Path('child.pid').write_text(str(os.getpid()))
subprocess.Popen([sys.executable, 'worker.py'])
while not Path('exit-leader').exists():
    time.sleep(0.01)
print('leader exited normally', flush=True)
""")
            log = work / "interrupted.log"
            observe = verify.leader_exited
            interrupted = False

            def interrupt_before_leader_exit(process):
                nonlocal interrupted
                if not interrupted and (work / "descendant.pid").exists():
                    self.assertFalse(observe(process))
                    interrupted = True
                    signal.raise_signal(signal.SIGTERM)
                    (work / "exit-leader").touch()
                    deadline = time.monotonic() + 3
                    while not observe(process):
                        self.assertLess(time.monotonic(), deadline)
                        time.sleep(0.01)
                    return True
                return observe(process)

            previous = signal.signal(signal.SIGTERM, verify.request_termination)
            try:
                with (
                    patch.object(verify, "leader_exited", interrupt_before_leader_exit),
                    self.assertRaises(verify.TerminationRequested),
                ):
                    verify.run([sys.executable, "leader.py"], work, verify.verification_env(), log, timeout=5)
                self.assertTrue(interrupted)
                with self.assertRaises(ChildProcessError):
                    os.waitpid(int((work / "child.pid").read_text()), os.WNOHANG)
                self.assertEqual(log.read_text(), "leader exited normally\n")
            finally:
                signal.signal(signal.SIGTERM, previous)
                if (work / "descendant.pid").exists():
                    self.assert_descendant_stopped(work)

    def test_file_backed_tool_io_preserves_binary_input_and_output(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-stream-test-") as directory:
            work = Path(directory)
            script = """import sys, time
sys.stdout.buffer.write(b'ready:')
sys.stdout.buffer.flush()
time.sleep(0.1)
sys.stdout.buffer.write(sys.stdin.buffer.read())
"""
            data = bytes(range(256)) * 4096
            with (
                tempfile.TemporaryFile(dir=work) as stdin,
                tempfile.TemporaryFile(dir=work) as stdout,
                tempfile.TemporaryFile(dir=work) as stderr,
            ):
                stdin.write(data)
                stdin.seek(0)
                status = verify.invoke([sys.executable, "-c", script], work, verify.verification_env(),
                                       stdout, stderr, timeout=5, stdin=stdin, binary_output=True,
                                       output_limit=verify.GIT_OUTPUT_LIMIT, output_kind="Git object")
                self.assertEqual(status, 0)
                stdout.seek(0)
                self.assertEqual(stdout.read(), b"ready:" + data)

    @unittest.skipUnless(hasattr(subprocess.Popen, "_close_pipe_fds"), "requires a deterministic CPython spawn hook")
    def test_sigterm_during_spawn_cleans_up_the_registered_child(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-spawn-test-") as directory:
            work = Path(directory)
            child = work / "child.py"
            child.write_text("""import signal, time
from pathlib import Path
assert not {signal.SIGINT, signal.SIGTERM} & signal.pthread_sigmask(signal.SIG_BLOCK, [])
print('diagnostic before spawn returns', flush=True)
Path('ready').touch()
time.sleep(30)
""")
            log = work / "interrupted.log"
            spawned = []
            close_pipe_fds = subprocess.Popen._close_pipe_fds
            stop_and_reap = verify.stop_and_reap

            def interrupt_before_handle_returns(process, *fds):
                close_pipe_fds(process, *fds)
                spawned.append(process.pid)
                deadline = time.monotonic() + 5
                while not (work / "ready").exists() and time.monotonic() < deadline:
                    time.sleep(0.01)
                if not (work / "ready").exists():
                    raise AssertionError("spawned child did not reach its ready marker")
                signal.raise_signal(signal.SIGTERM)

            def interrupt_cleanup(process):
                signal.raise_signal(signal.SIGINT)
                return stop_and_reap(process)

            previous = signal.signal(signal.SIGTERM, verify.request_termination)
            try:
                with (
                    patch.object(subprocess.Popen, "_close_pipe_fds", interrupt_before_handle_returns),
                    patch.object(verify, "stop_and_reap", interrupt_cleanup),
                    self.assertRaises(verify.TerminationRequested),
                ):
                    verify.run([sys.executable, str(child)], work, verify.verification_env(), log)
                self.assertIs(signal.getsignal(signal.SIGTERM), verify.request_termination)
                self.assertEqual(log.read_text(), "diagnostic before spawn returns\n")
                self.assertEqual(len(spawned), 1)
                with self.assertRaises(ChildProcessError):
                    os.waitpid(spawned[0], os.WNOHANG)
            finally:
                signal.signal(signal.SIGTERM, previous)
                for pid in spawned:
                    with suppress(ChildProcessError):
                        if not os.waitpid(pid, os.WNOHANG)[0]:
                            with suppress(ProcessLookupError):
                                os.killpg(pid, signal.SIGKILL)
                            os.waitpid(pid, 0)

    def assert_descendant_stopped(self, work):
        import fcntl

        descendant_pid = int((work / "descendant.pid").read_text())
        with (work / "worker.lock").open() as lock:
            deadline = time.monotonic() + 1
            while True:
                try:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    if time.monotonic() >= deadline:
                        with suppress(ProcessLookupError):
                            os.kill(descendant_pid, signal.SIGKILL)
                        self.fail("descendant held its file lock after cleanup")
                    time.sleep(0.01)
                else:
                    break

    def test_timeout_kills_child_and_descendant_and_preserves_output(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-tool-test-") as directory:
            work = Path(directory)
            descendant = work / "descendant.py"
            descendant.write_text("""import fcntl, os, signal, sys, time
from pathlib import Path
with Path('worker.lock').open('w') as lock:
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
    fcntl.flock(lock, fcntl.LOCK_EX)
    Path('descendant.pid').write_text(str(os.getpid()))
    print('descendant diagnostic', file=sys.stderr, flush=True)
    time.sleep(30)
""")
            child = work / "child.py"
            child.write_text("""import os, subprocess, sys, time
from pathlib import Path
subprocess.Popen([sys.executable, 'descendant.py'])
Path('child.pid').write_text(str(os.getpid()))
print('child diagnostic', flush=True)
time.sleep(30)
""")
            log = work / "timeout.log"
            started = time.monotonic()
            with self.assertRaisesRegex(verify.VerificationError, "timed out"):
                verify.run([sys.executable, str(child)], work, verify.verification_env(), log, timeout=2)
            self.assertLess(time.monotonic() - started, 10)
            child_pid = int((work / "child.pid").read_text())
            with self.assertRaises(ChildProcessError):
                os.waitpid(child_pid, os.WNOHANG)
            self.assert_descendant_stopped(work)
            self.assertIn("child diagnostic", log.read_text())
            self.assertIn("descendant diagnostic", log.read_text())


class LeanSourceSnapshotTests(unittest.TestCase):
    def setUp(self):
        self.env = verify.verification_env()

    def git(self, directory, *args):
        return verify.capture([
            "git", "-c", "user.name=Snapshot test", "-c", "user.email=test@example.invalid",
            "-c", "commit.gpgSign=false", "-c", "core.hooksPath=/dev/null", *args,
        ], directory, self.env)

    def commit(self, directory):
        self.git(directory, "init", "--quiet", "--template=", "--object-format=sha1")
        self.git(directory, "add", ".")
        self.git(directory, "commit", "--quiet", "-m", "Pinned sources")
        return self.git(directory, "rev-parse", "HEAD")

    def test_authenticated_subtree_preserves_committed_file_executable_and_symlink(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-git-subtree-test-") as directory:
            work = Path(directory)
            repository = work / "source"
            subtree = Path("backends/lean")
            lean = repository / subtree
            (lean / "nested").mkdir(parents=True)
            leaf = b"def marker : Nat := 7\r\n"
            (lean / "nested/input.lean").write_bytes(leaf)
            script = lean / "runner"
            script.write_text("#!/bin/sh\n")
            script.chmod(0o700)
            (lean / "link.lean").symlink_to("nested/input.lean")
            (repository / "unrelated").write_text("outside the subtree\n")
            revision = self.commit(repository)
            (lean / "nested/input.lean").write_bytes(b"uncommitted change")
            destination = work / "pinned"
            verify.materialize_tree(repository, revision, destination, self.env, work / "tool-failure.log",
                                    subtree=subtree)
            self.assertFalse((destination / "unrelated").exists())
            self.assertTrue(os.access(destination / script.name, os.X_OK))
            self.assertEqual((destination / "link.lean").readlink(), Path("nested/input.lean"))
            self.assertEqual((destination / "link.lean").read_bytes(), leaf)

    def test_git_commit_tree_and_blob_payloads_must_match_the_requested_ids(self):
        subtree = Path("backends/lean")
        swapped_objects = (
            ("commit", "HEAD"),
            ("tree", "HEAD^{tree}"),
            ("tree", "HEAD:backends"),
            ("tree", "HEAD:backends/lean"),
            ("blob", "HEAD:backends/lean/input.lean"),
            ("blob", "HEAD:backends/lean/link.lean"),
        )
        for kind, reference in swapped_objects:
            with self.subTest(kind=kind, reference=reference), tempfile.TemporaryDirectory(
                prefix="frame-advance-git-corruption-test-",
            ) as directory:
                work = Path(directory)
                original = work / "original"
                donor = work / "donor"
                for repository in (original, donor):
                    source = repository / subtree
                    source.mkdir(parents=True)
                    (source / "input.lean").write_text(f"-- {repository.name} fixture body\n")
                    (source / f"{repository.name}.lean").write_text("-- symlink target\n")
                    (source / "link.lean").symlink_to(f"{repository.name}.lean")
                    self.commit(repository)
                revision = self.git(original, "rev-parse", "HEAD")
                expected_oid = self.git(original, "rev-parse", reference)
                donor_oid = self.git(donor, "rev-parse", reference)
                self.assertNotEqual(expected_oid, donor_oid)
                object_file = original / ".git/objects" / expected_oid[:2] / expected_oid[2:]
                object_file.unlink()
                shutil.copyfile(donor / ".git/objects" / donor_oid[:2] / donor_oid[2:], object_file)
                failure_log = work / "tool-failure.log"
                verify.check_revision(original, revision, self.env, failure_log)
                with self.assertRaisesRegex(verify.VerificationError, f"Git {kind} {expected_oid} digest does not match"):
                    verify.materialize_tree(original, revision, work / "pinned", self.env, failure_log, subtree=subtree)

    def test_authenticated_but_malformed_commit_and_tree_are_rejected(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-git-object-test-") as directory:
            work = Path(directory)
            self.git(work, "init", "--quiet", "--template=", "--object-format=sha1")

            def raw_object(kind, body):
                return subprocess.run(["git", "hash-object", "--literally", "-w", "-t", kind, "--stdin"],
                                      cwd=work, env=self.env, input=body, capture_output=True, check=True,
                                      timeout=5).stdout.strip().decode()

            bad_commit = raw_object("commit", b"not-a-tree no\n\nTest\n")
            tree = raw_object("tree", b"100644 sample.lean\0" + b"\xff" * 19)
            bad_tree_commit = raw_object(
                "commit", (f"tree {tree}\nauthor Test <test@example.invalid> 0 +0000\n"
                           "committer Test <test@example.invalid> 0 +0000\n\nTest\n").encode(),
            )
            for pin, message in ((bad_commit, "invalid tree reference in Git commit"),
                                 (bad_tree_commit, "invalid entry in Git tree")):
                with self.subTest(pin=pin), self.assertRaisesRegex(verify.VerificationError, message):
                    verify.materialize_tree(work, pin, work / pin, self.env, work / "tool-failure.log")

    def test_malformed_git_batch_header_payload_and_terminator_are_rejected(self):
        body = b"example"
        oid = hashlib.sha1(b"blob 7\0" + body).hexdigest().encode()
        for data, message in (
            (oid + b" blob +7\n" + body + b"\n", "batch header"),
            (oid + b" blob 7\n" + body[:4], "incomplete .* payload"),
            (oid + b" blob 7\n" + body + b"x", "batch terminator"),
        ):
            with self.subTest(message=message), self.assertRaisesRegex(verify.VerificationError, message):
                b"".join(verify.git_object_chunks(io.BytesIO(data), oid, b"blob", verify.GIT_OUTPUT_LIMIT))

    def test_foreign_git_directory_and_index_cannot_redirect_revision_check(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-git-environment-test-") as directory:
            work = Path(directory)
            pinned = work / "pinned"
            foreign = work / "foreign"
            for repository in (pinned, foreign):
                repository.mkdir()
                (repository / "input.lean").write_text(f"-- {repository.name}\n")
            pinned_revision = self.commit(pinned)
            foreign_revision = self.commit(foreign)
            self.assertNotEqual(pinned_revision, foreign_revision)
            index = str(foreign / ".git/index")
            unfiltered = self.env | {"GIT_DIR": str(foreign / ".git"), "GIT_INDEX_FILE": index}
            self.assertEqual(verify.capture(["git", "rev-parse", "HEAD"], pinned, unfiltered), foreign_revision)
            self.assertTrue(verify.capture(
                ["git", "status", "--porcelain", "--untracked-files=no"], pinned,
                self.env | {"GIT_INDEX_FILE": index},
            ))

            with patch.dict(verify.os.environ, unfiltered, clear=True):
                env = verify.verification_env()
            verify.check_revision(pinned, pinned_revision, env, work / "tool-failure.log")

    def test_pinned_revision_and_object_reads_do_not_run_fsmonitor(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-git-monitor-test-") as directory:
            work = Path(directory)
            repository = work / "source"
            repository.mkdir()
            source = repository / "input.lean"
            source.write_text("-- committed input\n")
            binary = bytes(range(256)) * 1024
            (repository / "fixture.bin").write_bytes(binary)
            revision = self.commit(repository)
            marker = work / "monitor-ran"
            hook = work / "monitor"
            hook.write_text(f"#!/bin/sh\ntouch {quote(str(marker))}\nprintf 'token\\000'\n")
            hook.chmod(0o700)
            self.git(repository, "config", "core.fsmonitor", str(hook))
            source.write_text("-- edited working copy\n")
            self.git(repository, "status", "--porcelain", "--untracked-files=no")
            self.assertTrue(marker.is_file())
            marker.unlink()

            destination = work / "pinned"
            failure_log = work / "tool-failure.log"
            verify.check_revision(repository, revision, self.env, failure_log)
            verify.materialize_tree(repository, revision, destination, self.env, failure_log)
            self.assertFalse(marker.exists())
            self.assertEqual((destination / source.name).read_text(), "-- committed input\n")
            self.assertEqual((destination / "fixture.bin").read_bytes(), binary)

    def test_binary_git_payload_overflow_leaves_only_bounded_text_diagnostics(self):
        with tempfile.TemporaryDirectory(prefix="frame-advance-git-budget-test-") as directory:
            work = Path(directory)
            repository = work / "source"
            repository.mkdir()
            limit = 128 * 1024
            (repository / "oversized.bin").write_bytes(b"\x00\xff" * limit)
            revision = self.commit(repository)
            destination = work / "pinned"
            failure_log = work / "tool-failure.log"
            with (
                patch.object(verify, "GIT_OUTPUT_LIMIT", limit),
                self.assertRaisesRegex(verify.ToolFailure, "Git object output limit") as error,
            ):
                verify.materialize_tree(repository, revision, destination, self.env, failure_log)
            self.assertEqual(error.exception.saved_log, failure_log)
            self.assertLessEqual(failure_log.stat().st_size, verify.TEXT_OUTPUT_LIMIT)
            self.assertFalse((destination / "oversized.bin").exists())

    def test_pinned_build_sources_isolate_edits_hidden_from_git_status(self):
        for flag in ("--assume-unchanged", "--skip-worktree"):
            with self.subTest(flag=flag), tempfile.TemporaryDirectory(prefix="frame-advance-source-test-") as directory:
                source = Path(directory) / "source"
                work = Path(directory) / "work"
                backend = source / verify.LEAN_BACKEND
                package_dir = Path(".lake/packages/Dependency")
                package = backend / package_dir
                package.mkdir(parents=True)
                dependency_source = package / "Dependency.lean"
                pinned_source = b"def marker : Nat := 1\r\n"
                dependency_source.write_bytes(pinned_source)
                (package / ".gitattributes").write_text("Dependency.lean -text export-ignore\n")
                dependency_pin = self.commit(package)
                manifest_file = backend / "lake-manifest.json"
                manifest = {
                    "version": "1.2.0", "packagesDir": ".lake/packages",
                    "packages": [{"name": "Dependency", "rev": dependency_pin, "subDir": None}],
                }
                manifest_file.write_text(json.dumps(manifest))
                (backend / "lean-toolchain").write_text(verify.PINS["lean_toolchain"] + "\n")
                (backend / ".gitignore").write_text(".lake/\n")
                aeneas_pin = self.commit(source)

                self.git(source, "update-index", flag, manifest_file.relative_to(source).as_posix())
                self.git(package, "update-index", flag, dependency_source.name)
                manifest_file.write_text("{}")
                dependency_source.write_text("syntactically invalid live dependency\n")
                live_artifact = package / ".lake/build/lib/lean/Dependency.olean"
                live_artifact.parent.mkdir(parents=True)
                live_artifact.write_bytes(b"stale working-tree output")
                for checkout in (source, package):
                    self.assertEqual(self.git(checkout, "status", "--porcelain", "--untracked-files=no"), "")

                with patch.dict(verify.PINS, aeneas_commit=aeneas_pin):
                    library, overrides, _ = verify.materialize_library(source, work, self.env)
                self.assertEqual(json.loads((library / manifest_file.name).read_text()), manifest)
                self.assertEqual((library / package_dir / dependency_source.name).read_bytes(), pinned_source)
                self.assertFalse((library / package_dir / ".lake/build").exists())
                self.assertEqual(json.loads(overrides.read_text())["packages"][0]["dir"], str(package_dir))


class CompiledAxiomGuardTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tool_env = verify.verification_env()
        pin = verify.PINS["lean_toolchain"]
        if not shutil.which("elan") or pin not in verify.capture(
            ["elan", "toolchain", "list"], verify.ROOT, cls.tool_env
        ).split():
            raise unittest.SkipTest(f"local Lean toolchain {pin} is unavailable")
        cls.lean = verify.capture(["elan", "which", "lean"], verify.ROOT, cls.tool_env)

    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="frame-advance-test-")
        self.addCleanup(directory.cleanup)
        self.work = Path(directory.name)
        self.env = self.tool_env | {"LEAN_PATH": str(self.work)}
        self.source = """namespace Helena.FrameAdvance
private def claim : Prop :=
  propext (Iff.rfl : True ↔ True) = propext (Iff.rfl : True ↔ True) ∧
  Classical.choice (Nonempty.intro ()) = Classical.choice (Nonempty.intro ()) ∧
  @Quot.sound Unit Eq () () rfl = @Quot.sound Unit Eq () () rfl
private theorem clean : claim := ⟨rfl, rfl, rfl⟩
""" + "".join(self.declaration(name) for name in verify.EXPECTED_THEOREMS) + "end Helena.FrameAdvance\n"

    def declaration(self, name):
        return f"theorem {name} : claim := clean\n"

    def compile_proofs(self, source):
        verify.check_axiom_guards(source)
        (self.work / "Proofs.lean").write_text(source)
        verify.compile_lean("Proofs", self.lean, self.work, self.work, self.env)

    def check_axioms(self):
        verify.check_compiled_axioms(self.lean, self.work, self.work, self.env)

    def inline_guards(self, names=verify.EXPECTED_THEOREMS):
        return "\n".join(verify.axiom_guard(name) for name in names) + "\n"

    def test_clean_compiled_proof_is_admitted(self):
        self.compile_proofs(self.source + self.inline_guards())
        self.check_axioms()

    def test_omitted_theorem_and_guard_fail_compiled_axiom_check(self):
        source = self.source.replace(self.declaration("two_prefixes_exact"), "")
        remaining = (name for name in verify.EXPECTED_THEOREMS if name != "two_prefixes_exact")
        self.compile_proofs(source + self.inline_guards(remaining))
        with self.assertRaisesRegex(verify.VerificationError, "Unknown constant.*two_prefixes_exact"):
            self.check_axioms()

    def test_commented_guards_cannot_hide_an_extra_axiom(self):
        source = self.source.replace(
            self.declaration("two_prefixes_exact"),
            "private axiom extra : True\n"
            "theorem two_prefixes_exact : claim ∧ True := ⟨clean, extra⟩\n",
        )
        self.compile_proofs(source + f"/-\n{self.inline_guards()}-/\n")
        with self.assertRaisesRegex(verify.VerificationError, r"(?s)depends on axioms:.*Helena\.FrameAdvance\.extra"):
            self.check_axioms()


if __name__ == "__main__":
    unittest.main()
