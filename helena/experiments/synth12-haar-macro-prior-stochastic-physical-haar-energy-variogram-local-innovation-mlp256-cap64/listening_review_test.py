#!/usr/bin/env python3
"""Invariant tests for the local-versus-dense listening review."""

from __future__ import annotations

import copy
import hashlib
import hmac
import importlib.util
import io
import json
import os
import py_compile
import shutil
import subprocess
import sys
import tempfile
import unittest
import wave
from argparse import Namespace
from contextlib import nullcontext, redirect_stdout
from dataclasses import replace
from pathlib import Path
from unittest import mock


MODULE_PATH = Path(__file__).with_name("listening_review.py")
ENGINE_PATH = (
    MODULE_PATH.parent.parent
    / "synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64"
    / "listening_review.py"
)
os.environ["HELENA_LISTENING_TEST_ENGINE_SHA256"] = hashlib.sha256(
    ENGINE_PATH.read_bytes()
).hexdigest()
os.environ["HELENA_LISTENING_TEST_REPOSITORY"] = str(MODULE_PATH.parents[2])
SPEC = importlib.util.spec_from_file_location("local_innovation_listening_review", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
review = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = review
SPEC.loader.exec_module(review)


def report(arm):
    value = {
        "project": "helena",
        "source": {"weights": "sha256:source"},
        "frame_split": {"fingerprint": "sha256:split"},
        "input_audio": [{"sha256": "sha256:audio"}],
        "evaluation_population": "held_out",
        "innovation_draw_policy": "draw-v1",
        "sample_seeds": list(review.SEEDS),
        "excerpt_samples": review.engine.EXCERPT_FRAMES, "excerpt_tokens": 192,
        "context_tokens": 160, "target_tokens": 32,
        "sample_rate": review.engine.SAMPLE_RATE, "channels": review.engine.CHANNELS,
        "selection_hop_samples": 98_304,
        "synthesis_path": "stochastic_physical_haar",
        "topology": {"topology": arm.topology},
        "training_learning_contract": arm.learning_contract,
        "objective": review.OBJECTIVE, "checkpoint_weights": arm.checkpoint_weights,
        "physical_energy_score": {"direct_baseline": {"weights": "sha256:baseline"}},
        "previews": [],
    }
    for source in review.SOURCES:
        files = []
        for control in review.REPORT_CONTROLS:
            shared = control in {"original", *review.SHARED_CONTROLS}
            identity = f"shared-{source}-{control}" if shared else f"{arm.name}-{source}-{control}"
            files.append(
                {
                    "control": control, "path": f"/{identity}.wav", "sha256": "sha256:" + identity,
                }
            )
        value["previews"].append(
            {
                "source_index": source, "block_index": review.BLOCK,
                "start_frame": 1_000_000 * (source + 1),
                "end_frame": 1_000_000 * (source + 1) + review.engine.EXCERPT_FRAMES,
                "files": files,
            }
        )
    return value


def local_rows(*, passing=24, catastrophic=False):
    rows = []
    for index in range(24):
        qualifies = index < passing
        rows.append(
            {
                "plausibility": 3 if qualifies else 2,
                "adherence": 3 if qualifies else 2,
                "severity": 4 if catastrophic and index == 0 else 0,
            }
        )
    return rows


def cell_reports(*, passing=True):
    value = 3 if passing else 2
    return [
        {
            "medians": {
                "local": {"plausibility": value, "adherence": value, "severity": 1},
                "dense": {"plausibility": 1, "adherence": 1, "severity": 4},
            }
        }
        for _ in review.SOURCES
    ]


def ensembles(*, local=3, dense=1):
    return {
        (architecture, source): local if architecture == "local" else dense
        for architecture in review.ARCHITECTURES
        for source in review.SOURCES
    }


def decision(
    *,
    rows=None,
    cells=None,
    direct_plausibility=2,
    direct_adherence=2,
    pair_wins=18,
    cell_wins=2,
    joint_pair_wins=None,
    joint_cell_wins=None,
    ensemble=None,
):
    return review.threshold_decision(
        rows if rows is not None else local_rows(),
        cells if cells is not None else cell_reports(),
        direct_plausibility,
        direct_adherence,
        {**{measure: pair_wins for measure in ("plausibility", "adherence", "severity")}, "joint": pair_wins if joint_pair_wins is None else joint_pair_wins},
        {**{measure: cell_wins for measure in ("plausibility", "adherence", "severity")}, "joint": cell_wins if joint_cell_wins is None else joint_cell_wins},
        ensemble if ensemble is not None else ensembles(),
    )


class ReportIdentityTests(unittest.TestCase):
    def test_recreated_arm_identities_are_closed(self):
        self.assertEqual(
            review.LOCAL,
            review.Arm(
                "local",
                "19df4efabf51a4a58fa6d428ac49b75b5fd28553ed29f25950a51464c15e009c",
                "stochastic_physical_haar_local_innovation_mlp256_cap64_v1",
                "stochastic_physical_haar_energy_variogram_local_innovation_mlp256_cap64",
                "sha256:5038b8f8a507fd036245129cf650374fd32215a1d1e0c8500f2ac821ca616f8a",
            ),
        )
        self.assertEqual(
            review.DENSE,
            review.Arm(
                "dense",
                "76e870ee003c83853d60e980ab7e1ffc39e2131b4329f4a13337467db6686915",
                "stochastic_physical_haar_energy_mlp256_cap64_v1",
                "stochastic_physical_haar_energy_variogram_mlp256_cap64",
                "sha256:b9dc8ff2adf7cf4a65225fad0f3994da01fef254bfa4d5fc8d70628d9edbb652",
            ),
        )

    def test_study_identity_binds_both_report_digests(self):
        expected = review.engine.digest(
            review.engine.json_bytes(
                {
                    "dense_report_sha256": "sha256:" + review.DENSE_REPORT_SHA256,
                    "local_report_sha256": "sha256:" + review.LOCAL_REPORT_SHA256,
                }
            )
        )
        self.assertEqual(review.STUDY_ID, expected)

    def test_exact_reports_are_matched(self):
        local_report = report(review.LOCAL)
        dense_report = report(review.DENSE)
        local = review.expected_previews(local_report, review.LOCAL)
        dense = review.expected_previews(dense_report, review.DENSE)
        review.require_matched_reports(local_report, dense_report, local, dense)

    def test_wrong_learning_contract_is_rejected(self):
        value = report(review.LOCAL)
        value["training_learning_contract"] = review.DENSE.learning_contract
        with self.assertRaisesRegex(review.engine.ReviewError, "identity changed"):
            review.expected_previews(value, review.LOCAL)

    def test_duplicate_preview_control_is_rejected(self):
        value = report(review.LOCAL)
        value["previews"][0]["files"].append(copy.deepcopy(value["previews"][0]["files"][0]))
        with self.assertRaisesRegex(review.engine.ReviewError, "control is duplicated"):
            review.expected_previews(value, review.LOCAL)

    def test_frozen_source_drift_is_rejected(self):
        local_report = report(review.LOCAL)
        dense_report = report(review.DENSE)
        dense_report["frame_split"] = {"fingerprint": "sha256:other"}
        with self.assertRaisesRegex(review.engine.ReviewError, "frozen study identity"):
            review.require_matched_reports(
                local_report,
                dense_report,
                review.expected_previews(local_report, review.LOCAL),
                review.expected_previews(dense_report, review.DENSE),
            )

    def test_shared_control_drift_is_rejected(self):
        local_report = report(review.LOCAL)
        dense_report = report(review.DENSE)
        identity = next(
            item
            for item in dense_report["previews"][0]["files"]
            if item["control"] == "four-channel-identity"
        )
        identity["sha256"] = "sha256:drift"
        with self.assertRaisesRegex(review.engine.ReviewError, "shared four-channel-identity"):
            review.require_matched_reports(
                local_report,
                dense_report,
                review.expected_previews(local_report, review.LOCAL),
                review.expected_previews(dense_report, review.DENSE),
            )

    def test_quality_grid_has_every_declared_control(self):
        self.assertEqual(len(review.QUALITY_CONTROLS), 19)
        self.assertEqual(len(review.QUALITY_CONTROLS) * len(review.SOURCES), 57)
        self.assertEqual(
            {control for control in review.QUALITY_CONTROLS if control.startswith("local-seed-")},
            {f"local-seed-{seed}" for seed in review.SEEDS},
        )
        self.assertEqual(
            {control for control in review.QUALITY_CONTROLS if control.startswith("dense-seed-")},
            {f"dense-seed-{seed}" for seed in review.SEEDS},
        )


class SourceIdentityTests(unittest.TestCase):
    def test_nonisolated_startup_rejects_before_shadow_imports(self):
        with tempfile.TemporaryDirectory(dir=MODULE_PATH.parent) as directory:
            root = Path(directory)
            wrapper = root / "listening_review.py"
            marker = root / "executed"
            shutil.copyfile(MODULE_PATH, wrapper)
            (root / "fcntl.py").write_text(
                f"from pathlib import Path\nPath({str(marker)!r}).touch()\n"
            )
            completed = subprocess.run(
                ("/usr/bin/python3", str(wrapper), "--help"),
                cwd=root,
                capture_output=True,
                text=True,
                timeout=10,
            )
            self.assertNotEqual(completed.returncode, 0)
            self.assertIn("requires isolated Python", completed.stderr)
            self.assertFalse(marker.exists())

    def test_adjacent_untracked_engine_cannot_execute(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            wrapper = root / "listening_review.py"
            adjacent = root / "listening_review_engine.py"
            marker = root / "executed"
            wrapper.write_text("# wrapper\n")
            adjacent.write_text(f"from pathlib import Path\nPath({str(marker)!r}).touch()\n")
            previous = sys.modules.get("listening_review_engine")
            try:
                with mock.patch.object(review, "__file__", str(wrapper)):
                    loaded, loaded_bytes = review.load_engine()
                self.assertEqual(Path(loaded.__file__), ENGINE_PATH)
                self.assertEqual(loaded_bytes, ENGINE_PATH.read_bytes())
                self.assertFalse(marker.exists())
            finally:
                if previous is None:
                    sys.modules.pop("listening_review_engine", None)
                else:
                    sys.modules["listening_review_engine"] = previous

    def test_executable_scorer_rejects_test_engine_injection(self):
        with (
            mock.patch.object(review, "__name__", "__main__"),
            self.assertRaisesRegex(RuntimeError, "unavailable to the executable scorer"),
        ):
            review.load_engine()

    def test_executable_scorer_rejects_test_repository_injection(self):
        with (
            mock.patch.object(review, "__name__", "__main__"),
            self.assertRaisesRegex(RuntimeError, "unavailable to the executable scorer"),
        ):
            review.repository_path()

    def test_source_loader_ignores_a_valid_divergent_bytecode_cache(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "cached.py"
            source.write_text("VALUE = 'cache'\n")
            py_compile.compile(str(source), doraise=True)
            metadata = source.stat()
            source.write_text("VALUE = 'bytes'\n")
            os.utime(source, ns=(metadata.st_atime_ns, metadata.st_mtime_ns))

            cached_spec = importlib.util.spec_from_file_location("cached_engine_test", source)
            assert cached_spec is not None and cached_spec.loader is not None
            cached = importlib.util.module_from_spec(cached_spec)
            cached_spec.loader.exec_module(cached)
            self.assertEqual(cached.VALUE, "cache")

            exact, loaded_bytes = review.load_source_module(source, "exact_engine_test", 4096)
            try:
                self.assertEqual(exact.VALUE, "bytes")
                self.assertEqual(loaded_bytes, b"VALUE = 'bytes'\n")
            finally:
                sys.modules.pop("exact_engine_test", None)

    def test_launcher_content_and_mode_are_bound(self):
        with tempfile.TemporaryDirectory(dir=MODULE_PATH.parent) as directory:
            root = Path(directory)
            wrapper = root / "listening_review.py"
            engine = root / "listening_review_engine.py"
            launcher = root / "listening-review.command"
            shutil.copyfile(MODULE_PATH, wrapper)
            shutil.copyfile(Path(review.engine.__file__), engine)
            shutil.copyfile(MODULE_PATH.with_name("listening-review.command"), launcher)
            wrapper.chmod(0o755)
            engine.chmod(0o755)
            launcher.chmod(0o755)
            protocol = MODULE_PATH.with_name("LISTENING_REVIEW.adoc")
            with (
                mock.patch.object(review, "__file__", str(wrapper)),
                mock.patch.object(review.engine, "__file__", str(engine)),
                mock.patch.object(review, "require_canonical_path"),
            ):
                scorer_sha, protocol_sha = review.source_identity(protocol)
                args = Namespace(
                    expected_scorer_sha256=scorer_sha,
                    expected_protocol_sha256=protocol_sha,
                )
                review.require_source_identity(args, protocol)
                original = review.source_identity(protocol)
                launcher.chmod(0o644)
                with self.assertRaisesRegex(review.engine.ReviewError, "source mode changed"):
                    review.source_identity(protocol)
                launcher.chmod(0o755)
                self.assertEqual(review.source_identity(protocol), original)
                launcher.write_bytes(launcher.read_bytes() + b"\n# drift\n")
                with self.assertRaisesRegex(review.engine.ReviewError, "source snapshot identity changed"):
                    review.require_source_identity(args, protocol)

    def test_copied_scorer_is_outside_the_canonical_bundle(self):
        with tempfile.TemporaryDirectory(dir=MODULE_PATH.parent) as directory:
            copied = Path(directory) / "listening_review.py"
            shutil.copyfile(MODULE_PATH, copied)
            with mock.patch.object(review, "__file__", str(copied)), self.assertRaisesRegex(
                review.engine.ReviewError, "canonical repository path"
            ):
                review.source_identity(MODULE_PATH.with_name("LISTENING_REVIEW.adoc"))
            with mock.patch.object(review.engine, "bounded_file", side_effect=FileNotFoundError), self.assertRaisesRegex(
                review.engine.ReviewError, "could not authenticate"
            ):
                review.bundle_member(review.PurePosixPath("missing"), copied, 1024, 0o755)

    def test_launcher_delegates_to_the_isolated_scorer(self):
        launcher = MODULE_PATH.with_name("listening-review.command").read_text()
        self.assertIn("/usr/bin/python3 -I -S -B", launcher)
        self.assertIn('exec "${python[@]}" prepare', launcher)
        self.assertIn(review.KEY_NAME, launcher)
        self.assertIn(review.QUALITY_PACKAGE_NAME, launcher)
        self.assertIn(review.ENSEMBLE_PACKAGE_NAME, launcher)
        self.assertNotIn("--source-revision", launcher)
        self.assertNotIn("--expected-scorer-sha256", launcher)


class InvocationTests(unittest.TestCase):
    def test_direct_scorer_authenticates_the_tracked_bundle(self):
        protocol = MODULE_PATH.with_name("LISTENING_REVIEW.adoc")
        scorer_sha, protocol_sha = review.source_identity(protocol)
        args = Namespace(
            expected_scorer_sha256=scorer_sha,
            expected_protocol_sha256=protocol_sha,
        )
        with (
            mock.patch.object(review, "tracked_source_identity", return_value=(scorer_sha, protocol_sha)),
            mock.patch.object(
                review,
                "git_value",
                side_effect=("1" * 40, str(review.REPOSITORY), ""),
            ),
        ):
            self.assertEqual(review.authenticated_source_revision(args, protocol), "1" * 40)

    def test_copied_bundle_cannot_supply_its_own_expected_digest(self):
        protocol = MODULE_PATH.with_name("LISTENING_REVIEW.adoc")
        scorer_sha, protocol_sha = review.source_identity(protocol)
        args = Namespace(
            expected_scorer_sha256=scorer_sha,
            expected_protocol_sha256=protocol_sha,
        )
        with (
            mock.patch.object(
                review,
                "tracked_source_identity",
                return_value=("sha256:" + "0" * 64, protocol_sha),
            ),
            self.assertRaisesRegex(review.engine.ReviewError, "does not match clean HEAD"),
        ):
            review.authenticated_source_revision(args, protocol)

    def test_dirty_repository_is_rejected(self):
        protocol = MODULE_PATH.with_name("LISTENING_REVIEW.adoc")
        scorer_sha, protocol_sha = review.source_identity(protocol)
        args = Namespace(
            expected_scorer_sha256=scorer_sha,
            expected_protocol_sha256=protocol_sha,
        )
        with (
            mock.patch.object(review, "tracked_source_identity", return_value=(scorer_sha, protocol_sha)),
            mock.patch.object(
                review,
                "git_value",
                side_effect=("1" * 40, str(review.REPOSITORY), " M todos.adoc"),
            ),
            self.assertRaisesRegex(review.engine.ReviewError, "does not match clean HEAD"),
        ):
            review.authenticated_source_revision(args, protocol)

    def test_operation_paths_are_closed_over_the_study_layout(self):
        run_root = Path("/run")
        custody = Path("/custody")
        args = Namespace(
            mode="prepare",
            local_report=str(run_root / review.LOCAL_EVIDENCE_NAME / "evaluation-report.json"),
            dense_report=str(run_root / review.DENSE_EVIDENCE_NAME / "evaluation-report.json"),
            custody_root=str(custody),
            output=str(custody / review.QUALITY_PACKAGE_NAME),
            key_output=str(run_root / review.KEY_NAME),
        )
        self.assertEqual(review.operation_paths(args).run_root, run_root)
        args.output = str(custody / "attacker-selected-name")
        with self.assertRaisesRegex(review.engine.ReviewError, "operation paths changed"):
            review.operation_paths(args)

    def test_nonisolated_runtime_is_rejected(self):
        flags = Namespace(isolated=0, no_site=1)
        with (
            mock.patch.object(review.sys, "flags", flags),
            self.assertRaisesRegex(review.engine.ReviewError, "isolated Python"),
        ):
            review.require_isolated_runtime()

    def test_score_and_mutations_share_the_operation_lock(self):
        self.assertIn("score", review.LOCKED_MODES)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with review.operation_lock(root):
                with self.assertRaisesRegex(review.engine.ReviewError, "owns the lock"):
                    with review.operation_lock(root):
                        self.fail("contending operation acquired the lock")

    def test_interrupted_commitment_staging_cannot_pollute_the_private_tree(self):
        with tempfile.TemporaryDirectory() as directory:
            run_root = Path(directory)
            key_root = run_root / review.KEY_NAME
            key_root.mkdir(mode=0o700)
            for phase in ("quality", "ensemble"):
                with self.subTest(phase=phase):
                    staged = Path(
                        review.engine.tempfile.mkdtemp(
                            prefix=f".{phase}-commitment.staging-",
                            dir=key_root,
                        )
                    )
                    (staged / "interrupted").write_text("partial\n")
                    self.assertEqual(staged.parent, run_root)
                    self.assertNotIn(key_root, staged.parents)
                    self.assertTrue(staged.name.startswith(f".{review.KEY_NAME}.{phase}-"))

    def test_commitment_staging_rejects_an_untrusted_parent(self):
        with tempfile.TemporaryDirectory() as directory:
            parent = Path(directory) / "shared"
            parent.mkdir(mode=0o700)
            parent.chmod(0o777)
            key_root = parent / review.KEY_NAME
            key_root.mkdir(mode=0o700)
            with self.assertRaisesRegex(review.engine.ReviewError, "staging parent custody"):
                review.commitment_staging_directory(key_root, "quality")
            self.assertEqual(list(parent.iterdir()), [key_root])

    def test_ensemble_custody_rejects_mode_acl_owner_and_link_drift(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "ensemble"
            root.mkdir(mode=0o700)
            subprocess.run(("/bin/chmod", "+a", "everyone allow read", str(root)), check=True)
            with self.assertRaisesRegex(review.engine.ReviewError, "custody ACL is invalid"):
                review.require_private_path(root, 0o700, "ensemble package", directory=True)
            review.require_private_path(root, 0o700, "ensemble package", directory=True, clear_acl=True)
            audio = root / "audio.wav"
            audio.write_text("audio")
            audio.chmod(0o600)
            manifest = {"files": [{"path": "audio.wav"}]}
            review.require_manifest_custody(root, manifest, "ensemble package")
            for drift in ("mode", "acl", "owner", "link"):
                with self.subTest(drift=drift):
                    if drift == "mode": audio.chmod(0o644)
                    elif drift == "acl": subprocess.run(("/bin/chmod", "+a", "everyone allow read", str(audio)), check=True)
                    elif drift == "link": os.link(audio, root.parent / "outside-link")
                    patch = mock.patch.object(review.os, "geteuid", return_value=os.geteuid() + 1) if drift == "owner" else nullcontext()
                    with patch, self.assertRaises(review.engine.ReviewError):
                        review.require_manifest_custody(root, manifest, "ensemble package")
                    if drift == "mode": audio.chmod(0o600)
                    elif drift == "acl": review.require_private_path(audio, 0o600, "ensemble package", directory=False, clear_acl=True)
                    elif drift == "link": (root.parent / "outside-link").unlink()

    def test_quality_response_commitment_rejects_replacement(self):
        with tempfile.TemporaryDirectory() as directory:
            run_root = Path(directory)
            key_root = run_root / review.KEY_NAME
            key_root.mkdir(mode=0o700)
            original = b'{"listener_id":"first"}\n'
            review.committed_response(key_root, "quality", original)
            self.assertEqual(
                review.committed_response(key_root, "quality", original).name,
                f".{review.KEY_NAME}.quality-response-commitment",
            )
            with self.assertRaisesRegex(review.engine.ReviewError, "differs from irreversible"):
                review.committed_response(
                    key_root,
                    "quality",
                    b'{"listener_id":"replacement"}\n',
                )
            self.assertEqual(
                (review.response_commitment_path(key_root, "quality") / "response.json").read_bytes(),
                original,
            )

    def test_response_consumers_wait_for_the_rename_durability_barrier(self):
        with tempfile.TemporaryDirectory() as directory:
            key_root = Path(directory) / review.KEY_NAME
            key_root.mkdir(mode=0o700)
            response = {"listener_id": "listener"}
            response_data = review.engine.json_bytes(response)
            preparation_contract = {
                "schema_version": review.engine.SCHEMA,
                "study_id": review.STUDY_ID,
                "preparation_id": "sha256:preparation",
                "ensemble_package_manifest_sha256": "sha256:ensemble",
            }
            original_fsync_directory = review.fsync_directory

            def fail_parent_sync(path, kind):
                if kind == "response commitment parent":
                    raise review.engine.ReviewError("injected parent sync failure")
                return original_fsync_directory(path, kind)

            with (
                mock.patch.object(review, "fsync_directory", side_effect=fail_parent_sync),
                mock.patch.object(review.engine, "calibration_passes") as calibration,
                self.assertRaisesRegex(review.engine.ReviewError, "injected parent sync failure"),
            ):
                review.quality_contract_after_response_commit(
                    key_root,
                    preparation_contract,
                    response,
                    response_data,
                    {},
                )
            calibration.assert_not_called()
            self.assertTrue(review.response_commitment_path(key_root, "quality").is_dir())
            with mock.patch.object(review.engine, "calibration_passes", return_value=True):
                recovered = review.quality_contract_after_response_commit(
                    key_root, preparation_contract, response, response_data, {}
                )
            self.assertTrue(recovered["calibration_valid"])

            with mock.patch.object(review, "fsync_directory", side_effect=fail_parent_sync), mock.patch.object(
                review.engine, "commit_ensemble"
            ) as delegate, self.assertRaisesRegex(review.engine.ReviewError, "injected parent sync failure"):
                review.commit_engine_ensemble(Namespace(), key_root, Path("/response"), response, response_data)
            delegate.assert_not_called()
            self.assertTrue(review.response_commitment_path(key_root, "ensemble").is_dir())
            with mock.patch.object(review.engine, "commit_ensemble") as delegate:
                review.commit_engine_ensemble(Namespace(), key_root, Path("/response"), response, response_data)
            delegate.assert_called_once()

    def test_ensemble_delegate_cannot_reread_replaced_response(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "response.json"
            raw = {"listener_id": "listener", "ensembles": []}
            response_data = review.engine.json_bytes(raw)
            path.write_bytes(response_data)
            def replace_response(unused_args):
                path.write_text('{"listener_id":"replacement","ensembles":[]}\n')
                review.engine.load_json(path, review.engine.MAX_RESPONSE, "ensemble response")
            with mock.patch.object(review.engine, "commit_ensemble", side_effect=replace_response), self.assertRaisesRegex(
                review.engine.ReviewError, "changed after commitment"
            ):
                review.commit_engine_ensemble(Namespace(), Path(directory) / review.KEY_NAME, path, raw, response_data)

    def test_every_publication_waits_for_its_parent_sync(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            original = review.fsync_directory

            def fail_parent(path, kind):
                if kind.endswith(" parent"):
                    raise review.engine.ReviewError("injected publication sync failure")
                return original(path, kind)

            phases = {
                "private key": True, "quality package": True, "quality commitment": True,
                "ensemble package": False, "ensemble commitment": False,
            }
            for kind, staged_phase in phases.items():
                with self.subTest(kind=kind):
                    tree, destination = root / f"{kind}.staged", root / kind
                    tree.mkdir()
                    (tree / "file").write_text("complete\n")
                    operation = lambda: review.publish_staged_tree(tree, destination, kind) if staged_phase else review.run_engine_publication(
                        lambda unused: review.engine.Path(tree).rename(destination), Namespace(), kind
                    )
                    with mock.patch.object(review, "fsync_directory", side_effect=fail_parent), self.assertRaisesRegex(
                        review.engine.ReviewError, "injected publication sync failure"
                    ):
                        operation()
                    self.assertEqual((destination / "failed").read_text(), "publication durability failed\n")
                    if staged_phase:
                        retry = root / f"{kind}.retry"
                        retry.mkdir()
                        with self.assertRaisesRegex(review.engine.ReviewError, "appeared during publication"):
                            review.publish_staged_tree(retry, destination, kind)

    def test_unauthenticated_public_partial_is_not_modified(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            quality = root / review.QUALITY_PACKAGE_NAME
            quality.mkdir(mode=0o700)
            existing = quality / "failed"
            existing.write_text("unrelated\n")
            paths = review.OperationPaths(
                root,
                root / review.KEY_NAME,
                quality,
                root / review.ENSEMBLE_PACKAGE_NAME,
            )
            with self.assertRaisesRegex(review.engine.ReviewError, "unauthenticated"):
                review.reject_partial_preparation(paths, Namespace())
            self.assertEqual(existing.read_text(), "unrelated\n")

    def test_stale_destinations_are_rejected_before_preparation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            ensemble = root / review.ENSEMBLE_PACKAGE_NAME
            ensemble.mkdir(mode=0o700)
            sentinel = ensemble / "existing"
            sentinel.write_text("preserve\n")
            paths = review.OperationPaths(
                root,
                root / review.KEY_NAME,
                root / review.QUALITY_PACKAGE_NAME,
                ensemble,
            )
            with self.assertRaisesRegex(review.engine.ReviewError, "ensemble package already exists"):
                review.reject_partial_preparation(paths, Namespace())
            self.assertFalse(paths.key_root.exists())
            self.assertFalse(paths.quality_package.exists())
            self.assertEqual(sentinel.read_text(), "preserve\n")
            shutil.rmtree(ensemble)
            for phase in ("quality", "ensemble"):
                stale = review.response_commitment_path(paths.key_root, phase)
                stale.mkdir()
                with self.subTest(phase=phase), self.assertRaisesRegex(
                    review.engine.ReviewError, "response commitment already exists"
                ):
                    review.require_empty_preparation_destinations(
                        paths.quality_package, paths.key_root, paths.ensemble_package
                    )
                stale.rmdir()

    def test_authenticated_private_partial_gets_an_exclusive_terminal_marker(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            key = root / review.KEY_NAME
            key.mkdir(mode=0o700)
            paths = review.OperationPaths(
                root,
                key,
                root / review.QUALITY_PACKAGE_NAME,
                root / review.ENSEMBLE_PACKAGE_NAME,
            )
            with (
                mock.patch.object(review, "authenticate_partial_key") as authenticate,
                self.assertRaisesRegex(review.engine.ReviewError, "interrupted preparation"),
            ):
                review.reject_partial_preparation(paths, Namespace())
            authenticate.assert_called_once_with(paths, mock.ANY)
            self.assertEqual(
                (key / "failed").read_text(),
                "preparation publication was interrupted\n",
            )

    def test_existing_failure_marker_is_not_truncated(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            existing = root / "failed"
            existing.write_text("preserve\n")
            with self.assertRaisesRegex(review.engine.ReviewError, "could not be invalidated"):
                review.write_failure_marker(root, "replacement")
            self.assertEqual(existing.read_text(), "preserve\n")

    def test_later_phase_requires_descendant_preparation_history(self):
        key = {"preparation_revision": "0" * 40}

        def verify(git):
            with mock.patch.object(review, "load_private_key", return_value=key), mock.patch.object(
                review, "require_private_tree"
            ), mock.patch.object(
                review, "_engine_verify_preparation", return_value=({}, {}, key, {})
            ), mock.patch.object(
                review, "authenticated_source_revision", return_value="1" * 40
            ), mock.patch.object(review, "git_value", side_effect=git):
                return review.verify_preparation(
                    Path("/quality"), Path("/key/unblinding-key.json"), Path("/contract.json"),
                    Path("/protocol.adoc"), Namespace(), committed=False,
                )

        error = review.engine.ReviewError("not ancestor")
        with self.assertRaisesRegex(review.engine.ReviewError, "clean HEAD lineage"):
            verify(error)
        self.assertEqual(verify([""]), ({}, {}, key, {}))

    def test_later_phase_lineage_uses_unreplaced_git(self):
        with (
            mock.patch.object(review, "git_value", return_value="") as lineage,
        ):
            review.require_revision_ancestor("0" * 40, "1" * 40)
        lineage.assert_called_once_with("merge-base", "--is-ancestor", "0" * 40, "1" * 40)

    def test_git_reads_ignore_replacement_objects(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def git(*arguments, input_data=None):
                return subprocess.run(
                    ("/usr/bin/git", "-C", str(root), *arguments),
                    input=input_data,
                    capture_output=True,
                    check=True,
                    text=True,
                ).stdout.strip()

            git("init", "--quiet")
            git("config", "user.name", "Helen Test")
            git("config", "user.email", "helen@example.invalid")
            tracked = root / "tracked.txt"
            tracked.write_text("reviewed\n")
            git("add", "tracked.txt")
            git("commit", "--quiet", "-m", "reviewed")
            reviewed = git("rev-parse", "HEAD")
            tracked.write_text("replacement\n")
            git("add", "tracked.txt")
            tree = git("write-tree")
            replacement = git("commit-tree", tree, "-p", reviewed, input_data="replacement\n")
            tracked.write_text("reviewed\n")
            git("add", "tracked.txt")
            git("replace", reviewed, replacement)
            self.assertEqual(git("show", "HEAD:tracked.txt"), "replacement")
            with mock.patch.object(review, "REPOSITORY", root):
                self.assertEqual(
                    review.git_output("show", "HEAD:tracked.txt", text=False),
                    b"reviewed\n",
                )


class ListenerIdentityTests(unittest.TestCase):
    def test_quality_and_ensemble_responses_require_nonempty_listener(self):
        quality_public = {
            "schema_version": 1, "study_id": "study", "preparation_id": "preparation",
            "quality_trials": [{"trial_id": "quality-01"}],
        }
        ensemble_public = {
            "schema_version": 1, "study_id": "study", "preparation_id": "preparation",
            "ensembles": [{"ensemble_id": "ensemble-01"}],
        }
        quality = {
            "schema_version": 1, "study_id": "study", "preparation_id": "preparation",
            "listener_id": None, "quality_trials": [{
                "trial_id": "quality-01", "plausibility": 3, "adherence": 3,
                "severity": 1, "notes": "",
            }],
        }
        ensemble = {
            "schema_version": 1, "study_id": "study", "preparation_id": "preparation", "listener_id": None,
            "ensembles": [{"ensemble_id": "ensemble-01", "diversity": 3, "notes": ""}],
        }
        for listener in (None, "", " listener "):
            quality["listener_id"] = listener
            ensemble["listener_id"] = listener
            with self.assertRaisesRegex(review.engine.ReviewError, "listener identity is required"):
                review.checked_quality_response(quality, quality_public)
            with self.assertRaisesRegex(review.engine.ReviewError, "listener identity is required"):
                review.checked_ensemble_response(ensemble, ensemble_public)

        quality["listener_id"] = "listener"
        ensemble["listener_id"] = "listener"
        self.assertEqual(review.checked_quality_response(quality, quality_public)["listener_id"], "listener")
        self.assertEqual(review.checked_ensemble_response(ensemble, ensemble_public)["listener_id"], "listener")
        self.assertIn("Listener ID is required", review.engine.HTML)
        self.assertNotIn("Listener ID, optional", review.engine.HTML)

    def test_quality_and_ensemble_listener_must_match(self):
        with self.assertRaisesRegex(review.engine.ReviewError, "listeners differ"):
            review.require_same_listener(
                {"listener_id": "quality-listener"},
                {"listener_id": "ensemble-listener"},
            )


class PreparationTests(unittest.TestCase):
    def test_preparation_keeps_quality_and_ensemble_identities_private(self):
        with tempfile.TemporaryDirectory(dir=MODULE_PATH.parent) as directory:
            root = Path(directory)
            custody = root / "custody"
            private = root / "private"
            custody.mkdir()
            private.mkdir()
            params = wave._wave_params(2, 2, review.engine.SAMPLE_RATE, 16, "NONE", "not compressed")
            wav = review.engine.wave_bytes(params, bytes(16 * 2 * 2))
            wav_path = root / "source.wav"
            wav_path.write_bytes(wav)
            wav_sha = review.engine.digest(wav)

            reports = []
            arms = []
            for arm in (review.LOCAL, review.DENSE):
                value = report(arm)
                value["excerpt_samples"] = 16
                for preview in value["previews"]:
                    for item in preview["files"]:
                        item["path"] = str(wav_path)
                        item["sha256"] = wav_sha
                data = review.engine.json_bytes(value)
                report_path = root / f"{arm.name}.json"
                report_path.write_bytes(data)
                reports.append(report_path)
                arms.append(replace(arm, report_sha256=review.engine.digest(data).removeprefix("sha256:")))

            scorer_sha, protocol_sha = review.source_identity(MODULE_PATH.with_name("LISTENING_REVIEW.adoc"))
            args = Namespace(
                local_report=str(reports[0]), dense_report=str(reports[1]),
                protocol=str(MODULE_PATH.with_name("LISTENING_REVIEW.adoc")), custody_root=str(custody),
                output=str(custody / "quality"), key_output=str(private / "key"),
                expected_scorer_sha256=scorer_sha, expected_protocol_sha256=protocol_sha,
            )
            with (
                mock.patch.object(review, "LOCAL", arms[0]),
                mock.patch.object(review, "DENSE", arms[1]),
                mock.patch.object(review.engine, "EXCERPT_FRAMES", 16),
                mock.patch.object(review.engine, "CONTEXT_FRAMES", 8),
                mock.patch.object(review.engine, "same_device", return_value=False),
                mock.patch.object(review.engine, "source_device_matches", return_value=False),
                mock.patch.object(review.os, "urandom", side_effect=lambda size: bytes([size]) * size),
                mock.patch.object(review, "authenticated_source_revision", return_value="0" * 40),
                redirect_stdout(io.StringIO()),
            ):
                review.prepare(args)

            public = json.loads((custody / "quality" / "study.json").read_text())
            key = json.loads((private / "key" / "unblinding-key.json").read_text())
            deferred = json.loads((private / "key" / "deferred-ensemble" / "study.json").read_text())
            self.assertEqual(len(public["quality_trials"]), 57)
            self.assertEqual(len(deferred["ensembles"]), 6)
            self.assertNotIn("architecture", json.dumps(public))
            self.assertNotIn("architecture", json.dumps(deferred))
            public_references = {item["reference"] for item in public["quality_trials"]}
            self.assertEqual(public_references, {item["path"] for item in key["references"]})
            secret = bytes([32]) * 32
            expected_references = {
                source: "audio/reference-"
                + hmac.new(secret, f"reference\0{source}".encode(), hashlib.sha256).hexdigest()[:16]
                + ".wav"
                for source in review.SOURCES
            }
            self.assertEqual(public_references, set(expected_references.values()))
            self.assertFalse(
                public_references
                & {f"audio/reference-{source + 1:02}.wav" for source in review.SOURCES}
            )
            self.assertEqual(
                {(item["path"], item["source"]) for item in key["references"]},
                {(path, source) for source, path in expected_references.items()},
            )
            self.assertEqual(
                {item["architecture"] for item in key["quality_trials"]},
                {"shared", "local", "dense"},
            )
            self.assertEqual(
                {(item["architecture"], item["source"]) for item in key["ensembles"]},
                {(architecture, source) for architecture in review.ARCHITECTURES for source in review.SOURCES},
            )
            args.authenticated_source_revision = "1" * 40
            with mock.patch.object(review, "git_value", return_value="") as lineage:
                review.authenticate_partial_key(
                    review.OperationPaths(
                        root,
                        private / "key",
                        custody / "quality",
                        custody / review.ENSEMBLE_PACKAGE_NAME,
                    ),
                    args,
                )
            lineage.assert_called_once_with("merge-base", "--is-ancestor", "0" * 40, "1" * 40)
            key_path = private / "key" / "unblinding-key.json"
            review.require_private_tree(key_path, key, committed=False, ensemble_committed=False)
            key_path.chmod(0o644)
            with self.assertRaisesRegex(review.engine.ReviewError, "private file custody is invalid"):
                review.require_private_tree(key_path, key, committed=False, ensemble_committed=False)


class DecisionTests(unittest.TestCase):
    def test_closed_decision_boundaries(self):
        ratings = ensembles()
        ratings[("local", 2)] = 2
        cases = (
            ("accepted", decision(), "listening_accepted_architecture_superiority", "architecture_superiority", True),
            ("pair threshold", decision(pair_wins=17), "listening_accepted_architecture_inconclusive", "architecture_superiority", False),
            ("disjoint wins", decision(joint_pair_wins=6, joint_cell_wins=0), "listening_accepted_architecture_inconclusive", "architecture_superiority", False),
            ("plausibility coverage", decision(rows=local_rows(passing=17)), "listening_rejected", "plausibility_coverage", False),
            ("adherence coverage", decision(rows=local_rows(passing=17)), "listening_rejected", "adherence_coverage", False),
            ("catastrophic", decision(rows=local_rows(catastrophic=True)), "listening_rejected", "no_catastrophic_failure", False),
            ("ensemble diversity", decision(ensemble=ratings), "listening_rejected", "local_ensemble_diversity", False),
            ("cell threshold", decision(cell_wins=1), "listening_accepted_architecture_inconclusive", "joint_cell_medians", False),
        )
        for name, result, outcome, check, expected in cases:
            with self.subTest(name=name):
                self.assertEqual(result["decision"], outcome)
                actual = result.get(check, result["absolute_checks"].get(check, result["comparative_checks"].get(check)))
                self.assertEqual(actual, expected)


if __name__ == "__main__":
    unittest.main()
