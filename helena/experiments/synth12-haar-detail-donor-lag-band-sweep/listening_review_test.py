#!/usr/bin/env python3
"""Invariant tests for the blinded fixed-lag donor review."""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import importlib.util
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
import wave
from pathlib import Path
from unittest import mock


MODULE_PATH = Path(__file__).with_name("listening_review.py")
SPEC = importlib.util.spec_from_file_location("listening_review_under_test", MODULE_PATH)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError(f"cannot load {MODULE_PATH}")
review = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = review
SPEC.loader.exec_module(review)

DIAGNOSTIC_MODULE_PATH = Path(__file__).with_name("listening_review_diagnostic.py")
DIAGNOSTIC_SPEC = importlib.util.spec_from_file_location(
    "listening_review_diagnostic_under_test", DIAGNOSTIC_MODULE_PATH
)
if DIAGNOSTIC_SPEC is None or DIAGNOSTIC_SPEC.loader is None:
    raise RuntimeError(f"cannot load {DIAGNOSTIC_MODULE_PATH}")
diagnostic = importlib.util.module_from_spec(DIAGNOSTIC_SPEC)
sys.modules[DIAGNOSTIC_SPEC.name] = diagnostic
DIAGNOSTIC_SPEC.loader.exec_module(diagnostic)


def write_wav(path: Path, sample: int) -> None:
    values = [
        ((sample * 257 + index * index * 17 + index * sample * 13) % 30_000) - 15_000
        for index in range(32)
    ]
    write_wav_samples(path, values)


def write_wav_samples(path: Path, values: list[int]) -> None:
    frames = b"".join(int(value).to_bytes(2, "little", signed=True) for value in values)
    with wave.open(str(path), "wb") as writer:
        writer.setnchannels(1)
        writer.setsampwidth(2)
        writer.setframerate(48_000)
        writer.writeframes(frames)


def decoded_wav(path: Path) -> tuple[object, bytes]:
    with wave.open(str(path), "rb") as reader:
        return reader.getparams(), reader.readframes(reader.getnframes())


class ListeningReviewDiagnosticTests(unittest.TestCase):
    def test_difference_metrics_use_interleaved_pcm_and_frame_windows(self) -> None:
        left = diagnostic.WavePcm(2, 48_000, 2, 2, (0, 0, 0, 0))
        right = diagnostic.WavePcm(2, 48_000, 2, 2, (3, -4, 0, 0))

        metrics = diagnostic.difference_metrics(left, right)

        self.assertEqual(metrics.rms_pcm, 2.5)
        self.assertEqual(metrics.peak_abs_pcm, 4)
        self.assertEqual(metrics.peak_frame, 0)
        self.assertEqual(metrics.best_10ms_squared_error_fraction, 1.0)
        self.assertEqual(metrics.best_10ms_start_frame, 0)

    def test_difference_metrics_reject_layout_mismatch(self) -> None:
        left = diagnostic.WavePcm(2, 48_000, 2, 1, (0, 0))
        right = diagnostic.WavePcm(1, 48_000, 2, 1, (0,))

        with self.assertRaisesRegex(diagnostic.DiagnosticError, "PCM layout"):
            diagnostic.difference_metrics(left, right)

    def test_full_scale_sample_count_includes_only_integer_rails(self) -> None:
        waveform = diagnostic.WavePcm(
            2, 48_000, 2, 2, (-32768, -32767, 32766, 32767)
        )

        self.assertEqual(diagnostic.full_scale_sample_count(waveform), 2)


class PreparedReview:
    def __init__(
        self,
        duplicate_cross_trial_pcm: bool = False,
        overlapping_targets: bool = False,
        shared_candidate_band: bool = False,
        drift_scorer_during_prepare: bool = False,
        replace_staged_file_during_prepare: bool = False,
    ) -> None:
        self.duplicate_cross_trial_pcm = duplicate_cross_trial_pcm
        self.overlapping_targets = overlapping_targets
        self.shared_candidate_band = shared_candidate_band
        self.drift_scorer_during_prepare = drift_scorer_during_prepare
        self.replace_staged_file_during_prepare = replace_staged_file_during_prepare
        self.temporary = tempfile.TemporaryDirectory(prefix="helena-listening-review-test-")
        self.root = Path(self.temporary.name)
        self.source = self.root / "source"
        self.custody = self.root / "custody"
        self.source.mkdir()
        self.custody.mkdir()
        self.template = self.root / "template.html"
        self.template.write_text("<script>__STUDY_JSON__</script>", encoding="utf-8")
        self.protocol = self.root / "protocol.adoc"
        self.protocol.write_text("fixed protocol\n", encoding="utf-8")
        self.scorer_copy = self.root / "listening_review.py"
        self.scorer_copy.write_bytes(MODULE_PATH.read_bytes())
        self.scorer_digest = review.sha256_bytes(self.scorer_copy.read_bytes())
        self.protocol_digest = review.sha256_bytes(self.protocol.read_bytes())
        self.report = self.root / "report.json"
        self.report.write_text(json.dumps(self._report()), encoding="utf-8")
        self.report_digest = hashlib.sha256(self.report.read_bytes()).hexdigest()
        self.package = self.custody / "participant"
        self.key_directory = self.root / "private-key"
        self.secret = hashlib.sha256(b"entropy-0").digest()
        entropy_index = 0

        def entropy(length: int) -> bytes:
            nonlocal entropy_index
            block = hashlib.sha256(f"entropy-{entropy_index}".encode()).digest()
            entropy_index += 1
            return block[:length]

        self.digest_patch = mock.patch.object(
            review, "EXPECTED_REPORT_SHA256", self.report_digest
        )
        self.digest_patch.start()
        args = argparse.Namespace(
            report=str(self.report),
            template=str(self.template),
            protocol=str(self.protocol),
            expected_scorer_sha256=self.scorer_digest,
            expected_protocol_sha256=self.protocol_digest,
            custody_root=str(self.custody),
            output=str(self.package),
            key_output=str(self.key_directory),
            source_revision="test-revision",
        )
        original_package_manifest = review.package_manifest
        drifted = False
        replaced = False

        def manifest_boundary(*manifest_args: object) -> object:
            nonlocal drifted, replaced
            if self.replace_staged_file_during_prepare and not replaced:
                staged_output = Path(manifest_args[0])
                candidate = staged_output / "audio" / "trial-01-candidate.wav"
                candidate.write_bytes(candidate.read_bytes() + b"x")
                replaced = True
            result = original_package_manifest(*manifest_args)
            if self.drift_scorer_during_prepare and not drifted:
                self.scorer_copy.write_bytes(self.scorer_copy.read_bytes() + b"\n")
                drifted = True
            return result

        try:
            with contextlib.ExitStack() as stack:
                stack.enter_context(mock.patch.object(review, "same_device", return_value=False))
                stack.enter_context(mock.patch.object(review.os, "urandom", side_effect=entropy))
                stack.enter_context(mock.patch.object(review, "__file__", str(self.scorer_copy)))
                stack.enter_context(contextlib.redirect_stdout(io.StringIO()))
                if (
                    self.drift_scorer_during_prepare
                    or self.replace_staged_file_during_prepare
                ):
                    stack.enter_context(
                        mock.patch.object(
                            review, "package_manifest", side_effect=manifest_boundary
                        )
                    )
                review.prepare(args)
        except Exception:
            self.close()
            raise
        self.key_path = self.key_directory / "unblinding-key.json"
        self.contract_path = self.key_directory / "listening-review-contract.generated.json"
        self.public = json.loads((self.package / "trials.json").read_text())
        self.key = json.loads(self.key_path.read_text())

    def close(self) -> None:
        self.digest_patch.stop()
        self.temporary.cleanup()

    def _report(self) -> dict[str, object]:
        previews = []
        sample = 1
        for lag_index, lag in enumerate(review.EXPECTED_LAGS):
            for source in review.EXPECTED_SOURCES:
                for slot in range(review.TARGETS_PER_CELL):
                    target_start = source * 10_000 + (lag_index * 3 + slot) * 100
                    files = []
                    for control in ("original", *review.CANDIDATE_CONTROLS):
                        path = self.source / f"{lag}-{source}-{slot}-{control}.wav"
                        write_wav(path, sample)
                        sample += 1
                        files.append(
                            {
                                "control": control,
                                "path": str(path),
                                "sha256": review.sha256_bytes(path.read_bytes()),
                            }
                        )
                    previews.append(
                        {
                            "lag_windows": lag,
                            "target_source": source,
                            "target_slot": slot,
                            "distance_seconds": lag / 8,
                            "target_start_frame": target_start,
                            "target_end_frame": target_start + 32,
                            "donor_start_frame": target_start + 64,
                            "donor_end_frame": target_start + 96,
                            "files": files,
                        }
                    )
        if self.duplicate_cross_trial_pcm:
            previews[1]["files"][0] = dict(previews[0]["files"][0])
        if self.overlapping_targets:
            previews[9]["target_start_frame"] = previews[0]["target_start_frame"]
            previews[9]["target_end_frame"] = previews[0]["target_end_frame"]
        if self.shared_candidate_band:
            base = [index * index * 7 - index * 19 for index in range(32)]
            for preview, offset in ((previews[0], 0), (previews[1], 1000)):
                for item in preview["files"][1:]:
                    path = Path(item["path"])
                    write_wav_samples(path, [value + offset for value in base])
                    item["sha256"] = review.sha256_bytes(path.read_bytes())
        return {"donor_previews": previews}

    def response(self, ratings: dict[str, int] | None = None) -> dict[str, object]:
        control_ratings = ratings or {control: 4 for control in review.CANDIDATE_CONTROLS}
        keyed = {trial["trial_id"]: trial for trial in self.key["trials"]}
        trials = []
        for public_trial in self.public["trials"]:
            key_trial = keyed[public_trial["trial_id"]]
            trials.append(
                {
                    "trial_id": public_trial["trial_id"],
                    "rating": control_ratings[key_trial["control"]],
                    "notes": "",
                }
            )
        return {
            "schema_version": review.SCHEMA_VERSION,
            "study_id": self.public["study_id"],
            "preparation_id": self.public["preparation_id"],
            "listener_id": "test-listener",
            "trials": trials,
        }

    def score(
        self, response: dict[str, object], drift_scorer: bool = False
    ) -> dict[str, object]:
        response_path = self.root / "response.json"
        response_path.write_text(json.dumps(response), encoding="utf-8")
        args = argparse.Namespace(
            package=str(self.package),
            key=str(self.key_path),
            contract=str(self.contract_path),
            protocol=str(self.protocol),
            expected_scorer_sha256=self.scorer_digest,
            expected_protocol_sha256=self.protocol_digest,
            response=str(response_path),
        )
        output = io.StringIO()
        original_verify = review.verify_package
        scorer_bytes = self.scorer_copy.read_bytes()

        def verify_and_drift(*verify_args: object) -> object:
            result = original_verify(*verify_args)
            self.scorer_copy.write_bytes(scorer_bytes + b"\n")
            return result

        try:
            with contextlib.ExitStack() as stack:
                stack.enter_context(contextlib.redirect_stdout(output))
                if drift_scorer:
                    stack.enter_context(mock.patch.object(review, "__file__", str(self.scorer_copy)))
                    stack.enter_context(
                        mock.patch.object(review, "verify_package", side_effect=verify_and_drift)
                    )
                review.score(args)
        finally:
            self.scorer_copy.write_bytes(scorer_bytes)
        return json.loads(output.getvalue())


class ListeningReviewTest(unittest.TestCase):
    def setUp(self) -> None:
        self.prepared = PreparedReview()
        self.addCleanup(self.prepared.close)

    def test_prepare_and_score_preserve_blinding_invariants(self) -> None:
        prepared = self.prepared
        manifest = prepared.key["package_manifest"]
        self.assertEqual(len(manifest["files"]), review.EXPECTED_PACKAGE_FILES)
        self.assertEqual(
            len(list((prepared.package / "audio").glob("*.wav"))),
            review.EXPECTED_AUDIO_FILES,
        )
        self.assertNotIn("control", (prepared.package / "trials.json").read_text())

        source_previews = json.loads(prepared.report.read_text())["donor_previews"]
        source_by_coordinate = {
            (item["lag_windows"], item["target_source"], item["target_slot"]): {
                entry["control"]: Path(entry["path"]) for entry in item["files"]
            }
            for item in source_previews
        }
        public_by_id = {item["trial_id"]: item for item in prepared.public["trials"]}
        keyed_cells: dict[tuple[int, int], list[dict[str, object]]] = {}
        for trial in prepared.key["trials"]:
            provenance = trial["provenance"]
            keyed_cells.setdefault(
                (provenance["lag_windows"], provenance["source"]), []
            ).append(trial)
            controls = source_by_coordinate[
                (provenance["lag_windows"], provenance["source"], provenance["target_slot"])
            ]
            public_trial = public_by_id[trial["trial_id"]]
            pairs = [
                (controls["original"], prepared.package / public_trial["reference"]["path"]),
                (controls[trial["control"]], prepared.package / trial["candidate"]["path"]),
            ]
            for source, anonymous in pairs:
                self.assertEqual(decoded_wav(source), decoded_wav(anonymous))
                self.assertNotEqual(
                    review.sha256_bytes(source.read_bytes()),
                    review.sha256_bytes(anonymous.read_bytes()),
                )

        for (lag, source), trials in keyed_cells.items():
            ordered = sorted(trials, key=lambda trial: trial["provenance"]["target_slot"])
            self.assertEqual(
                [trial["control"] for trial in ordered],
                review.assignment_order(prepared.secret, f"lag-{lag:02}-source-{source:02}"),
            )

        band_owners: dict[str, str] = {}
        for trial in prepared.public["trials"]:
            candidate = prepared.package / trial["candidate"]["path"]
            with wave.open(str(candidate), "rb") as reader:
                digests = review.pcm_band_sha256s(
                    reader.getparams(), reader.readframes(reader.getnframes())
                )
            for digest in digests:
                self.assertNotIn(digest, band_owners)
                band_owners[digest] = trial["trial_id"]

        result = prepared.score(prepared.response())
        self.assertTrue(result["calibrated"])
        self.assertEqual(result["decision"], "accept")
        self.assertEqual(
            result["accepted_controls"], ["donor_high", "donor_high_mid_high"]
        )

    def test_threshold_boundaries(self) -> None:
        identity_boundary = review.summarize_control(
            [
                (lag, source, rating)
                for (lag, source), rating in zip(
                    (
                        (lag, source)
                        for lag in review.EXPECTED_LAGS
                        for source in review.EXPECTED_SOURCES
                    ),
                    [2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4],
                )
            ]
        )
        self.assertTrue(review.identity_calibrates(identity_boundary))
        below_count = dict(identity_boundary, plausible_count=9)
        below_median = dict(identity_boundary, median=3.5)
        self.assertFalse(review.identity_calibrates(below_count))
        self.assertFalse(review.identity_calibrates(below_median))

        values = [
            (lag, source, 2 if (lag, source) in {(1, 0), (2, 1)} else 3)
            for lag in review.EXPECTED_LAGS
            for source in review.EXPECTED_SOURCES
        ]
        boundary = review.summarize_control(values)
        self.assertTrue(review.donor_passes(boundary))
        self.assertFalse(review.donor_passes(dict(boundary, plausible_count=9)))
        self.assertFalse(review.donor_passes(dict(boundary, conflicting_count=1)))
        self.assertFalse(
            review.donor_passes(
                dict(boundary, plausible_by_source={"0": 2, "1": 4, "2": 4})
            )
        )
        self.assertFalse(
            review.donor_passes(
                dict(boundary, plausible_by_lag={"1": 1, "2": 3, "4": 3, "8": 3})
            )
        )

    def test_authenticated_boundaries_reject_tampering(self) -> None:
        prepared = self.prepared

        def verify() -> None:
            source_identity = review.verify_source_identity(
                argparse.Namespace(
                    protocol=str(prepared.protocol),
                    expected_scorer_sha256=prepared.scorer_digest,
                    expected_protocol_sha256=prepared.protocol_digest,
                )
            )
            review.verify_package(
                prepared.package,
                prepared.key_path,
                prepared.contract_path,
                source_identity,
            )

        mutations = [
            (prepared.package / "audio" / "trial-01-candidate.wav", lambda data: data + b"x"),
            (prepared.package / "completed", lambda _data: b"sha256:" + b"0" * 64 + b"\n"),
            (prepared.key_path, lambda data: data + b" "),
            (prepared.key_directory / "completed", lambda _data: b"sha256:" + b"0" * 64 + b"\n"),
            (
                prepared.key_directory / "listening-review-contract.generated.json",
                lambda data: data + b" ",
            ),
            (prepared.protocol, lambda data: data + b"changed\n"),
        ]
        for path, mutate in mutations:
            with self.subTest(path=path.name):
                original = path.read_bytes()
                path.write_bytes(mutate(original))
                try:
                    with self.assertRaises(review.ReviewError):
                        verify()
                finally:
                    path.write_bytes(original)

        private_failed = prepared.key_directory / "failed"
        private_failed.write_text("failed\n", encoding="utf-8")
        try:
            with self.assertRaises(review.ReviewError):
                verify()
        finally:
            private_failed.unlink()

        contract = json.loads(prepared.contract_path.read_text())
        contract["preparation_id"] = "sha256:" + "0" * 64
        original_contract = prepared.contract_path.read_bytes()
        prepared.contract_path.write_text(json.dumps(contract), encoding="utf-8")
        try:
            with self.assertRaises(review.ReviewError):
                verify()
        finally:
            prepared.contract_path.write_bytes(original_contract)

        response = prepared.response()
        response["preparation_id"] = "sha256:" + "0" * 64
        with self.assertRaises(review.ReviewError):
            prepared.score(response)
        malformed = prepared.response()
        malformed["trials"][0]["rating"] = True
        with self.assertRaises(review.ReviewError):
            prepared.score(malformed)
        incomplete = prepared.response()
        incomplete["trials"].pop()
        with self.assertRaises(review.ReviewError):
            prepared.score(incomplete)
        duplicate = prepared.response()
        duplicate["trials"][-1] = dict(duplicate["trials"][0])
        with self.assertRaises(review.ReviewError):
            prepared.score(duplicate)
        unknown = prepared.response()
        unknown["unexpected"] = None
        with self.assertRaises(review.ReviewError):
            prepared.score(unknown)
        with self.assertRaisesRegex(review.ReviewError, "changed during the operation"):
            prepared.score(prepared.response(), drift_scorer=True)

    def test_prepare_rejects_cross_trial_correlations(self) -> None:
        with self.assertRaisesRegex(review.ReviewError, "decoded PCM repeats"):
            PreparedReview(duplicate_cross_trial_pcm=True)
        with self.assertRaisesRegex(review.ReviewError, "target excerpts overlap"):
            PreparedReview(overlapping_targets=True)
        with self.assertRaisesRegex(review.ReviewError, "Haar band repeats"):
            PreparedReview(shared_candidate_band=True)
        with self.assertRaisesRegex(review.ReviewError, "changed during the operation"):
            PreparedReview(drift_scorer_during_prepare=True)
        with self.assertRaisesRegex(review.ReviewError, "staged package file changed"):
            PreparedReview(replace_staged_file_during_prepare=True)

    def test_launcher_retry_and_lock_do_not_mutate_artifacts(self) -> None:
        launcher = MODULE_PATH.with_name("listening-review.command")
        with tempfile.TemporaryDirectory(prefix="helena-listening-launcher-test-") as root:
            root_path = Path(root)
            run_root = root_path / "runs"
            participant_root = root_path / "participant"
            run_root.mkdir()
            participant_root.mkdir()
            package = participant_root / (
                "synth12-haar-detail-donor-lag-band-sweep-listening-review-v1"
            )
            key = run_root / (
                "synth12-haar-detail-donor-lag-band-sweep-listening-review-key-v1"
            )
            package.mkdir()
            key.mkdir()
            (package / "completed").write_text("existing\n", encoding="utf-8")
            (key / "completed").write_text("existing\n", encoding="utf-8")
            environment = dict(os.environ)
            environment.update(
                HELENA_RUN_ROOT=str(run_root),
                HELENA_PARTICIPANT_ROOT=str(participant_root),
            )

            retry = subprocess.run(
                ["/bin/zsh", str(launcher), "prepare"],
                check=False,
                capture_output=True,
                env=environment,
                text=True,
            )
            self.assertEqual(retry.returncode, 2)
            self.assertFalse((package / "failed").exists())
            self.assertFalse((key / "failed").exists())
            self.assertEqual((package / "completed").read_text(), "existing\n")
            self.assertEqual((key / "completed").read_text(), "existing\n")

        with tempfile.TemporaryDirectory(prefix="helena-listening-lock-test-") as root:
            root_path = Path(root)
            run_root = root_path / "runs"
            participant_root = root_path / "participant"
            run_root.mkdir()
            participant_root.mkdir()
            lock = run_root / ".synth12-haar-detail-donor-listening-prepare.lock"
            lock.mkdir()
            environment = dict(os.environ)
            environment.update(
                HELENA_RUN_ROOT=str(run_root),
                HELENA_PARTICIPANT_ROOT=str(participant_root),
            )

            concurrent = subprocess.run(
                ["/bin/zsh", str(launcher), "prepare"],
                check=False,
                capture_output=True,
                env=environment,
                text=True,
            )
            self.assertEqual(concurrent.returncode, 2)
            self.assertTrue(lock.is_dir())
            self.assertFalse(any(participant_root.iterdir()))


if __name__ == "__main__":
    unittest.main()
