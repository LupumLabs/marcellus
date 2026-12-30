#!/usr/bin/env python3
"""Invariant tests for blind, report-only clip triage."""

from __future__ import annotations

import importlib.util
import json
import math
import tempfile
import unittest
import wave
from pathlib import Path

import numpy as np

MODULE_PATH = Path(__file__).with_name("clip_triage.py")
SPEC = importlib.util.spec_from_file_location("cap64_clip_triage", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


def fake_metrics(**changes):
    value = {
        "centered_rms": 0.2,
        "spectral_flatness": 0.01,
        "zero_crossing_rate": 0.05,
        "maximum_absolute_autocorrelation_lag_32_2048": 0.5,
        "median_spectral_flux": 0.25,
        "median_stereo_spectral_coherence": 0.05,
        "recurrence": {
            "determinism": 0.05,
            "maximum_diagonal_frames": 2,
        },
    }
    value.update(changes)
    return value


def paired(**changes):
    values = {
        "level_ratio": 1.0,
        "centered_correlation": 0.0,
        "scale_adjusted_residual_ratio": 1.0,
        "fitted_reference_gain": 0.0,
        "normalized_error": 1.0,
        "spectral_shape_cosine": 0.2,
        "spectral_shape_l1_distance": 1.0,
    }
    values.update(changes)
    return MODULE.PairedMetrics(**values)


class ClassificationTests(unittest.TestCase):
    def test_obvious_failure_precedence_is_closed(self) -> None:
        reference = fake_metrics()
        silent = MODULE.classify(
            fake_metrics(centered_rms=0.0, spectral_flatness=None),
            reference,
            paired(
                level_ratio=0.0,
                centered_correlation=None,
                scale_adjusted_residual_ratio=None,
            ),
        )
        self.assertEqual(silent["primary"], "silent_or_constant")

        collapsed = MODULE.classify(
            fake_metrics(),
            reference,
            paired(level_ratio=MODULE.RELATIVE_LEVEL_COLLAPSE_MAXIMUM),
        )
        self.assertEqual(collapsed["primary"], "relative_level_collapse")

        copied = MODULE.classify(
            fake_metrics(),
            reference,
            paired(
                centered_correlation=MODULE.COPY_CORRELATION_MINIMUM,
                scale_adjusted_residual_ratio=MODULE.COPY_RESIDUAL_MAXIMUM,
            ),
        )
        self.assertEqual(copied["primary"], "copy_like")
        self.assertFalse(copied["attention_candidate"])

        noise = MODULE.classify(
            fake_metrics(
                spectral_flatness=0.5,
                zero_crossing_rate=0.2,
                maximum_absolute_autocorrelation_lag_32_2048=0.2,
                median_stereo_spectral_coherence=0.01,
            ),
            reference,
            paired(),
        )
        self.assertEqual(noise["primary"], "noise_like_mismatch")
        self.assertFalse(noise["attention_candidate"])

    def test_structured_and_uncertain_mismatches_stay_in_attention_queue(self) -> None:
        reference = fake_metrics()
        structured = MODULE.classify(
            fake_metrics(
                median_spectral_flux=0.1,
                median_stereo_spectral_coherence=0.8,
                recurrence={"determinism": 0.5, "maximum_diagonal_frames": 8},
            ),
            reference,
            paired(spectral_shape_cosine=0.9),
        )
        self.assertEqual(structured["primary"], "structured_mismatch")
        self.assertTrue(structured["flags"]["novelty_candidate"])
        self.assertTrue(structured["attention_candidate"])
        self.assertGreaterEqual(
            len(structured["structure_indicators"]),
            MODULE.MINIMUM_STRUCTURE_INDICATORS,
        )

        uncertain = MODULE.classify(fake_metrics(), reference, paired())
        self.assertEqual(uncertain["primary"], "uncertain_mismatch")
        self.assertFalse(uncertain["flags"]["novelty_candidate"])
        self.assertTrue(uncertain["attention_candidate"])

    def test_policy_has_no_quality_or_promotion_authority(self) -> None:
        policy = MODULE.policy_report()
        encoded = json.dumps(policy, sort_keys=True)
        self.assertEqual(policy["authority"], "report_only_human_review_required")
        self.assertNotIn('"passes"', encoded)
        self.assertNotIn('"promote"', encoded)
        self.assertNotIn('"quality_score"', encoded)

    def test_non_finite_report_fails_with_a_bounded_diagnostic(self) -> None:
        with self.assertRaisesRegex(MODULE.TriageError, "non-serializable metric"):
            MODULE.report_json({"metric": math.nan}, False)


class SignalTests(unittest.TestCase):
    @staticmethod
    def tone(frequency: float) -> np.ndarray:
        frames = MODULE.SPECTRAL.SUFFIX_FRAMES
        time = np.arange(frames, dtype=np.float64) / MODULE.BASE.SAMPLE_RATE
        left = 0.25 * np.sin(2.0 * math.pi * frequency * time)
        right = 0.20 * np.sin(2.0 * math.pi * frequency * time + 0.3)
        return np.column_stack((left, right))

    def classify_signal(self, candidate: np.ndarray, reference: np.ndarray):
        return MODULE.classify(
            MODULE.waveform_metrics(candidate),
            MODULE.waveform_metrics(reference),
            MODULE.paired_metrics(candidate, reference),
        )

    def test_synthetic_copy_collapse_noise_and_structured_novelty(self) -> None:
        reference = self.tone(440.0)
        copied = self.classify_signal(reference.copy(), reference)
        self.assertEqual(copied["primary"], "copy_like")

        collapsed = self.classify_signal(0.1 * reference, reference)
        self.assertEqual(collapsed["primary"], "relative_level_collapse")

        rng = np.random.default_rng(7)
        noise = self.classify_signal(rng.normal(0.0, 0.2, reference.shape), reference)
        self.assertEqual(noise["primary"], "noise_like_mismatch")

        novel_signal = self.tone(733.0)
        novel_metrics = MODULE.waveform_metrics(novel_signal)
        novel = MODULE.classify(
            novel_metrics,
            MODULE.waveform_metrics(reference),
            MODULE.paired_metrics(novel_signal, reference),
        )
        self.assertEqual(novel["primary"], "structured_mismatch")
        self.assertTrue(novel["attention_candidate"])
        structure = novel_metrics["spectral_frame_structure"]["channels"][0]
        self.assertEqual(
            set(structure["median"]),
            {
                "low_power_fraction",
                "low_mid_power_fraction",
                "high_mid_power_fraction",
                "high_power_fraction",
                "normalized_spectral_centroid",
                "spectral_flatness",
            },
        )
        self.assertEqual(
            set(novel_metrics["spectral_kurtosis_excess_by_band"]),
            {"low", "low_mid", "high_mid", "high"},
        )

    def test_paired_metrics_are_scale_explicit(self) -> None:
        reference = self.tone(440.0)
        metrics = MODULE.paired_metrics(0.5 * reference, reference)
        self.assertAlmostEqual(metrics.level_ratio, 0.5, places=12)
        self.assertAlmostEqual(metrics.centered_correlation, 1.0, places=12)
        self.assertAlmostEqual(metrics.fitted_reference_gain, 0.5, places=12)
        self.assertAlmostEqual(metrics.scale_adjusted_residual_ratio, 0.0, places=12)


class PackageTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.package = self.root / "package"
        (self.package / "audio").mkdir(parents=True)
        self.study_id = "sha256:" + "1" * 64
        self.preparation_id = "sha256:" + "2" * 64
        self.contract = self.root / "contract.json"
        self.contract.write_text(
            json.dumps(
                {
                    "schema_version": 1,
                    "study_id": self.study_id,
                    "preparation_id": self.preparation_id,
                }
            )
        )
        (self.package / "completed").write_text(self.preparation_id + "\n")
        self.candidate = self.package / "audio" / "candidate-01.wav"
        self.reference = self.package / "audio" / "reference-aaaaaaaaaaaaaaaa.wav"
        self.candidate.write_bytes(b"candidate")
        self.reference.write_bytes(b"reference")
        self.write_study()

    def tearDown(self) -> None:
        self.temporary.cleanup()

    def write_study(self, **trial_changes) -> None:
        trial = {
            "trial_id": "quality-01",
            "candidate": "audio/candidate-01.wav",
            "reference": "audio/reference-aaaaaaaaaaaaaaaa.wav",
            "suffix_start_seconds": 0.0,
        }
        trial.update(trial_changes)
        (self.package / "study.json").write_text(
            json.dumps(
                {
                    "schema_version": 1,
                    "study_id": self.study_id,
                    "preparation_id": self.preparation_id,
                    "phase": "quality",
                    "quality_trials": [trial],
                }
            )
        )

    def test_study_accepts_only_complete_canonical_public_coverage(self) -> None:
        study, _, _ = MODULE.checked_study(self.package, self.contract)
        self.assertEqual(len(study.trials), 1)
        self.assertEqual(study.trials[0].candidate.as_posix(), "audio/candidate-01.wav")

        extra = self.package / "audio" / "undeclared.wav"
        extra.write_bytes(b"extra")
        with self.assertRaisesRegex(MODULE.TriageError, "coverage differs"):
            MODULE.checked_study(self.package, self.contract)

    def test_study_rejects_path_escape_and_identity_drift(self) -> None:
        self.write_study(candidate="../candidate-01.wav")
        with self.assertRaisesRegex(MODULE.TriageError, "direct WAV child"):
            MODULE.checked_study(self.package, self.contract)

        self.write_study()
        (self.package / "completed").write_text("sha256:" + "3" * 64)
        with self.assertRaisesRegex(MODULE.TriageError, "differs from preparation"):
            MODULE.checked_study(self.package, self.contract)

    def test_wav_reader_requires_bounded_stereo_pcm(self) -> None:
        samples = np.zeros(
            (MODULE.SPECTRAL.SUFFIX_FRAMES, MODULE.BASE.CHANNELS), dtype="<i2"
        )
        with wave.open(str(self.candidate), "wb") as sink:
            sink.setnchannels(MODULE.BASE.CHANNELS)
            sink.setsampwidth(2)
            sink.setframerate(MODULE.BASE.SAMPLE_RATE)
            sink.writeframes(samples.tobytes())
        decoded, digest = MODULE.checked_wav(
            self.package, MODULE.PurePosixPath("audio/candidate-01.wav")
        )
        self.assertEqual(decoded.shape, samples.shape)
        self.assertRegex(digest, r"^sha256:[0-9a-f]{64}$")

        self.candidate.write_bytes(b"not a wave")
        with self.assertRaisesRegex(MODULE.TriageError, "valid WAV"):
            MODULE.checked_wav(
                self.package, MODULE.PurePosixPath("audio/candidate-01.wav")
            )

    def test_bounded_reader_rejects_links(self) -> None:
        linked = self.root / "linked.json"
        linked.symlink_to(self.contract)
        with self.assertRaisesRegex(MODULE.TriageError, "readable regular file"):
            MODULE.bounded_json(linked, "linked input")


class OutlierTests(unittest.TestCase):
    def test_scores_are_local_to_anonymous_reference_groups(self) -> None:
        rows = []
        for index, value in enumerate((0.0, 0.0, 1.0), start=1):
            rows.append(
                {
                    "trial_id": f"quality-{index:02}",
                    "reference_sha256": "sha256:reference",
                    "candidate_metrics": {
                        "population_descriptor": (float(value),) * 26
                    },
                }
            )
        scores = MODULE.outlier_scores(rows)
        self.assertEqual(scores["quality-01"], 0.0)
        self.assertEqual(scores["quality-02"], 0.0)
        self.assertGreater(scores["quality-03"], 0.0)

        rows[0]["candidate_metrics"]["population_descriptor"] = None
        self.assertTrue(
            all(value is None for value in MODULE.outlier_scores(rows).values())
        )


if __name__ == "__main__":
    unittest.main()
