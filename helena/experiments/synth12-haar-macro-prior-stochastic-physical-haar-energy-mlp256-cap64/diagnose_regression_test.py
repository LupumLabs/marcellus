#!/usr/bin/env python3
"""Invariant tests for the cap-64 frozen-checkpoint diagnostic."""

from __future__ import annotations

import importlib.util
import copy
import hashlib
import tempfile
import unittest
import wave
from pathlib import Path
from unittest import mock


MODULE_PATH = Path(__file__).with_name("diagnose_regression.py")
SPEC = importlib.util.spec_from_file_location("cap64_diagnose_regression", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class DiagnosticDecisionTests(unittest.TestCase):
    @staticmethod
    def population(one_step: bool, rollout: bool) -> dict:
        return {
            "true_prefix_noise_signature": {"matches": one_step},
            "autoregressive_noise_signature": {"matches": rollout},
        }

    def test_localizes_failure_before_feedback_in_both_populations(self) -> None:
        self.assertEqual(
            MODULE.diagnosis(self.population(True, True), self.population(True, True)),
            "noise_signature_precedes_autoregressive_feedback",
        )

    def test_localizes_held_out_gap(self) -> None:
        self.assertEqual(
            MODULE.diagnosis(self.population(False, False), self.population(True, True)),
            "held_out_generalization_gap",
        )

    def test_localizes_feedback_emergence(self) -> None:
        self.assertEqual(
            MODULE.diagnosis(self.population(False, True), self.population(False, True)),
            "noise_signature_emerges_under_autoregressive_feedback",
        )

    def test_noise_signature_requires_all_three_indicators(self) -> None:
        identity = {
            "spectral_flatness": {"median": 0.01},
            "zero_crossing_rate": {"median": 0.04},
            "maximum_absolute_autocorrelation_lag_32_2048": {"median": 0.5},
        }
        generated = {
            "spectral_flatness": {"median": 0.25},
            "zero_crossing_rate": {"median": 0.08},
            "maximum_absolute_autocorrelation_lag_32_2048": {"median": 0.35},
        }
        self.assertTrue(MODULE.noise_signature(generated, identity)["matches"])
        generated["zero_crossing_rate"]["median"] = 0.05
        self.assertFalse(MODULE.noise_signature(generated, identity)["matches"])


class DiagnosticAuthenticationTests(unittest.TestCase):
    @staticmethod
    def provenance_report() -> dict:
        report = {name: f"value-{name}" for name in MODULE.PROVENANCE_FIELDS}
        report["physical_energy_score"] = {
            "direct_baseline": {"weights": "sha256:" + "a" * 64}
        }
        return report

    @staticmethod
    def population_report() -> dict:
        controls = {
            "original",
            "four-channel-identity",
            "macro-context",
            "direct-baseline-teacher-forced",
            "direct-baseline-autoregressive",
            *{f"teacher-forced-seed-{seed}" for seed in MODULE.EXPECTED_SEEDS},
            *{f"prior-seed-{seed}" for seed in MODULE.EXPECTED_SEEDS},
        }
        return {
            "evaluation_population": "training",
            "excerpts": MODULE.EXPECTED_EXCERPTS,
            "target_tokens": MODULE.TARGET_TOKENS,
            "sample_seeds": MODULE.EXPECTED_SEEDS,
            "synthesis_path": "stochastic_physical_haar",
            "physical_energy_score": {"qualification_eligible": False},
            "previews": [
                {
                    "index": index,
                    "source_index": index % MODULE.EXPECTED_SOURCES,
                    "block_index": index // MODULE.EXPECTED_SOURCES,
                    "files": [
                        {
                            "control": control,
                            "path": f"{index}-{control}.wav",
                            "sha256": "sha256:" + "a" * 64,
                        }
                        for control in controls
                    ]
                }
                for index in range(MODULE.EXPECTED_EXCERPTS)
            ],
        }

    def test_rejects_checkpoint_baseline_and_split_mismatches(self) -> None:
        training = self.provenance_report()
        training_provenance = MODULE.report_provenance(training)
        mutations = {
            "checkpoint": ("checkpoint_weights", "sha256:" + "b" * 64),
            "frame split": ("frame_split", {"fingerprint": "sha256:" + "c" * 64}),
        }
        for label, (field, value) in mutations.items():
            with self.subTest(label=label):
                held_out = copy.deepcopy(training)
                held_out[field] = value
                with self.assertRaisesRegex(ValueError, field.replace("_", " ").split()[0]):
                    MODULE.require_same_provenance(
                        training_provenance, MODULE.report_provenance(held_out)
                    )

        held_out = copy.deepcopy(training)
        held_out["physical_energy_score"]["direct_baseline"]["weights"] = "sha256:" + "d" * 64
        with self.assertRaisesRegex(ValueError, "direct_baseline"):
            MODULE.require_same_provenance(
                training_provenance, MODULE.report_provenance(held_out)
            )

    def test_rejects_preview_digest_mismatch(self) -> None:
        with tempfile.TemporaryDirectory(prefix="helena-cap64-diagnostic-") as temporary:
            root = Path(temporary)
            path = root / "preview.wav"
            with wave.open(str(path), "wb") as output:
                output.setparams((MODULE.CHANNELS, 2, MODULE.SAMPLE_RATE, 0, "NONE", "not compressed"))
                output.writeframes(bytes(MODULE.EXCERPT_FRAMES * MODULE.CHANNELS * 2))
            digest = f"sha256:{hashlib.sha256(path.read_bytes()).hexdigest()}"
            self.assertEqual(
                MODULE.checked_wav(path, root, digest).shape,
                (MODULE.EXCERPT_FRAMES, MODULE.CHANNELS),
            )
            with self.assertRaisesRegex(ValueError, "digest mismatch"):
                MODULE.checked_wav(path, root, "sha256:" + "0" * 64)

    def test_one_step_analysis_does_not_read_rollout_previews(self) -> None:
        report = self.population_report()
        metrics = {
            "rms": 0.1,
            "zero_crossing_rate": 0.1,
            "spectral_flatness": 0.1,
            "spectral_entropy": 0.1,
            "maximum_absolute_autocorrelation_lag_32_2048": 0.1,
        }

        with mock.patch.object(MODULE, "wav_metrics", return_value=metrics) as wav_metrics:
            result = MODULE.analyze_population(
                report,
                Path("unused"),
                "training",
                include_autoregressive=False,
            )

        self.assertNotIn("autoregressive", result["groups"])
        self.assertNotIn("autoregressive_noise_signature", result)
        self.assertFalse(
            any("prior-seed" in str(call.args[0]) for call in wav_metrics.call_args_list)
        )

    def test_rejects_duplicate_preview_controls(self) -> None:
        report = self.population_report()
        report["previews"][0]["files"].append(
            copy.deepcopy(report["previews"][0]["files"][0])
        )

        with self.assertRaisesRegex(ValueError, "preview control set mismatch"):
            list(MODULE.authenticated_preview_files(report, "training"))

    def test_rejects_duplicate_or_malformed_preview_cells(self) -> None:
        report = self.population_report()
        report["previews"][1].update(
            {
                "index": report["previews"][0]["index"],
                "source_index": report["previews"][0]["source_index"],
                "block_index": report["previews"][0]["block_index"],
            }
        )
        with self.assertRaisesRegex(ValueError, "preview cell grid mismatch"):
            list(MODULE.authenticated_preview_files(report, "training"))

        report = self.population_report()
        report["previews"][0]["source_index"] = False
        with self.assertRaisesRegex(ValueError, "cell identity is malformed"):
            list(MODULE.authenticated_preview_files(report, "training"))


if __name__ == "__main__":
    unittest.main()
