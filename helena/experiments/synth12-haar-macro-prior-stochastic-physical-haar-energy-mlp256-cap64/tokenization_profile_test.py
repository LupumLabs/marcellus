#!/usr/bin/env python3
"""Invariant tests for continuous-token reconstruction and predictability."""

from __future__ import annotations

import importlib.util
import unittest
from pathlib import Path
from unittest import mock

import numpy as np

MODULE_PATH = Path(__file__).with_name("tokenization_profile.py")
SPEC = importlib.util.spec_from_file_location("cap64_tokenization_profile", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class TokenizationProfileTests(unittest.TestCase):
    @staticmethod
    def population(seed: int, excerpts: int = 6) -> MODULE.PopulationSequences:
        rng = np.random.default_rng(seed)
        values = rng.normal(
            size=(
                excerpts,
                MODULE.BASE.CHANNELS,
                MODULE.BASE.TARGET_TOKENS,
                MODULE.BASE.TOKEN_FRAMES,
            )
        )
        sources = np.arange(excerpts, dtype=np.int64) % MODULE.BASE.EXPECTED_SOURCES
        return MODULE.PopulationSequences(
            values,
            sources,
            frozenset(f"suffix-{seed}-{index}" for index in range(excerpts)),
            frozenset(
                f"token-{seed}-{index}"
                for index in range(
                    excerpts * MODULE.BASE.CHANNELS * MODULE.BASE.TARGET_TOKENS
                )
            ),
            0,
        )

    def test_layouts_have_distinct_matched_budget_extents(self) -> None:
        population = self.population(1, excerpts=2).values
        independent = MODULE.token_matrix(
            population, MODULE.TokenLayout.INDEPENDENT_LANES
        )
        joint = MODULE.token_matrix(population, MODULE.TokenLayout.JOINT_STEREO)

        self.assertEqual(independent.shape, (128, MODULE.BASE.TOKEN_FRAMES))
        self.assertEqual(joint.shape, (64, 2 * MODULE.BASE.TOKEN_FRAMES))

        independent_codec = MODULE.fit_codec(
            population, MODULE.TokenLayout.INDEPENDENT_LANES, 8
        )
        joint_codec = MODULE.fit_codec(population, MODULE.TokenLayout.JOINT_STEREO, 8)
        self.assertEqual(independent_codec.token_dimensions, 8)
        self.assertEqual(joint_codec.token_dimensions, 16)
        self.assertNotEqual(independent_codec.layout, joint_codec.layout)

    def test_codec_round_trip_has_typed_shape_and_finite_oracle(self) -> None:
        values = self.population(2).values
        for layout in MODULE.TokenLayout:
            with self.subTest(layout=layout.value):
                codec = MODULE.fit_codec(values, layout, 8)
                coordinates = MODULE.encode(codec, values)
                reconstructed = MODULE.decode(codec, coordinates)
                self.assertEqual(reconstructed.shape, values.shape)
                self.assertTrue(np.isfinite(reconstructed).all())
                self.assertGreater(codec.explained_variance_fraction, 0.0)
                self.assertLessEqual(codec.explained_variance_fraction, 1.0)

    def test_training_basis_does_not_depend_on_held_out_values(self) -> None:
        training = self.population(3).values
        codec = MODULE.fit_codec(training, MODULE.TokenLayout.INDEPENDENT_LANES, 8)
        first = MODULE.encode(codec, self.population(4).values)
        second = MODULE.encode(codec, self.population(5).values)

        np.testing.assert_array_equal(codec.mean, codec.mean.copy())
        np.testing.assert_array_equal(codec.basis, codec.basis.copy())
        self.assertFalse(np.array_equal(first, second))

    def test_ridge_recovers_a_predictable_coordinate_transition(self) -> None:
        rng = np.random.default_rng(6)
        inputs = rng.normal(size=(256, 4))
        transform = np.array(
            [
                [0.8, 0.1, 0.0, 0.0],
                [0.0, 0.7, 0.2, 0.0],
                [0.0, 0.0, 0.6, 0.3],
                [0.1, 0.0, 0.0, 0.5],
            ]
        )
        targets = inputs @ transform
        weights, penalty = MODULE.fit_ridge(inputs, targets)

        self.assertGreater(penalty, 0.0)
        relative_error = np.linalg.norm(inputs @ weights - targets) / np.linalg.norm(
            targets
        )
        self.assertLess(relative_error, 0.01)

    def test_source_preserving_shuffle_is_total_and_deranges_each_source(self) -> None:
        sources = np.array([0, 1, 2, 0, 1, 2, 0, 1, 2])
        shuffled = MODULE.shuffled_excerpt_indices(sources)

        np.testing.assert_array_equal(sources[shuffled], sources)
        self.assertTrue(np.all(shuffled != np.arange(sources.size)))
        self.assertEqual(sorted(shuffled.tolist()), list(range(sources.size)))
        with self.assertRaisesRegex(ValueError, "two excerpts per source"):
            MODULE.shuffled_excerpt_indices(np.array([0, 1, 1]))

    def test_stereo_summary_keeps_undefined_denominators_explicit(self) -> None:
        target = np.zeros((2, 2, 3, MODULE.BASE.TOKEN_FRAMES))
        phase = np.linspace(0.0, 4.0 * np.pi, MODULE.BASE.TOKEN_FRAMES)
        target[0, 0] = phase
        target[0, 1] = -phase
        reconstructed = target.copy()
        report = MODULE.reconstruction_summary(target, reconstructed)

        correlation = report["stereo"]["centered_channel_correlation"]
        self.assertEqual(correlation["undefined_observations"], 3)
        self.assertEqual(correlation["absolute_error"]["maximum"], 0.0)
        self.assertNotIn("passes", report)

    def test_candidate_keeps_reconstruction_prediction_and_remainder_separate(
        self,
    ) -> None:
        training = self.population(7)
        held_out = self.population(8)
        report = MODULE.candidate_profile(
            training,
            held_out,
            MODULE.TokenLayout.JOINT_STEREO,
            8,
        )

        self.assertEqual(report["layout"], "joint_stereo")
        self.assertEqual(report["token_dimensions"], 16)
        self.assertEqual(report["tokens_per_stereo_interval"], 1)
        self.assertEqual(report["scalar_compression_ratio"], 128.0)
        self.assertEqual(report["training_transition_observations"], 186)
        self.assertEqual(report["held_out_transition_observations"], 186)
        self.assertIn("held_out_oracle_reconstruction", report)
        predictions = report["held_out_causal_prediction"]
        self.assertEqual(
            set(predictions),
            {
                "training_mean",
                "previous_token",
                "ridge_true_prefix",
                "ridge_source_shuffled_prefix",
            },
        )
        self.assertTrue(
            all(
                "unexplained_remainder" in prediction
                for prediction in predictions.values()
            )
        )
        self.assertNotIn("passes", report)

    def test_cross_population_pcm_reuse_fails_closed(self) -> None:
        training = self.population(9)
        held_out = self.population(10)
        MODULE.require_disjoint_population_pcm(training, held_out)
        reused = MODULE.PopulationSequences(
            held_out.values,
            held_out.source_indices,
            training.suffix_pcm_sha256,
            held_out.token_channel_pcm_sha256,
            0,
        )
        with self.assertRaisesRegex(ValueError, "reuse canonical suffix PCM"):
            MODULE.require_disjoint_population_pcm(training, reused)

    def test_zero_remainder_keeps_structure_metrics_undefined(self) -> None:
        target = np.ones(
            (
                2,
                MODULE.BASE.CHANNELS,
                MODULE.BASE.TARGET_TOKENS - 1,
                MODULE.BASE.TOKEN_FRAMES,
            )
        )
        report = MODULE.residual_summary(target, target.copy())
        sequence_channels = 2 * MODULE.BASE.CHANNELS

        self.assertEqual(
            report["spectral_undefined_sequence_channels"], sequence_channels
        )
        self.assertIsNone(report["spectral_flatness"])
        self.assertEqual(
            report["centered_scale_unsafe_sequence_channels"], sequence_channels
        )
        self.assertIsNone(report["first_difference_rms_relative_to_centered_rms"])

    def test_outer_report_is_provenance_bound_and_has_no_decision(self) -> None:
        training = self.population(11)
        held_out = self.population(12)
        with (
            mock.patch.object(
                MODULE.BASE, "report_provenance", return_value={"source": "pinned"}
            ),
            mock.patch.object(
                MODULE.DIMENSION, "authenticated_originals", return_value=[]
            ),
            mock.patch.object(
                MODULE, "load_population", side_effect=[training, held_out]
            ),
            mock.patch.object(
                MODULE, "candidate_profile", return_value={"candidate": True}
            ),
        ):
            report = MODULE.analyze({}, Path("training"), {}, Path("held-out"))

        self.assertEqual(report["matched_provenance"], {"source": "pinned"})
        self.assertEqual(len(report["candidates"]), 10)
        self.assertIn(
            "authenticate both evaluator reports externally", report["input_trust"]
        )
        self.assertNotIn("passes", report)


if __name__ == "__main__":
    unittest.main()
