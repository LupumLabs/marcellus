#!/usr/bin/env python3
"""Invariant tests for the report-only cap-64 temporal profile."""

from __future__ import annotations

import importlib.util
import math
import unittest
from pathlib import Path
from unittest import mock

import numpy as np

MODULE_PATH = Path(__file__).with_name("temporal_profile.py")
SPEC = importlib.util.spec_from_file_location("cap64_temporal_profile", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class TemporalProfileTests(unittest.TestCase):
    @staticmethod
    def tiled_token(token: np.ndarray) -> np.ndarray:
        return np.tile(token, MODULE.BASE.TARGET_TOKENS)

    def test_normalized_first_difference_is_scale_and_offset_invariant(self) -> None:
        phase = np.linspace(
            0.0, 8.0 * math.pi, MODULE.BASE.TOKEN_FRAMES, endpoint=False
        )
        waveform = self.tiled_token(np.sin(phase))
        baseline, baseline_degenerate = MODULE.token_profiles(waveform)
        transformed, transformed_degenerate = MODULE.token_profiles(
            0.25 * waveform + 0.4
        )

        self.assertEqual(baseline_degenerate, 0)
        self.assertEqual(transformed_degenerate, 0)
        self.assertAlmostEqual(
            baseline[0]["normalized_first_difference_rms"],
            transformed[0]["normalized_first_difference_rms"],
            places=12,
        )
        self.assertAlmostEqual(transformed[0]["absolute_dc_offset"], 0.4, places=12)

    def test_profile_separates_frozen_slow_and_rough_tokens(self) -> None:
        frozen = np.full(
            MODULE.BASE.TARGET_TOKENS * MODULE.BASE.TOKEN_FRAMES,
            0.25,
        )
        profiles, degenerate = MODULE.token_profiles(frozen)
        self.assertEqual(degenerate, MODULE.BASE.TARGET_TOKENS)
        self.assertEqual(profiles[0]["normalized_first_difference_rms"], 0.0)
        self.assertEqual(profiles[0]["absolute_dc_offset"], 0.25)

        phase = np.linspace(
            0.0, 2.0 * math.pi, MODULE.BASE.TOKEN_FRAMES, endpoint=False
        )
        slow, _ = MODULE.token_profiles(self.tiled_token(np.sin(phase)))
        rough, _ = MODULE.token_profiles(
            self.tiled_token(
                np.where(np.arange(MODULE.BASE.TOKEN_FRAMES) % 2, 1.0, -1.0)
            )
        )
        self.assertLess(
            slow[0]["normalized_first_difference_rms"],
            rough[0]["normalized_first_difference_rms"],
        )

    def test_profile_reports_pcm_endpoints_without_treating_them_as_quality(
        self,
    ) -> None:
        token = np.zeros(MODULE.BASE.TOKEN_FRAMES)
        token[::2] = MODULE.PCM_CLIP_MAGNITUDE
        token[1::2] = -1.0
        profiles, degenerate = MODULE.token_profiles(self.tiled_token(token))

        self.assertEqual(degenerate, 0)
        self.assertEqual(profiles[0]["pcm_endpoint_sample_fraction"], 1.0)
        self.assertEqual(profiles[0]["peak_absolute_amplitude"], 1.0)

        interior = np.full(MODULE.BASE.TOKEN_FRAMES, -MODULE.PCM_CLIP_MAGNITUDE)
        interior[::2] = 0.0
        profiles, _ = MODULE.token_profiles(self.tiled_token(interior))
        self.assertEqual(profiles[0]["pcm_endpoint_sample_fraction"], 0.0)

    def test_rejects_wrong_extent_and_non_finite_samples(self) -> None:
        expected = MODULE.BASE.TARGET_TOKENS * MODULE.BASE.TOKEN_FRAMES
        with self.assertRaisesRegex(ValueError, "wrong suffix extent"):
            MODULE.token_profiles(np.zeros(expected - 1))
        non_finite = np.zeros(expected)
        non_finite[0] = math.nan
        with self.assertRaisesRegex(ValueError, "non-finite"):
            MODULE.token_profiles(non_finite)

    def test_suffix_paths_are_absolute_and_reads_keep_exact_tail(self) -> None:
        item = {"path": "relative.wav", "sha256": "digest"}
        with self.assertRaisesRegex(ValueError, "path must be absolute"):
            MODULE.checked_suffix(item, Path("/previews"), "identity")

        frames = MODULE.BASE.EXCERPT_FRAMES
        waveform = np.arange(frames * MODULE.BASE.CHANNELS, dtype=np.float64).reshape(
            frames, MODULE.BASE.CHANNELS
        )
        item["path"] = "/previews/identity.wav"
        with mock.patch.object(MODULE.BASE, "checked_wav", return_value=waveform):
            suffix = MODULE.checked_suffix(item, Path("/previews"), "identity")
        expected_frames = MODULE.BASE.TARGET_TOKENS * MODULE.BASE.TOKEN_FRAMES
        np.testing.assert_array_equal(suffix, waveform[-expected_frames:])

    def test_summary_requires_the_exact_token_denominator(self) -> None:
        profiles = [
            {
                "normalized_first_difference_rms": 0.5,
                "absolute_dc_offset": 0.0,
                "peak_absolute_amplitude": 0.25,
                "pcm_endpoint_sample_fraction": 0.0,
            }
        ]
        with self.assertRaisesRegex(ValueError, "denominator mismatch"):
            MODULE.summarize_profiles(profiles, 0, 2)

    def test_paired_ratio_summary_is_report_only_and_denominator_bound(self) -> None:
        comparison = MODULE.summarize_paired_ratios([0.5, 1.0, 2.0], 1, 4)
        self.assertEqual(
            comparison["normalized_first_difference_rms_ratio_to_identity"]["median"],
            1.0,
        )
        self.assertEqual(comparison["ratio_unsafe_identity_token_channels"], 1)
        self.assertNotIn("passes", comparison)

        with self.assertRaisesRegex(ValueError, "pair denominator mismatch"):
            MODULE.summarize_paired_ratios([1.0], 0, 2)
        with self.assertRaisesRegex(ValueError, "never ratio-safe"):
            MODULE.summarize_paired_ratios([], 2, 2)

    def test_stereo_profile_separates_duplicate_opposed_and_silent_channels(
        self,
    ) -> None:
        frames = MODULE.BASE.TARGET_TOKENS * MODULE.BASE.TOKEN_FRAMES
        phase = np.linspace(0.0, 8.0 * math.pi, frames, endpoint=False)
        signal = np.sin(phase)

        duplicate = MODULE.stereo_profile(np.column_stack((signal, signal)))
        self.assertTrue(duplicate["channels_are_exact_duplicates"])
        self.assertAlmostEqual(duplicate["centered_channel_correlation"], 1.0)
        self.assertEqual(duplicate["centered_side_energy_fraction"], 0.0)

        opposed = MODULE.stereo_profile(np.column_stack((signal, -signal)))
        self.assertFalse(opposed["channels_are_exact_duplicates"])
        self.assertAlmostEqual(opposed["centered_channel_correlation"], -1.0)
        self.assertAlmostEqual(opposed["centered_side_energy_fraction"], 1.0)

        silent = MODULE.stereo_profile(np.zeros((frames, MODULE.BASE.CHANNELS)))
        self.assertIsNone(silent["centered_channel_correlation"])
        self.assertIsNone(silent["centered_side_energy_fraction"])

    def test_seed_profile_exposes_exact_collapse_and_silent_denominators(
        self,
    ) -> None:
        frames = MODULE.BASE.TARGET_TOKENS * MODULE.BASE.TOKEN_FRAMES
        phase = np.linspace(0.0, 8.0 * math.pi, frames, endpoint=False)
        waveform = np.column_stack((np.sin(phase), np.cos(phase)))
        collapsed = MODULE.seed_pair_profile(
            [waveform.copy() for _ in MODULE.BASE.EXPECTED_SEEDS]
        )
        pairs = len(MODULE.BASE.EXPECTED_SEEDS) * (
            len(MODULE.BASE.EXPECTED_SEEDS) - 1
        ) // 2
        summary = MODULE.summarize_seed_pairs([collapsed], pairs)
        self.assertEqual(summary["exact_duplicate_seed_pairs"], pairs)
        self.assertEqual(summary["rms_scale_unsafe_seed_pairs"], 0)
        self.assertEqual(
            summary["centered_rms_distance_relative_to_member_rms"]["maximum"],
            0.0,
        )
        self.assertNotIn("passes", summary)

        silence = np.zeros_like(waveform)
        silent = MODULE.seed_pair_profile(
            [silence.copy() for _ in MODULE.BASE.EXPECTED_SEEDS]
        )
        summary = MODULE.summarize_seed_pairs([silent], pairs)
        self.assertEqual(summary["rms_scale_unsafe_seed_pairs"], pairs)
        self.assertIsNone(summary["centered_rms_distance_relative_to_member_rms"])

    def test_collapse_summaries_require_exact_denominators(self) -> None:
        with self.assertRaisesRegex(ValueError, "waveform denominator mismatch"):
            MODULE.summarize_stereo_profiles([], 1)
        with self.assertRaisesRegex(ValueError, "pair denominator mismatch"):
            MODULE.summarize_seed_pairs([], 1)

    def test_collapse_profiles_reject_incomplete_shapes_and_non_finite_values(
        self,
    ) -> None:
        frames = MODULE.BASE.TARGET_TOKENS * MODULE.BASE.TOKEN_FRAMES
        valid = np.zeros((frames, MODULE.BASE.CHANNELS))
        with self.assertRaisesRegex(ValueError, "exact stereo suffix extent"):
            MODULE.stereo_profile(valid[:, :1])
        non_finite = valid.copy()
        non_finite[0, 0] = math.nan
        with self.assertRaisesRegex(ValueError, "non-finite"):
            MODULE.stereo_profile(non_finite)
        with self.assertRaisesRegex(ValueError, "every declared seed"):
            MODULE.seed_pair_profile(
                [valid.copy() for _ in MODULE.BASE.EXPECTED_SEEDS[:-1]]
            )
        with self.assertRaisesRegex(ValueError, "wrong suffix extent"):
            MODULE.seed_pair_profile(
                [valid[:-1].copy() for _ in MODULE.BASE.EXPECTED_SEEDS]
            )
        with self.assertRaisesRegex(ValueError, "non-finite"):
            MODULE.seed_pair_profile(
                [non_finite.copy() for _ in MODULE.BASE.EXPECTED_SEEDS]
            )

    def test_population_wires_every_authenticated_suffix_to_spectral_profile(
        self,
    ) -> None:
        frames = MODULE.BASE.TARGET_TOKENS * MODULE.BASE.TOKEN_FRAMES
        phase = np.linspace(0.0, 16.0 * math.pi, frames, endpoint=False)
        waveform = np.column_stack((np.sin(phase), np.cos(phase)))
        controls = {
            "four-channel-identity",
            *{
                f"teacher-forced-seed-{seed}" for seed in MODULE.BASE.EXPECTED_SEEDS
            },
            *{f"prior-seed-{seed}" for seed in MODULE.BASE.EXPECTED_SEEDS},
        }
        files = {
            control: {"path": f"/{control}.wav", "sha256": f"digest-{control}"}
            for control in controls
        }
        sentinel = mock.Mock(
            population_descriptor=(0.0,) * MODULE.POPULATION.DESCRIPTOR_DIMENSIONS
        )
        with (
            mock.patch.object(
                MODULE.BASE,
                "authenticated_preview_files",
                return_value=iter([files] * MODULE.BASE.EXPECTED_EXCERPTS),
            ),
            mock.patch.object(MODULE.BASE, "checked_wav", return_value=waveform),
            mock.patch.object(
                MODULE.SPECTRAL, "waveform_profile", return_value=sentinel
            ) as profile,
            mock.patch.object(
                MODULE.SPECTRAL,
                "summarize_waveforms",
                side_effect=lambda profiles, expected: {
                    "profiles": len(profiles),
                    "expected": expected,
                },
            ),
            mock.patch.object(
                MODULE.SPECTRAL, "policy_report", return_value={"fixed": True}
            ),
            mock.patch.object(
                MODULE.POPULATION,
                "policy_report",
                return_value={"clip_level": True},
            ),
            mock.patch.object(
                MODULE.POPULATION,
                "energy_distance",
                side_effect=lambda reference, expected_reference, candidate, expected_candidate: {
                    "reference": len(reference),
                    "expected_reference": expected_reference,
                    "candidate": len(candidate),
                    "expected_candidate": expected_candidate,
                },
            ) as energy_distance,
            mock.patch.object(
                MODULE.MODULATION, "waveform_profile", return_value=sentinel
            ) as modulation_profile,
            mock.patch.object(
                MODULE.MODULATION,
                "summarize_waveforms",
                side_effect=lambda profiles, expected: {
                    "profiles": len(profiles),
                    "expected": expected,
                },
            ),
            mock.patch.object(
                MODULE.MODULATION,
                "policy_report",
                return_value={"high_rate_only": True},
            ),
        ):
            report = MODULE.population_profile({}, Path("/previews"), "training")

        generated = (
            MODULE.BASE.EXPECTED_EXCERPTS * len(MODULE.BASE.EXPECTED_SEEDS)
        )
        self.assertEqual(
            profile.call_count,
            MODULE.BASE.EXPECTED_EXCERPTS + 2 * generated,
        )
        self.assertEqual(modulation_profile.call_count, profile.call_count)
        self.assertEqual(report["spectral_structure"]["policy"], {"fixed": True})
        self.assertEqual(
            report["spectral_structure"]["population_distance_policy"],
            {"clip_level": True},
        )
        self.assertEqual(
            report["spectral_structure"]["groups"]["identity"],
            {
                "profiles": MODULE.BASE.EXPECTED_EXCERPTS,
                "expected": MODULE.BASE.EXPECTED_EXCERPTS,
            },
        )
        self.assertEqual(
            report["spectral_structure"]["groups"]["true_prefix_one_step"],
            {"profiles": generated, "expected": generated},
        )
        self.assertEqual(
            report["spectral_structure"]["groups"]["autoregressive"],
            {"profiles": generated, "expected": generated},
        )
        self.assertEqual(energy_distance.call_count, 3)
        self.assertEqual(
            report["spectral_structure"]["population_distances"][
                "identity_to_true_prefix_one_step"
            ],
            {
                "reference": MODULE.BASE.EXPECTED_EXCERPTS,
                "expected_reference": MODULE.BASE.EXPECTED_EXCERPTS,
                "candidate": generated,
                "expected_candidate": generated,
            },
        )
        self.assertEqual(
            report["modulation_structure"]["policy"], {"high_rate_only": True}
        )
        self.assertEqual(
            report["modulation_structure"]["groups"]["identity"],
            {
                "profiles": MODULE.BASE.EXPECTED_EXCERPTS,
                "expected": MODULE.BASE.EXPECTED_EXCERPTS,
            },
        )
        self.assertEqual(
            report["modulation_structure"]["groups"]["autoregressive"],
            {"profiles": generated, "expected": generated},
        )

    def test_analysis_publishes_v6_without_gate_authority(self) -> None:
        provenance = {"source": "pinned"}
        with (
            mock.patch.object(
                MODULE.BASE, "report_provenance", return_value=provenance
            ),
            mock.patch.object(
                MODULE, "population_profile", side_effect=[{"training": True}, {"held": True}]
            ),
        ):
            report = MODULE.analyze({}, Path("training"), {}, Path("held-out"))

        self.assertEqual(report["schema_version"], 6)
        self.assertEqual(report["method"], "macro_prior_temporal_profile_v6")
        self.assertEqual(report["matched_provenance"], provenance)
        self.assertIn(
            "authenticate both evaluator reports externally", report["input_trust"]
        )
        self.assertIn(
            "consumed identity and sampled-output WAV digests", report["input_trust"]
        )
        self.assertNotIn("passes", report)
        self.assertNotIn("recommendation", report)


if __name__ == "__main__":
    unittest.main()
