#!/usr/bin/env python3
"""Invariant tests for bounded cap-64 spectral diagnostics."""

from __future__ import annotations

import importlib.util
import math
import unittest
from pathlib import Path

import numpy as np

MODULE_PATH = Path(__file__).with_name("waveform_spectral.py")
SPEC = importlib.util.spec_from_file_location("cap64_waveform_spectral", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class WaveformSpectralTests(unittest.TestCase):
    @staticmethod
    def sine(frequency_hz: float) -> np.ndarray:
        time = np.arange(MODULE.SUFFIX_FRAMES, dtype=np.float64) / MODULE.SAMPLE_RATE
        return np.sin(2.0 * math.pi * frequency_hz * time)

    @staticmethod
    def stereo(left: np.ndarray, right: np.ndarray | None = None) -> np.ndarray:
        return np.column_stack((left, left if right is None else right))

    @staticmethod
    def spectra_from_bins(bins: np.ndarray) -> object:
        values = np.zeros(
            (MODULE.CHANNELS, MODULE.STFT_FRAMES, MODULE.FREQUENCY_BINS),
            dtype=np.complex128,
        )
        for frame, frequency_bin in enumerate(bins):
            values[:, frame, frequency_bin] = 1.0
        return MODULE.StftSpectra(
            values=values,
            frequencies_hz=np.fft.rfftfreq(
                MODULE.WINDOW_FRAMES, d=1.0 / MODULE.SAMPLE_RATE
            )[1:],
            frame_is_observable=np.ones(
                (MODULE.CHANNELS, MODULE.STFT_FRAMES), dtype=np.bool_
            ),
        )

    def test_policy_pins_bounded_geometry_and_frequency_coverage(self) -> None:
        policy = MODULE.policy_report()
        self.assertEqual(policy["stft_frames"], 125)
        self.assertEqual(policy["positive_frequency_bins"], 512)
        self.assertFalse(policy["dc_bin_included"])
        self.assertEqual(policy["kurtosis_baseline"], "complex_bins_2_real_nyquist_3")
        self.assertEqual(policy["maximum_waveforms_per_summary"], 72)
        self.assertEqual(policy["recurrence"]["feature_dimensions"], 12)
        self.assertEqual(policy["recurrence"]["neighbors"], 3)
        self.assertEqual(policy["recurrence"]["exclusion_frames"], 4)
        self.assertEqual(
            policy["recurrence"]["scale_floor"],
            math.sqrt(np.finfo(np.float64).eps),
        )
        self.assertEqual(policy["population_descriptor"]["dimensions"], 26)
        self.assertEqual(policy["bands_hz"][0]["start"], 0.0)
        self.assertEqual(policy["bands_hz"][-1]["end"], MODULE.SAMPLE_RATE / 2)

    def test_transform_rejects_wrong_extent_and_non_finite_samples(self) -> None:
        valid = np.zeros((MODULE.SUFFIX_FRAMES, MODULE.CHANNELS))
        with self.assertRaisesRegex(ValueError, "exact stereo suffix extent"):
            MODULE.checked_stft(valid[:-1])
        non_finite = valid.copy()
        non_finite[0, 0] = math.nan
        with self.assertRaisesRegex(ValueError, "non-finite"):
            MODULE.checked_stft(non_finite)

    def test_normalized_flux_is_gain_invariant_and_detects_spectral_change(
        self,
    ) -> None:
        stationary = self.sine(440.0)
        changed = stationary.copy()
        changed[MODULE.SUFFIX_FRAMES // 2 :] = self.sine(1_760.0)[
            MODULE.SUFFIX_FRAMES // 2 :
        ]
        stationary_profile = MODULE.waveform_profile(self.stereo(stationary))
        scaled_profile = MODULE.waveform_profile(self.stereo(0.125 * stationary + 0.4))
        changed_profile = MODULE.waveform_profile(self.stereo(changed))

        np.testing.assert_allclose(
            stationary_profile.flux,
            scaled_profile.flux,
            atol=1e-12,
            rtol=1e-12,
        )
        for band in stationary_profile.kurtosis_by_band:
            np.testing.assert_allclose(
                stationary_profile.kurtosis_by_band[band],
                scaled_profile.kurtosis_by_band[band],
                atol=1e-10,
                rtol=1e-10,
            )
        np.testing.assert_allclose(
            stationary_profile.coherence,
            scaled_profile.coherence,
            atol=1e-12,
            rtol=1e-12,
        )
        self.assertEqual(stationary_profile.recurrence, scaled_profile.recurrence)
        np.testing.assert_allclose(
            stationary_profile.population_descriptor,
            scaled_profile.population_descriptor,
            atol=1e-12,
            rtol=1e-12,
        )
        self.assertTrue(all(0.0 <= value <= 1.0 for value in changed_profile.flux))
        self.assertGreater(max(changed_profile.flux), max(stationary_profile.flux))

    def test_silence_has_only_explicit_undefined_spectral_denominators(self) -> None:
        profile = MODULE.waveform_profile(
            np.zeros((MODULE.SUFFIX_FRAMES, MODULE.CHANNELS))
        )
        self.assertEqual(profile.flux, ())
        self.assertEqual(
            profile.flux_undefined_transitions,
            MODULE.CHANNELS * (MODULE.STFT_FRAMES - 1),
        )
        self.assertEqual(profile.coherence, ())
        self.assertEqual(profile.coherence_power_undefined_bins, MODULE.FREQUENCY_BINS)
        self.assertIsNone(profile.phase_concentration)
        self.assertTrue(all(not values for values in profile.kurtosis_by_band.values()))
        self.assertEqual(profile.recurrence.observable_frames, 0)
        self.assertEqual(profile.recurrence.undefined_frames, MODULE.STFT_FRAMES)
        self.assertIsNone(profile.recurrence.determinism)
        self.assertIsNone(profile.population_descriptor)

        report = MODULE.summarize_waveforms([profile], 1)
        self.assertIsNone(report["spectral_flux"]["normalized_half_wave"])
        self.assertIsNone(
            report["stereo"]["interchannel_phase"][
                "pooled_coherence_and_power_weighted_unit_vector"
            ]
        )
        self.assertEqual(report["recurrence"]["undefined_waveforms"], 1)
        self.assertIsNone(report["recurrence"]["determinism"])

    def test_recurrence_separates_periodic_texture_from_random_frame_order(
        self,
    ) -> None:
        pattern = np.array([10, 60, 120, 200, 300, 400, 480, 250])
        repeated_bins = np.resize(pattern, MODULE.STFT_FRAMES)
        rng = np.random.default_rng(12_013)
        random_bins = rng.choice(
            np.arange(5, 500), size=MODULE.STFT_FRAMES, replace=False
        )

        repeated = MODULE.recurrence_profile(self.spectra_from_bins(repeated_bins))
        random = MODULE.recurrence_profile(self.spectra_from_bins(random_bins))

        self.assertEqual(repeated.determinism, 1.0)
        self.assertEqual(repeated.dominant_lag_frames, len(pattern))
        self.assertGreater(repeated.maximum_diagonal_frames, 100)
        self.assertLess(random.determinism, 0.2)
        self.assertLess(random.maximum_diagonal_frames, 5)

    def test_recurrence_is_undefined_without_an_active_feature_dimension(self) -> None:
        constant_bins = np.full(MODULE.STFT_FRAMES, 10)

        recurrence = MODULE.recurrence_profile(self.spectra_from_bins(constant_bins))

        self.assertEqual(recurrence.observable_frames, MODULE.STFT_FRAMES)
        self.assertEqual(recurrence.active_feature_dimensions, 0)
        self.assertEqual(recurrence.mutual_neighbor_pairs, 0)
        self.assertIsNone(recurrence.determinism)
        self.assertIsNone(recurrence.dominant_lag_frames)

    def test_population_descriptor_requires_sixteen_observable_frames(self) -> None:
        spectra = self.spectra_from_bins(np.full(MODULE.STFT_FRAMES, 10))
        observable = np.zeros((MODULE.CHANNELS, MODULE.STFT_FRAMES), dtype=np.bool_)
        observable[:, : MODULE.RECURRENCE_MINIMUM_FRAMES - 1] = True
        insufficient = spectra._replace(frame_is_observable=observable.copy())
        observable[:, MODULE.RECURRENCE_MINIMUM_FRAMES - 1] = True
        sufficient = spectra._replace(frame_is_observable=observable.copy())

        self.assertIsNone(MODULE.population_descriptor(insufficient))
        self.assertEqual(
            len(MODULE.population_descriptor(sufficient)),
            MODULE.POPULATION_DESCRIPTOR_DIMENSIONS,
        )

    def test_impulse_has_a_larger_positive_kurtosis_tail_than_noise(self) -> None:
        rng = np.random.default_rng(12_012)
        noise = rng.standard_normal(MODULE.SUFFIX_FRAMES)
        impulse = np.zeros(MODULE.SUFFIX_FRAMES)
        impulse[MODULE.SUFFIX_FRAMES // 2] = 1.0
        noise_profile = MODULE.waveform_profile(self.stereo(noise))
        impulse_profile = MODULE.waveform_profile(self.stereo(impulse))

        noise_values = [
            value
            for values in noise_profile.kurtosis_by_band.values()
            for value in values
        ]
        impulse_values = [
            value
            for values in impulse_profile.kurtosis_by_band.values()
            for value in values
        ]
        self.assertTrue(noise_values)
        self.assertTrue(impulse_values)
        self.assertGreater(np.percentile(impulse_values, 95), 5.0)
        self.assertGreater(
            np.percentile(impulse_values, 95), np.percentile(noise_values, 95)
        )

    def test_nyquist_kurtosis_uses_the_real_gaussian_baseline(self) -> None:
        frames = 120
        values = np.zeros(
            (MODULE.CHANNELS, frames, MODULE.FREQUENCY_BINS),
            dtype=np.complex128,
        )
        values[:, :40, -1] = math.sqrt(3.0)
        spectra = MODULE.StftSpectra(
            values=values,
            frequencies_hz=np.fft.rfftfreq(
                MODULE.WINDOW_FRAMES, d=1.0 / MODULE.SAMPLE_RATE
            )[1:],
            frame_is_observable=np.ones((MODULE.CHANNELS, frames), dtype=np.bool_),
        )

        by_band, undefined = MODULE.spectral_kurtosis(spectra)

        np.testing.assert_allclose(by_band["high"], (0.0, 0.0), atol=1e-15)
        self.assertEqual(
            undefined["high"],
            MODULE.CHANNELS
            * (np.count_nonzero(MODULE.band_mask(spectra.frequencies_hz, 3)) - 1),
        )

    def test_stereo_phase_separates_copy_and_polarity_inversion(self) -> None:
        signal = self.sine(440.0) + 0.5 * self.sine(2_000.0)
        copied = MODULE.summarize_waveforms(
            [MODULE.waveform_profile(self.stereo(signal))], 1
        )
        opposed = MODULE.summarize_waveforms(
            [MODULE.waveform_profile(self.stereo(signal, -signal))], 1
        )

        copied_stereo = copied["stereo"]
        opposed_stereo = opposed["stereo"]
        self.assertGreater(
            copied_stereo["coherence"]["magnitude_squared"]["median"], 0.99
        )
        self.assertGreater(
            opposed_stereo["coherence"]["magnitude_squared"]["median"], 0.99
        )
        copied_phase = copied_stereo["interchannel_phase"][
            "pooled_coherence_and_power_weighted_unit_vector"
        ]
        opposed_phase = opposed_stereo["interchannel_phase"][
            "pooled_coherence_and_power_weighted_unit_vector"
        ]
        self.assertAlmostEqual(copied_phase["angle_radians"], 0.0, places=6)
        self.assertAlmostEqual(abs(opposed_phase["angle_radians"]), math.pi, places=6)
        self.assertGreater(copied_phase["concentration"], 0.99)
        self.assertGreater(opposed_phase["concentration"], 0.99)

    def test_cancelled_phase_resultant_has_no_mean_direction(self) -> None:
        signal = self.sine(440.0) + 0.5 * self.sine(2_000.0)
        report = MODULE.summarize_waveforms(
            [
                MODULE.waveform_profile(self.stereo(signal)),
                MODULE.waveform_profile(self.stereo(signal, -signal)),
            ],
            2,
        )
        phase = report["stereo"]["interchannel_phase"][
            "pooled_coherence_and_power_weighted_unit_vector"
        ]
        self.assertLess(
            phase["concentration"], MODULE.PHASE_DIRECTION_MINIMUM_CONCENTRATION
        )
        self.assertIsNone(phase["angle_radians"])

    def test_independent_stereo_noise_has_low_median_coherence(self) -> None:
        rng = np.random.default_rng(4_096)
        profile = MODULE.waveform_profile(
            self.stereo(
                rng.standard_normal(MODULE.SUFFIX_FRAMES),
                rng.standard_normal(MODULE.SUFFIX_FRAMES),
            )
        )
        report = MODULE.summarize_waveforms([profile], 1)
        self.assertLess(
            report["stereo"]["coherence"]["magnitude_squared"]["median"],
            0.1,
        )
        self.assertGreater(profile.phase_low_coherence_bins, 0)

    def test_silent_channel_makes_stereo_spectrum_unobservable(self) -> None:
        profile = MODULE.waveform_profile(
            self.stereo(self.sine(440.0), np.zeros(MODULE.SUFFIX_FRAMES))
        )
        self.assertEqual(profile.coherence, ())
        self.assertEqual(profile.coherence_power_undefined_bins, MODULE.FREQUENCY_BINS)
        self.assertEqual(profile.phase_observable_bins, 0)
        self.assertIsNone(profile.phase_concentration)

    def test_summary_requires_exact_waveform_denominator_and_has_no_gate(self) -> None:
        profile = MODULE.waveform_profile(self.stereo(self.sine(440.0)))
        with self.assertRaisesRegex(ValueError, "waveform denominator mismatch"):
            MODULE.summarize_waveforms([profile], 2)
        malformed_recurrence = profile.recurrence._replace(
            mutual_neighbor_pairs=0,
            determinism=0.5,
        )
        with self.assertRaisesRegex(
            ValueError, "undefined recurrence profile carries measurements"
        ):
            MODULE.summarize_waveforms(
                [profile._replace(recurrence=malformed_recurrence)], 1
            )
        for observable, undefined in ((-1, MODULE.STFT_FRAMES + 1), (126, -1)):
            with self.subTest(observable=observable, undefined=undefined):
                malformed_recurrence = profile.recurrence._replace(
                    observable_frames=observable,
                    undefined_frames=undefined,
                )
                with self.assertRaisesRegex(
                    ValueError, "recurrence profile violates its bounded geometry"
                ):
                    MODULE.summarize_waveforms(
                        [profile._replace(recurrence=malformed_recurrence)], 1
                    )
        report = MODULE.summarize_waveforms([profile], 1)
        self.assertNotIn("passes", report)
        self.assertNotIn("recommendation", report)


if __name__ == "__main__":
    unittest.main()
