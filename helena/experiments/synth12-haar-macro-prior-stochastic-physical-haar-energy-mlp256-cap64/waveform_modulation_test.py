#!/usr/bin/env python3
"""Invariant tests for short-horizon envelope modulation diagnostics."""

from __future__ import annotations

import importlib.util
import math
import unittest
from pathlib import Path

import numpy as np

MODULE_PATH = Path(__file__).with_name("waveform_modulation.py")
SPEC = importlib.util.spec_from_file_location("cap64_waveform_modulation", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class WaveformModulationTests(unittest.TestCase):
    @staticmethod
    def modulated_carrier(
        rate_hz: float, depth: float = 0.5, carrier_hz: float = 468.75
    ) -> np.ndarray:
        time = np.arange(MODULE.SUFFIX_FRAMES, dtype=np.float64) / MODULE.SAMPLE_RATE
        envelope = 0.5 * (1.0 + depth * np.sin(2.0 * math.pi * rate_hz * time))
        carrier = np.sin(2.0 * math.pi * carrier_hz * time)
        signal = envelope * carrier
        return np.column_stack((signal, signal))

    def test_policy_excludes_rates_without_four_observed_cycles(self) -> None:
        policy = MODULE.policy_report()
        self.assertEqual(policy["envelope_frames"], 128)
        self.assertEqual(policy["envelope_sample_rate"], 187.5)
        self.assertEqual(policy["anti_alias_filter"], "zero_phase_cosine_transition")
        self.assertEqual(policy["anti_alias_passband_end_hz"], 46.875)
        self.assertEqual(policy["anti_alias_stopband_start_hz"], 93.75)
        self.assertEqual(policy["envelope_sample_phase_frames"], 128)
        self.assertEqual(policy["post_filter_floor"], "sample_then_maximum_with_zero")
        self.assertEqual(
            policy["minimum_observable_power_fraction"],
            MODULE.MINIMUM_OBSERVABLE_POWER_FRACTION,
        )
        self.assertEqual(policy["static_envelope_depth"], MODULE.STATIC_ENVELOPE_DEPTH)
        self.assertEqual(policy["minimum_observed_cycles"], 4)
        self.assertAlmostEqual(policy["first_reported_bin_hz"], 5.859375)
        self.assertAlmostEqual(policy["last_reported_bin_hz"], 46.875)
        self.assertAlmostEqual(policy["maximum_modulation_hz"], 46.875)
        self.assertEqual(policy["modulation_nyquist_hz"], 93.75)
        self.assertEqual(policy["silence_envelope_mean"], MODULE.SILENCE_ENVELOPE_MEAN)
        self.assertEqual(
            policy["envelope"], "reflected_analytic_magnitude_zero_phase_lowpass"
        )
        self.assertEqual(
            policy["dominant_rate_eligibility"],
            "global_non_dc_peak_inside_supported_band",
        )
        self.assertEqual(policy["minimum_carrier_hz"], 150.0)
        self.assertEqual(policy["maximum_low_carrier_power_fraction"], 1e-2)
        self.assertEqual(policy["carrier_observability_window"], "symmetric_hann")
        self.assertEqual(policy["modulation_spectrum_window"], "symmetric_hann")
        self.assertEqual(policy["one_sided_power"], "interior_conjugate_pairs_doubled")

    def test_one_sided_power_weights_mixed_interior_and_nyquist_bins(self) -> None:
        spectrum = np.zeros(MODULE.ENVELOPE_FRAMES // 2 + 1, dtype=np.complex128)
        spectrum[8] = 1.0
        spectrum[-1] = math.sqrt(1.5)
        power = MODULE.one_sided_power(spectrum, MODULE.ENVELOPE_FRAMES)
        distribution = power / np.sum(power)
        self.assertAlmostEqual(distribution[8], 4.0 / 7.0)
        self.assertAlmostEqual(distribution[-1], 3.0 / 7.0)
        self.assertEqual(int(np.argmax(power)), 8)

    def test_profile_rejects_wrong_extent_and_non_finite_input(self) -> None:
        valid = np.zeros((MODULE.SUFFIX_FRAMES, MODULE.CHANNELS))
        with self.assertRaisesRegex(ValueError, "exact stereo suffix extent"):
            MODULE.waveform_profile(valid[:-1])
        invalid = valid.copy()
        invalid[0, 0] = math.inf
        with self.assertRaisesRegex(ValueError, "non-finite"):
            MODULE.waveform_profile(invalid)
        with self.assertRaisesRegex(ValueError, "wrong finite extent"):
            MODULE.one_sided_power(
                np.zeros(3, dtype=np.complex128), MODULE.ENVELOPE_FRAMES
            )

    def test_hann_dc_contributes_to_low_carrier_eligibility(self) -> None:
        time = np.arange(MODULE.SUFFIX_FRAMES, dtype=np.float64) / MODULE.SAMPLE_RATE
        edge = np.zeros(MODULE.SUFFIX_FRAMES, dtype=np.float64)
        edge[: MODULE.SUFFIX_FRAMES // 8] = 1.0
        edge -= np.mean(edge)
        signal = np.sin(2.0 * math.pi * 1_000.0 * time) + edge
        fraction = MODULE.low_carrier_power_fraction(signal)
        self.assertGreater(fraction, MODULE.MAXIMUM_LOW_CARRIER_POWER_FRACTION)
        profile = MODULE.waveform_profile(np.column_stack((signal, signal)))
        self.assertEqual(profile.undefined_low_carrier_channels, MODULE.CHANNELS)

    def test_transient_envelope_applies_published_zero_floor(self) -> None:
        time = np.arange(MODULE.SUFFIX_FRAMES, dtype=np.float64) / MODULE.SAMPLE_RATE
        signal = np.zeros(MODULE.SUFFIX_FRAMES, dtype=np.float64)
        start = MODULE.SUFFIX_FRAMES // 2
        signal[start : start + 256] = np.sin(
            2.0 * math.pi * 5_000.0 * time[start : start + 256]
        )
        filtered = MODULE.filtered_envelope_samples(signal)
        envelope = MODULE.downsampled_envelope(signal)
        self.assertEqual(envelope.shape, (MODULE.ENVELOPE_FRAMES,))
        self.assertTrue(np.isfinite(envelope).all())
        self.assertLess(float(np.min(filtered)), 0.0)
        self.assertEqual(float(np.min(envelope)), 0.0)
        self.assertGreater(float(np.max(envelope)), 0.0)

    def test_rapid_amplitude_modulation_is_localized(self) -> None:
        rate = 9.0 * MODULE.MODULATION_BIN_HZ
        profile = MODULE.waveform_profile(self.modulated_carrier(rate))
        self.assertEqual(profile.undefined_input_channels, 0)
        self.assertEqual(profile.static_envelope_channels, 0)
        self.assertEqual(profile.outside_supported_band_channels, 0)
        np.testing.assert_allclose(profile.dominant_rate_hz, (rate, rate))
        self.assertTrue(
            all(value > 0.6 for value in profile.dominant_rate_power_fraction)
        )
        self.assertTrue(
            all(value > 0.8 for value in profile.band_power_fraction["rapid"])
        )

    def test_former_estimator_null_remains_observable(self) -> None:
        former_null = MODULE.waveform_profile(self.modulated_carrier(46.875))
        self.assertEqual(former_null.static_envelope_channels, 0)
        np.testing.assert_allclose(former_null.dominant_rate_hz, (46.875, 46.875))

    def test_phase_varied_stationary_carriers_are_static_or_undefined(self) -> None:
        time = np.arange(MODULE.SUFFIX_FRAMES, dtype=np.float64) / MODULE.SAMPLE_RATE
        for frequency in (151.0, 154.0, 180.0, 440.0):
            for phase in (0.0, math.pi / 4, math.pi / 2, 3 * math.pi / 4):
                with self.subTest(frequency=frequency, phase=phase):
                    carrier = np.sin(2.0 * math.pi * frequency * time + phase)
                    profile = MODULE.waveform_profile(
                        np.column_stack((carrier, carrier))
                    )
                    self.assertEqual(
                        profile.static_envelope_channels
                        + profile.undefined_low_carrier_channels,
                        MODULE.CHANNELS,
                    )
                    self.assertEqual(profile.outside_supported_band_channels, 0)
                    self.assertEqual(profile.dominant_rate_hz, ())

    def test_low_carrier_input_is_explicitly_undefined(self) -> None:
        time = np.arange(MODULE.SUFFIX_FRAMES, dtype=np.float64) / MODULE.SAMPLE_RATE
        for frequency in (50.0, 75.0, 80.0, 90.0, 100.0, 110.0, 120.0, 150.0):
            for phase in (0.0, math.pi / 4, math.pi / 2, 3 * math.pi / 4):
                with self.subTest(frequency=frequency, phase=phase):
                    carrier = np.sin(2.0 * math.pi * frequency * time + phase)
                    profile = MODULE.waveform_profile(
                        np.column_stack((carrier, carrier))
                    )
                    self.assertEqual(
                        profile.undefined_low_carrier_channels, MODULE.CHANNELS
                    )
                    self.assertEqual(profile.depth, ())
        report = MODULE.summarize_waveforms([profile], 1)
        self.assertEqual(report["undefined_low_carrier_channels"], MODULE.CHANNELS)

    def test_modulation_above_supported_band_is_not_aliased_into_report(self) -> None:
        for rate in (48.33984375, 50.0, 87.890625, 99.609375, 150.0):
            with self.subTest(rate=rate):
                profile = MODULE.waveform_profile(self.modulated_carrier(rate))
                self.assertEqual(
                    profile.outside_supported_band_channels
                    + profile.static_envelope_channels,
                    MODULE.CHANNELS,
                )
                self.assertEqual(profile.dominant_rate_hz, ())

    def test_modulation_above_predecimation_nyquist_cannot_fold_into_report(
        self,
    ) -> None:
        profile = MODULE.waveform_profile(
            self.modulated_carrier(705.0, depth=0.95, carrier_hz=5_000.0)
        )
        self.assertEqual(profile.dominant_rate_hz, ())
        self.assertEqual(
            profile.static_envelope_channels + profile.outside_supported_band_channels,
            MODULE.CHANNELS,
        )

    def test_profile_is_gain_and_offset_invariant_while_observable(self) -> None:
        waveform = self.modulated_carrier(24.0)
        original = MODULE.waveform_profile(waveform)
        transformed = MODULE.waveform_profile(0.125 * waveform + 0.4)
        self.assertEqual(original.undefined_input_channels, 0)
        np.testing.assert_allclose(original.depth, transformed.depth, atol=1e-12)
        np.testing.assert_allclose(
            original.observable_band_power_fraction,
            transformed.observable_band_power_fraction,
            atol=1e-12,
        )
        self.assertEqual(original.dominant_rate_hz, transformed.dominant_rate_hz)

    def test_gain_crossing_silence_floor_changes_channel_eligibility(self) -> None:
        waveform = self.modulated_carrier(12.0)
        observable = MODULE.waveform_profile(1e-6 * waveform)
        below_floor = MODULE.waveform_profile(1e-9 * waveform)
        self.assertEqual(observable.undefined_input_channels, 0)
        self.assertEqual(below_floor.undefined_input_channels, MODULE.CHANNELS)

    def test_below_horizon_rate_has_negligible_reported_band_power(self) -> None:
        slow = MODULE.waveform_profile(self.modulated_carrier(3.0))
        observable = MODULE.waveform_profile(
            self.modulated_carrier(9.0 * MODULE.MODULATION_BIN_HZ)
        )
        self.assertTrue(
            all(value < 2e-4 for value in slow.observable_band_power_fraction)
        )
        self.assertTrue(
            all(value > 0.99 for value in observable.observable_band_power_fraction)
        )

    def test_silence_retains_explicit_undefined_channel_denominator(self) -> None:
        profile = MODULE.waveform_profile(
            np.zeros((MODULE.SUFFIX_FRAMES, MODULE.CHANNELS))
        )
        self.assertEqual(profile.depth, ())
        self.assertEqual(profile.undefined_input_channels, MODULE.CHANNELS)
        report = MODULE.summarize_waveforms([profile], 1)
        self.assertEqual(report["undefined_input_channels"], MODULE.CHANNELS)
        self.assertIsNone(report["modulation_depth"])
        self.assertIsNone(report["dominant_rate_hz"])

    def test_summary_requires_exact_waveforms_and_has_no_gate(self) -> None:
        profile = MODULE.waveform_profile(self.modulated_carrier(12.0))
        with self.assertRaisesRegex(ValueError, "waveform denominator mismatch"):
            MODULE.summarize_waveforms([profile], 2)
        malformed = profile._replace(undefined_input_channels=-1)
        with self.assertRaisesRegex(ValueError, "channel geometry"):
            MODULE.summarize_waveforms([malformed], 1)
        upper_bin = profile._replace(
            dominant_rate_hz=(MODULE.LAST_REPORTED_BIN_HZ,) * MODULE.CHANNELS
        )
        MODULE.summarize_waveforms([upper_bin], 1)
        off_grid = profile._replace(dominant_rate_hz=(6.1,) * MODULE.CHANNELS)
        with self.assertRaisesRegex(ValueError, "frequency grid"):
            MODULE.summarize_waveforms([off_grid], 1)
        above_policy = profile._replace(
            dominant_rate_hz=(MODULE.MODULATION_NYQUIST_HZ,) * MODULE.CHANNELS
        )
        with self.assertRaisesRegex(ValueError, "frequency grid"):
            MODULE.summarize_waveforms([above_policy], 1)
        report = MODULE.summarize_waveforms([profile], 1)
        self.assertNotIn("passes", report)
        self.assertNotIn("recommendation", report)


if __name__ == "__main__":
    unittest.main()
