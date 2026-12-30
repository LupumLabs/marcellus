#!/usr/bin/env python3
"""Short-horizon envelope-modulation diagnostics for cap-64 suffixes."""

from __future__ import annotations

import math
from typing import Any, NamedTuple

import numpy as np

SAMPLE_RATE = 48_000
CHANNELS = 2
SUFFIX_FRAMES = 32 * 1_024
HOP_FRAMES = 256
ENVELOPE_FRAMES = SUFFIX_FRAMES // HOP_FRAMES
ENVELOPE_SAMPLE_RATE = SAMPLE_RATE / HOP_FRAMES
SUFFIX_SECONDS = SUFFIX_FRAMES / SAMPLE_RATE
MINIMUM_OBSERVED_CYCLES = 4
MINIMUM_MODULATION_HZ = MINIMUM_OBSERVED_CYCLES / SUFFIX_SECONDS
MODULATION_NYQUIST_HZ = ENVELOPE_SAMPLE_RATE / 2
MODULATION_BIN_HZ = ENVELOPE_SAMPLE_RATE / ENVELOPE_FRAMES
MAXIMUM_MODULATION_HZ = 46.875
ANTI_ALIAS_STOP_HZ = MODULATION_NYQUIST_HZ
ANALYTIC_REFLECTION_FRAMES = SUFFIX_FRAMES
FIRST_REPORTED_BIN_HZ = (
    math.ceil(MINIMUM_MODULATION_HZ / MODULATION_BIN_HZ) * MODULATION_BIN_HZ
)
LAST_REPORTED_BIN_HZ = (
    math.floor(MAXIMUM_MODULATION_HZ / MODULATION_BIN_HZ) * MODULATION_BIN_HZ
)
SILENCE_ENVELOPE_MEAN = 1e-8
STATIC_ENVELOPE_DEPTH = 1.5e-2
MINIMUM_OBSERVABLE_POWER_FRACTION = 1e-3
MINIMUM_CARRIER_HZ = 150.0
MAXIMUM_LOW_CARRIER_POWER_FRACTION = 1e-2
MAXIMUM_WAVEFORMS = 72
MODULATION_BANDS_HZ = (
    ("fast", MINIMUM_MODULATION_HZ, 12.0),
    ("rapid", 12.0, 24.0),
    ("very_rapid", 24.0, MAXIMUM_MODULATION_HZ),
)


class ModulationProfile(NamedTuple):
    depth: tuple[float, ...]
    undefined_input_channels: int
    undefined_low_carrier_channels: int
    static_envelope_channels: int
    outside_supported_band_channels: int
    observable_band_power_fraction: tuple[float, ...]
    band_power_fraction: dict[str, tuple[float, ...]]
    dominant_rate_hz: tuple[float, ...]
    dominant_rate_power_fraction: tuple[float, ...]


def quantiles(values: list[float]) -> dict[str, float]:
    array = np.asarray(values, dtype=np.float64)
    if array.ndim != 1 or array.size == 0 or not np.isfinite(array).all():
        raise ValueError("modulation summary requires finite scalar values")
    return {
        "minimum": float(np.min(array)),
        "p05": float(np.percentile(array, 5)),
        "median": float(np.median(array)),
        "p95": float(np.percentile(array, 95)),
        "maximum": float(np.max(array)),
    }


def require_bounded(values: tuple[float, ...], lower: float, upper: float) -> None:
    if any(
        type(value) is not float
        or not math.isfinite(value)
        or not lower <= value <= upper
        for value in values
    ):
        raise ValueError("modulation profile left its bounded domain")


def modulation_frequencies_hz() -> np.ndarray:
    return np.fft.rfftfreq(ENVELOPE_FRAMES, d=1.0 / ENVELOPE_SAMPLE_RATE)


def one_sided_power(spectrum: np.ndarray, transform_frames: int) -> np.ndarray:
    spectrum = np.asarray(spectrum, dtype=np.complex128)
    if type(transform_frames) is not int or transform_frames < 2:
        raise ValueError("one-sided power requires a valid transform extent")
    expected_bins = transform_frames // 2 + 1
    if spectrum.shape != (expected_bins,) or not np.isfinite(spectrum).all():
        raise ValueError("modulation spectrum has the wrong finite extent")
    power = np.square(np.abs(spectrum))
    if transform_frames % 2 == 0:
        power[1:-1] *= 2.0
    else:
        power[1:] *= 2.0
    return power


def filtered_envelope_samples(samples: np.ndarray) -> np.ndarray:
    padded = np.pad(
        samples,
        (ANALYTIC_REFLECTION_FRAMES, ANALYTIC_REFLECTION_FRAMES),
        mode="reflect",
    )
    spectrum = np.fft.fft(padded)
    analytic_multiplier = np.zeros(padded.size, dtype=np.float64)
    analytic_multiplier[0] = 1.0
    analytic_multiplier[1 : padded.size // 2] = 2.0
    analytic_multiplier[padded.size // 2] = 1.0
    analytic = np.fft.ifft(spectrum * analytic_multiplier)
    magnitude = np.abs(analytic)
    envelope_frequencies = np.fft.rfftfreq(padded.size, d=1.0 / SAMPLE_RATE)
    response = np.zeros(envelope_frequencies.size, dtype=np.float64)
    response[envelope_frequencies <= MAXIMUM_MODULATION_HZ] = 1.0
    transition = (envelope_frequencies > MAXIMUM_MODULATION_HZ) & (
        envelope_frequencies < ANTI_ALIAS_STOP_HZ
    )
    response[transition] = 0.5 * (
        1.0
        + np.cos(
            math.pi
            * (envelope_frequencies[transition] - MAXIMUM_MODULATION_HZ)
            / (ANTI_ALIAS_STOP_HZ - MAXIMUM_MODULATION_HZ)
        )
    )
    filtered = np.fft.irfft(
        np.fft.rfft(magnitude) * response,
        n=padded.size,
    )
    center = filtered[
        ANALYTIC_REFLECTION_FRAMES : ANALYTIC_REFLECTION_FRAMES + SUFFIX_FRAMES
    ]
    envelope = center[HOP_FRAMES // 2 :: HOP_FRAMES]
    if envelope.shape != (ENVELOPE_FRAMES,) or not np.isfinite(envelope).all():
        raise ValueError("modulation envelope has the wrong finite extent")
    return envelope


def downsampled_envelope(samples: np.ndarray) -> np.ndarray:
    return np.maximum(filtered_envelope_samples(samples), 0.0)


def low_carrier_power_fraction(samples: np.ndarray) -> float:
    samples = np.asarray(samples, dtype=np.float64)
    if samples.shape != (SUFFIX_FRAMES,) or not np.isfinite(samples).all():
        raise ValueError("carrier observability requires one finite suffix channel")
    centered = samples - np.mean(samples)
    spectrum = np.fft.rfft(centered * np.hanning(SUFFIX_FRAMES))
    power = one_sided_power(spectrum, SUFFIX_FRAMES)
    frequencies = np.fft.rfftfreq(SUFFIX_FRAMES, d=1.0 / SAMPLE_RATE)
    total_power = float(np.sum(power))
    low_power = float(np.sum(power[frequencies < MINIMUM_CARRIER_HZ]))
    return low_power / total_power if total_power > 0.0 else 0.0


def band_mask(frequencies_hz: np.ndarray, index: int) -> np.ndarray:
    _, start, end = MODULATION_BANDS_HZ[index]
    return (frequencies_hz >= start) & (
        frequencies_hz <= end
        if index == len(MODULATION_BANDS_HZ) - 1
        else frequencies_hz < end
    )


def policy_report() -> dict[str, Any]:
    return {
        "sample_rate": SAMPLE_RATE,
        "envelope": "reflected_analytic_magnitude_zero_phase_lowpass",
        "analytic_reflection_frames": ANALYTIC_REFLECTION_FRAMES,
        "anti_alias_filter": "zero_phase_cosine_transition",
        "anti_alias_passband_end_hz": MAXIMUM_MODULATION_HZ,
        "anti_alias_stopband_start_hz": ANTI_ALIAS_STOP_HZ,
        "envelope_sample_phase_frames": HOP_FRAMES // 2,
        "post_filter_floor": "sample_then_maximum_with_zero",
        "hop_frames": HOP_FRAMES,
        "envelope_frames": ENVELOPE_FRAMES,
        "envelope_sample_rate": ENVELOPE_SAMPLE_RATE,
        "suffix_seconds": SUFFIX_SECONDS,
        "minimum_observed_cycles": MINIMUM_OBSERVED_CYCLES,
        "minimum_modulation_hz": MINIMUM_MODULATION_HZ,
        "first_reported_bin_hz": FIRST_REPORTED_BIN_HZ,
        "last_reported_bin_hz": LAST_REPORTED_BIN_HZ,
        "maximum_modulation_hz": MAXIMUM_MODULATION_HZ,
        "modulation_nyquist_hz": MODULATION_NYQUIST_HZ,
        "modulation_spectrum_window": "symmetric_hann",
        "one_sided_power": "interior_conjugate_pairs_doubled",
        "silence_envelope_mean": SILENCE_ENVELOPE_MEAN,
        "static_envelope_depth": STATIC_ENVELOPE_DEPTH,
        "minimum_observable_power_fraction": MINIMUM_OBSERVABLE_POWER_FRACTION,
        "dominant_rate_eligibility": "global_non_dc_peak_inside_supported_band",
        "minimum_carrier_hz": MINIMUM_CARRIER_HZ,
        "maximum_low_carrier_power_fraction": (MAXIMUM_LOW_CARRIER_POWER_FRACTION),
        "carrier_observability_window": "symmetric_hann",
        "maximum_waveforms_per_summary": MAXIMUM_WAVEFORMS,
        "bands_hz": [
            {"name": name, "start": start, "end": end}
            for name, start, end in MODULATION_BANDS_HZ
        ],
    }


def waveform_profile(samples: np.ndarray) -> ModulationProfile:
    samples = np.asarray(samples, dtype=np.float64)
    if samples.shape != (SUFFIX_FRAMES, CHANNELS):
        raise ValueError("modulation profile requires the exact stereo suffix extent")
    if not np.isfinite(samples).all():
        raise ValueError("modulation profile contains non-finite samples")

    centered = samples - np.mean(samples, axis=0, keepdims=True)
    frequencies = modulation_frequencies_hz()
    selected = (frequencies >= MINIMUM_MODULATION_HZ) & (
        frequencies <= MAXIMUM_MODULATION_HZ
    )
    coverage = np.zeros(frequencies.size, dtype=np.uint8)
    for index in range(len(MODULATION_BANDS_HZ)):
        coverage += band_mask(frequencies, index)
    if not np.all(coverage[selected] == 1) or np.any(coverage[~selected] != 0):
        raise ValueError("modulation bands must cover each reported bin exactly once")

    depths = []
    undefined_input = 0
    undefined_low_carrier = 0
    static_envelopes = 0
    outside_supported_band = 0
    observable_fractions = []
    band_fractions = {name: [] for name, _, _ in MODULATION_BANDS_HZ}
    dominant_rates = []
    dominant_fractions = []
    envelope_window = np.hanning(ENVELOPE_FRAMES)
    maximum_depth = math.sqrt(ENVELOPE_FRAMES - 1)
    tolerance = 64.0 * np.finfo(np.float64).eps
    for channel in range(CHANNELS):
        low_carrier_fraction = low_carrier_power_fraction(centered[:, channel])
        envelope = downsampled_envelope(centered[:, channel])
        mean = float(np.mean(envelope))
        if mean <= SILENCE_ENVELOPE_MEAN:
            undefined_input += 1
            continue
        if low_carrier_fraction > MAXIMUM_LOW_CARRIER_POWER_FRACTION:
            undefined_low_carrier += 1
            continue
        normalized = envelope / mean
        depth = float(np.std(normalized))
        if not math.isfinite(depth) or depth < 0.0 or depth > maximum_depth + tolerance:
            raise ValueError("modulation depth left its bounded domain")
        depth = min(maximum_depth, depth)
        depths.append(depth)
        if depth <= STATIC_ENVELOPE_DEPTH:
            static_envelopes += 1
            continue

        spectrum = np.fft.rfft((normalized - np.mean(normalized)) * envelope_window)
        power = one_sided_power(spectrum, ENVELOPE_FRAMES)
        total_power = float(np.sum(power[1:]))
        selected_power = float(np.sum(power[selected]))
        observable_fraction = selected_power / total_power if total_power > 0.0 else 0.0
        observable_fractions.append(observable_fraction)
        global_dominant_index = int(np.argmax(power[1:])) + 1
        if (
            observable_fraction < MINIMUM_OBSERVABLE_POWER_FRACTION
            or not selected[global_dominant_index]
        ):
            outside_supported_band += 1
            continue
        selected_distribution = power / selected_power
        for index, (name, _, _) in enumerate(MODULATION_BANDS_HZ):
            band_fractions[name].append(
                float(np.sum(selected_distribution[band_mask(frequencies, index)]))
            )
        selected_indices = np.flatnonzero(selected)
        dominant_index = int(selected_indices[np.argmax(power[selected])])
        dominant_rates.append(float(frequencies[dominant_index]))
        dominant_fractions.append(float(power[dominant_index] / selected_power))

    return ModulationProfile(
        depth=tuple(depths),
        undefined_input_channels=undefined_input,
        undefined_low_carrier_channels=undefined_low_carrier,
        static_envelope_channels=static_envelopes,
        outside_supported_band_channels=outside_supported_band,
        observable_band_power_fraction=tuple(observable_fractions),
        band_power_fraction={
            name: tuple(values) for name, values in band_fractions.items()
        },
        dominant_rate_hz=tuple(dominant_rates),
        dominant_rate_power_fraction=tuple(dominant_fractions),
    )


def summarize_waveforms(
    profiles: list[ModulationProfile], expected_waveforms: int
) -> dict[str, Any]:
    if (
        type(expected_waveforms) is not int
        or not 1 <= expected_waveforms <= MAXIMUM_WAVEFORMS
        or len(profiles) != expected_waveforms
    ):
        raise ValueError("modulation waveform denominator mismatch")
    maximum_depth = math.sqrt(ENVELOPE_FRAMES - 1)
    band_names = {name for name, _, _ in MODULATION_BANDS_HZ}
    reported_rates = {
        float(value)
        for value in modulation_frequencies_hz()
        if MINIMUM_MODULATION_HZ <= value <= MAXIMUM_MODULATION_HZ
    }
    tolerance = 256.0 * np.finfo(np.float64).eps
    for profile in profiles:
        counts = (
            profile.undefined_input_channels,
            profile.undefined_low_carrier_channels,
            profile.static_envelope_channels,
            profile.outside_supported_band_channels,
        )
        if (
            not all(type(value) is int and 0 <= value <= CHANNELS for value in counts)
            or len(profile.depth)
            + profile.undefined_input_channels
            + profile.undefined_low_carrier_channels
            != CHANNELS
            or profile.static_envelope_channels
            + len(profile.observable_band_power_fraction)
            != len(profile.depth)
            or profile.outside_supported_band_channels + len(profile.dominant_rate_hz)
            != len(profile.observable_band_power_fraction)
            or set(profile.band_power_fraction) != band_names
            or len(profile.dominant_rate_hz)
            != len(profile.dominant_rate_power_fraction)
            or any(
                len(profile.band_power_fraction[name]) != len(profile.dominant_rate_hz)
                for name in band_names
            )
        ):
            raise ValueError("modulation profile violates its channel geometry")
        require_bounded(profile.depth, 0.0, maximum_depth)
        require_bounded(profile.observable_band_power_fraction, 0.0, 1.0)
        require_bounded(profile.dominant_rate_power_fraction, 0.0, 1.0)
        if any(
            type(value) is not float
            or not math.isfinite(value)
            or value not in reported_rates
            for value in profile.dominant_rate_hz
        ):
            raise ValueError("modulation rate left its reported frequency grid")
        for observation in range(len(profile.dominant_rate_hz)):
            fractions = [
                profile.band_power_fraction[name][observation]
                for name, _, _ in MODULATION_BANDS_HZ
            ]
            if (
                any(
                    type(value) is not float
                    or not math.isfinite(value)
                    or not 0.0 <= value <= 1.0
                    for value in fractions
                )
                or abs(sum(fractions) - 1.0) > tolerance
            ):
                raise ValueError("modulation bands do not form a unit distribution")
    expected_channels = expected_waveforms * CHANNELS
    depths = [value for profile in profiles for value in profile.depth]
    undefined_input = sum(profile.undefined_input_channels for profile in profiles)
    undefined_low_carrier = sum(
        profile.undefined_low_carrier_channels for profile in profiles
    )
    static_envelopes = sum(profile.static_envelope_channels for profile in profiles)
    outside_supported_band = sum(
        profile.outside_supported_band_channels for profile in profiles
    )
    dominant_rates = [
        value for profile in profiles for value in profile.dominant_rate_hz
    ]
    dominant_fractions = [
        value for profile in profiles for value in profile.dominant_rate_power_fraction
    ]
    observable_fractions = [
        value
        for profile in profiles
        for value in profile.observable_band_power_fraction
    ]
    if (
        len(depths) + undefined_input + undefined_low_carrier != expected_channels
        or static_envelopes + len(observable_fractions) != len(depths)
        or outside_supported_band + len(dominant_rates) != len(observable_fractions)
        or len(dominant_rates) != len(dominant_fractions)
        or any(
            len(profile.band_power_fraction[name]) != len(profile.dominant_rate_hz)
            for profile in profiles
            for name, _, _ in MODULATION_BANDS_HZ
        )
    ):
        raise ValueError("modulation channel denominator mismatch")
    by_band = {}
    for name, _, _ in MODULATION_BANDS_HZ:
        values = [
            value for profile in profiles for value in profile.band_power_fraction[name]
        ]
        by_band[name] = quantiles(values) if values else None
    return {
        "waveforms": expected_waveforms,
        "channels": expected_channels,
        "undefined_input_channels": undefined_input,
        "undefined_low_carrier_channels": undefined_low_carrier,
        "static_envelope_channels": static_envelopes,
        "outside_supported_band_channels": outside_supported_band,
        "modulation_depth": quantiles(depths) if depths else None,
        "observable_band_power_fraction": (
            quantiles(observable_fractions) if observable_fractions else None
        ),
        "reported_band_power_fraction": by_band,
        "dominant_rate_hz": quantiles(dominant_rates) if dominant_rates else None,
        "dominant_rate_power_fraction": (
            quantiles(dominant_fractions) if dominant_fractions else None
        ),
    }
