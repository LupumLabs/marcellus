#!/usr/bin/env python3
"""Bounded spectral-structure diagnostics for fixed cap-64 suffixes."""

from __future__ import annotations

import math
from typing import Any, NamedTuple

import numpy as np

SAMPLE_RATE = 48_000
CHANNELS = 2
SUFFIX_FRAMES = 32 * 1_024
WINDOW_FRAMES = 1_024
HOP_FRAMES = 256
STFT_FRAMES = 1 + (SUFFIX_FRAMES - WINDOW_FRAMES) // HOP_FRAMES
FREQUENCY_BINS = WINDOW_FRAMES // 2
SILENCE_RMS = 1e-8
RELATIVE_POWER_FLOOR = 1e-12
MINIMUM_KURTOSIS_FRAMES = 16
PHASE_MINIMUM_COHERENCE = 0.5
MAXIMUM_WAVEFORMS = 72
RECURRENCE_MINIMUM_FRAMES = 16
RECURRENCE_NEIGHBORS = 3
RECURRENCE_EXCLUSION_FRAMES = WINDOW_FRAMES // HOP_FRAMES
RECURRENCE_MINIMUM_DIAGONAL_FRAMES = 2
RECURRENCE_SCALE_FLOOR = math.sqrt(np.finfo(np.float64).eps)
PHASE_DIRECTION_MINIMUM_CONCENTRATION = (
    64.0 * np.finfo(np.float64).eps * FREQUENCY_BINS * MAXIMUM_WAVEFORMS
)
BANDS_HZ = (
    ("low", 0.0, 1_000.0),
    ("low_mid", 1_000.0, 4_000.0),
    ("high_mid", 4_000.0, 12_000.0),
    ("high", 12_000.0, SAMPLE_RATE / 2),
)

RECURRENCE_FEATURES_PER_CHANNEL = len(BANDS_HZ) + 2
RECURRENCE_FEATURE_DIMENSIONS = CHANNELS * RECURRENCE_FEATURES_PER_CHANNEL
POPULATION_DESCRIPTOR_DIMENSIONS = 2 * RECURRENCE_FEATURE_DIMENSIONS + CHANNELS


class StftSpectra(NamedTuple):
    values: np.ndarray
    frequencies_hz: np.ndarray
    frame_is_observable: np.ndarray


class RecurrenceProfile(NamedTuple):
    observable_frames: int
    undefined_frames: int
    active_feature_dimensions: int
    mutual_neighbor_pairs: int
    determinism: float | None
    maximum_diagonal_frames: int | None
    dominant_lag_frames: int | None
    dominant_lag_pair_fraction: float | None


class RecurrenceFeatures(NamedTuple):
    values: np.ndarray
    frame_indices: np.ndarray
    active_dimensions: int


class BoundedFrameFeatures(NamedTuple):
    values: np.ndarray
    frame_indices: np.ndarray


class SpectralWaveformProfile(NamedTuple):
    flux: tuple[float, ...]
    flux_undefined_transitions: int
    kurtosis_by_band: dict[str, tuple[float, ...]]
    kurtosis_undefined_by_band: dict[str, int]
    coherence: tuple[float, ...]
    coherence_power_undefined_bins: int
    phase_observable_bins: int
    phase_low_coherence_bins: int
    phase_weight: float
    phase_vector_real: float
    phase_vector_imag: float
    phase_concentration: float | None
    recurrence: RecurrenceProfile
    population_descriptor: tuple[float, ...] | None


def quantiles(values: list[float]) -> dict[str, float]:
    array = np.asarray(values, dtype=np.float64)
    if array.ndim != 1 or array.size == 0 or not np.isfinite(array).all():
        raise ValueError("spectral summary requires finite scalar values")
    return {
        "minimum": float(np.min(array)),
        "p05": float(np.percentile(array, 5)),
        "median": float(np.median(array)),
        "p95": float(np.percentile(array, 95)),
        "maximum": float(np.max(array)),
    }


def policy_report() -> dict[str, Any]:
    return {
        "sample_rate": SAMPLE_RATE,
        "window": "symmetric_hann",
        "window_frames": WINDOW_FRAMES,
        "hop_frames": HOP_FRAMES,
        "stft_frames": STFT_FRAMES,
        "positive_frequency_bins": FREQUENCY_BINS,
        "dc_bin_included": False,
        "relative_power_floor": RELATIVE_POWER_FLOOR,
        "minimum_kurtosis_frames": MINIMUM_KURTOSIS_FRAMES,
        "kurtosis_baseline": "complex_bins_2_real_nyquist_3",
        "phase_minimum_coherence": PHASE_MINIMUM_COHERENCE,
        "phase_direction_minimum_concentration": (
            PHASE_DIRECTION_MINIMUM_CONCENTRATION
        ),
        "maximum_waveforms_per_summary": MAXIMUM_WAVEFORMS,
        "recurrence": {
            "features_per_channel": [
                *(f"{name}_power_fraction" for name, _, _ in BANDS_HZ),
                "normalized_spectral_centroid",
                "spectral_flatness",
            ],
            "feature_dimensions": RECURRENCE_FEATURE_DIMENSIONS,
            "standardization": "per_waveform_median_centered_rms",
            "scale_floor": RECURRENCE_SCALE_FLOOR,
            "minimum_frames": RECURRENCE_MINIMUM_FRAMES,
            "neighbors": RECURRENCE_NEIGHBORS,
            "mutual_neighbors": True,
            "exclusion_frames": RECURRENCE_EXCLUSION_FRAMES,
            "minimum_diagonal_frames": RECURRENCE_MINIMUM_DIAGONAL_FRAMES,
        },
        "population_descriptor": {
            "frame_feature_median_dimensions": RECURRENCE_FEATURE_DIMENSIONS,
            "frame_feature_iqr_dimensions": RECURRENCE_FEATURE_DIMENSIONS,
            "channel_observable_fraction_dimensions": CHANNELS,
            "dimensions": POPULATION_DESCRIPTOR_DIMENSIONS,
            "minimum_observable_frames": RECURRENCE_MINIMUM_FRAMES,
        },
        "bands_hz": [
            {"name": name, "start": start, "end": end} for name, start, end in BANDS_HZ
        ],
    }


def band_mask(frequencies_hz: np.ndarray, index: int) -> np.ndarray:
    _, start, end = BANDS_HZ[index]
    return (frequencies_hz >= start) & (
        frequencies_hz <= end if index == len(BANDS_HZ) - 1 else frequencies_hz < end
    )


def checked_stft(samples: np.ndarray) -> StftSpectra:
    samples = np.asarray(samples, dtype=np.float64)
    if samples.shape != (SUFFIX_FRAMES, CHANNELS):
        raise ValueError("spectral profile requires the exact stereo suffix extent")
    if not np.isfinite(samples).all():
        raise ValueError("spectral profile contains non-finite samples")

    centered = samples - np.mean(samples, axis=0, keepdims=True)
    window = np.hanning(WINDOW_FRAMES)
    spectra = []
    observable = []
    for channel in range(CHANNELS):
        frames = np.lib.stride_tricks.sliding_window_view(
            centered[:, channel], WINDOW_FRAMES
        )[::HOP_FRAMES]
        if frames.shape != (STFT_FRAMES, WINDOW_FRAMES):
            raise ValueError("spectral frame plan produced the wrong extent")
        frame_rms = np.sqrt(np.mean(np.square(frames), axis=1))
        observable.append(frame_rms > SILENCE_RMS)
        spectra.append(np.fft.rfft(frames * window, axis=1)[:, 1:])

    values = np.asarray(spectra, dtype=np.complex128)
    expected_shape = (CHANNELS, STFT_FRAMES, FREQUENCY_BINS)
    if values.shape != expected_shape or not (
        np.isfinite(values.real).all() and np.isfinite(values.imag).all()
    ):
        raise ValueError("spectral transform produced invalid values")
    frequencies_hz = np.fft.rfftfreq(WINDOW_FRAMES, d=1.0 / SAMPLE_RATE)[1:]
    if frequencies_hz.shape != (FREQUENCY_BINS,):
        raise ValueError("spectral frequency grid has the wrong extent")
    frame_is_observable = np.asarray(observable, dtype=np.bool_) & (
        np.sum(np.abs(values), axis=2) > 0.0
    )
    return StftSpectra(
        values=values,
        frequencies_hz=frequencies_hz,
        frame_is_observable=frame_is_observable,
    )


def normalized_half_wave_flux(spectra: StftSpectra) -> tuple[tuple[float, ...], int]:
    magnitudes = np.abs(spectra.values)
    mass = np.sum(magnitudes, axis=2)
    distributions = np.zeros_like(magnitudes)
    np.divide(
        magnitudes,
        mass[:, :, np.newaxis],
        out=distributions,
        where=spectra.frame_is_observable[:, :, np.newaxis],
    )
    transition_is_observable = (
        spectra.frame_is_observable[:, 1:] & spectra.frame_is_observable[:, :-1]
    )
    changes = np.maximum(distributions[:, 1:] - distributions[:, :-1], 0.0)
    values = np.sum(changes, axis=2)[transition_is_observable]
    tolerance = 64.0 * np.finfo(np.float64).eps
    if (
        not np.isfinite(values).all()
        or np.any(values < 0.0)
        or np.any(values > 1.0 + tolerance)
    ):
        raise ValueError("normalized spectral flux left its unit interval")
    values = np.clip(values, 0.0, 1.0)
    undefined = int(
        transition_is_observable.size - np.count_nonzero(transition_is_observable)
    )
    return tuple(float(value) for value in values), undefined


def spectral_kurtosis(
    spectra: StftSpectra,
) -> tuple[dict[str, tuple[float, ...]], dict[str, int]]:
    if spectra.values.shape[1] < MINIMUM_KURTOSIS_FRAMES:
        raise ValueError("spectral kurtosis requires more STFT frames")
    power = np.square(np.abs(spectra.values))
    second = np.mean(power, axis=1)
    fourth = np.mean(np.square(power), axis=1)
    maximum = np.max(second, axis=1, keepdims=True)
    observable = (maximum > 0.0) & (second > maximum * RELATIVE_POWER_FLOOR)
    gaussian_baseline = np.full_like(second, 2.0)
    gaussian_baseline[:, -1] = 3.0
    values = np.zeros_like(second)
    values[observable] = (
        fourth[observable] / np.square(second[observable])
        - gaussian_baseline[observable]
    )
    if not np.isfinite(values[observable]).all():
        raise ValueError("spectral kurtosis produced non-finite values")

    by_band = {}
    undefined_by_band = {}
    coverage = np.zeros(FREQUENCY_BINS, dtype=np.uint8)
    for index, (name, _, _) in enumerate(BANDS_HZ):
        band = band_mask(spectra.frequencies_hz, index)
        coverage += band
        band_observable = observable[:, band]
        band_values = values[:, band][band_observable]
        by_band[name] = tuple(float(value) for value in band_values)
        undefined_by_band[name] = int(
            band_observable.size - np.count_nonzero(band_observable)
        )
    if not np.all(coverage == 1):
        raise ValueError("spectral bands must cover every frequency bin exactly once")
    return by_band, undefined_by_band


def stereo_coherence(
    spectra: StftSpectra,
) -> tuple[tuple[float, ...], int, int, int, float, float, float, float | None]:
    left = spectra.values[0]
    right = spectra.values[1]
    left_power = np.mean(np.square(np.abs(left)), axis=0)
    right_power = np.mean(np.square(np.abs(right)), axis=0)
    cross = np.mean(left * np.conjugate(right), axis=0)
    left_floor = float(np.max(left_power)) * RELATIVE_POWER_FLOOR
    right_floor = float(np.max(right_power)) * RELATIVE_POWER_FLOOR
    observable = (left_power > left_floor) & (right_power > right_floor)
    denominator = left_power * right_power
    coherence = np.zeros(FREQUENCY_BINS, dtype=np.float64)
    coherence[observable] = (
        np.square(np.abs(cross[observable])) / denominator[observable]
    )
    coherence[observable] = np.clip(coherence[observable], 0.0, 1.0)
    values = coherence[observable]
    if not np.isfinite(values).all():
        raise ValueError("stereo coherence produced non-finite values")

    phase_observable = observable & (coherence >= PHASE_MINIMUM_COHERENCE)
    low_coherence = int(np.count_nonzero(observable & ~phase_observable))
    phase_count = int(np.count_nonzero(phase_observable))
    weight = np.sqrt(denominator[phase_observable]) * coherence[phase_observable]
    total_weight = float(np.sum(weight))
    if phase_count == 0 or total_weight <= 0.0:
        vector_real = 0.0
        vector_imag = 0.0
        concentration = None
    else:
        phase = np.angle(cross[phase_observable])
        vector = np.sum(weight * np.exp(1j * phase))
        vector_real = float(vector.real)
        vector_imag = float(vector.imag)
        concentration = min(1.0, abs(complex(vector)) / total_weight)
    undefined = int(FREQUENCY_BINS - np.count_nonzero(observable))
    return (
        tuple(float(value) for value in values),
        undefined,
        phase_count,
        low_coherence,
        total_weight,
        vector_real,
        vector_imag,
        concentration,
    )


def bounded_frame_features(spectra: StftSpectra) -> BoundedFrameFeatures:
    power = np.square(np.abs(spectra.values))
    mass = np.sum(power, axis=2)
    normalized = np.zeros_like(power)
    np.divide(
        power,
        mass[:, :, np.newaxis],
        out=normalized,
        where=spectra.frame_is_observable[:, :, np.newaxis],
    )
    raw = np.zeros((STFT_FRAMES, RECURRENCE_FEATURE_DIMENSIONS), dtype=np.float64)
    for channel in range(CHANNELS):
        start = channel * RECURRENCE_FEATURES_PER_CHANNEL
        for index in range(len(BANDS_HZ)):
            raw[:, start + index] = np.sum(
                normalized[channel][:, band_mask(spectra.frequencies_hz, index)],
                axis=1,
            )
        raw[:, start + len(BANDS_HZ)] = np.sum(
            normalized[channel] * spectra.frequencies_hz[np.newaxis, :], axis=1
        ) / (SAMPLE_RATE / 2)
        floored = np.maximum(normalized[channel], RELATIVE_POWER_FLOOR)
        raw[:, start + len(BANDS_HZ) + 1] = (
            np.exp(np.mean(np.log(floored), axis=1)) * FREQUENCY_BINS
        )

    frame_is_observable = np.any(spectra.frame_is_observable, axis=0)
    frame_indices = np.flatnonzero(frame_is_observable)
    observed = raw[frame_is_observable]
    if observed.size == 0:
        return BoundedFrameFeatures(
            values=np.empty((0, RECURRENCE_FEATURE_DIMENSIONS), dtype=np.float64),
            frame_indices=frame_indices,
        )
    tolerance = 64.0 * np.finfo(np.float64).eps
    if (
        not np.isfinite(observed).all()
        or np.any(observed < 0.0)
        or np.any(observed > 1.0 + tolerance)
    ):
        raise ValueError("recurrence frame features left their unit interval")
    observed = np.clip(observed, 0.0, 1.0)
    return BoundedFrameFeatures(values=observed, frame_indices=frame_indices)


def recurrence_features(spectra: StftSpectra) -> RecurrenceFeatures:
    bounded = bounded_frame_features(spectra)
    if bounded.values.shape[0] == 0:
        return RecurrenceFeatures(
            values=np.empty((0, 0), dtype=np.float64),
            frame_indices=bounded.frame_indices,
            active_dimensions=0,
        )
    centered = bounded.values - np.median(bounded.values, axis=0, keepdims=True)
    scale = np.sqrt(np.mean(np.square(centered), axis=0))
    active = scale > RECURRENCE_SCALE_FLOOR
    standardized = centered[:, active] / scale[active]
    if not np.isfinite(standardized).all():
        raise ValueError("recurrence standardization produced non-finite values")
    return RecurrenceFeatures(
        values=standardized,
        frame_indices=bounded.frame_indices,
        active_dimensions=int(np.count_nonzero(active)),
    )


def population_descriptor(spectra: StftSpectra) -> tuple[float, ...] | None:
    features = bounded_frame_features(spectra)
    if features.values.shape[0] < RECURRENCE_MINIMUM_FRAMES:
        return None
    median = np.median(features.values, axis=0)
    interquartile_range = np.percentile(features.values, 75, axis=0) - np.percentile(
        features.values, 25, axis=0
    )
    observable_fraction = np.mean(spectra.frame_is_observable, axis=1)
    descriptor = np.concatenate((median, interquartile_range, observable_fraction))
    tolerance = 64.0 * np.finfo(np.float64).eps
    if (
        descriptor.shape != (POPULATION_DESCRIPTOR_DIMENSIONS,)
        or not np.isfinite(descriptor).all()
        or np.any(descriptor < 0.0)
        or np.any(descriptor > 1.0 + tolerance)
    ):
        raise ValueError("population descriptor left its bounded domain")
    return tuple(float(value) for value in np.clip(descriptor, 0.0, 1.0))


def recurrence_profile(spectra: StftSpectra) -> RecurrenceProfile:
    features = recurrence_features(spectra)
    observable_frames = int(features.frame_indices.size)
    undefined_frames = STFT_FRAMES - observable_frames
    if observable_frames < RECURRENCE_MINIMUM_FRAMES or features.active_dimensions == 0:
        return RecurrenceProfile(
            observable_frames=observable_frames,
            undefined_frames=undefined_frames,
            active_feature_dimensions=features.active_dimensions,
            mutual_neighbor_pairs=0,
            determinism=None,
            maximum_diagonal_frames=None,
            dominant_lag_frames=None,
            dominant_lag_pair_fraction=None,
        )

    differences = features.values[:, np.newaxis, :] - features.values[np.newaxis, :, :]
    distances = np.sum(np.square(differences), axis=2)
    directed = np.zeros((observable_frames, observable_frames), dtype=np.bool_)
    for row in range(observable_frames):
        candidates = [
            column
            for column in range(observable_frames)
            if abs(
                int(features.frame_indices[column]) - int(features.frame_indices[row])
            )
            >= RECURRENCE_EXCLUSION_FRAMES
        ]
        candidates.sort(
            key=lambda column: (
                float(distances[row, column]),
                abs(
                    int(features.frame_indices[column])
                    - int(features.frame_indices[row])
                ),
                int(features.frame_indices[column]),
            )
        )
        if len(candidates) < RECURRENCE_NEIGHBORS:
            raise ValueError("recurrence frame set has too few eligible neighbors")
        directed[row, candidates[:RECURRENCE_NEIGHBORS]] = True

    mutual = directed & directed.T
    full = np.zeros((STFT_FRAMES, STFT_FRAMES), dtype=np.bool_)
    full[
        features.frame_indices[:, np.newaxis],
        features.frame_indices[np.newaxis, :],
    ] = mutual
    recurrence_pairs = int(np.count_nonzero(np.triu(full, k=1)))
    if recurrence_pairs == 0:
        return RecurrenceProfile(
            observable_frames=observable_frames,
            undefined_frames=undefined_frames,
            active_feature_dimensions=features.active_dimensions,
            mutual_neighbor_pairs=0,
            determinism=None,
            maximum_diagonal_frames=None,
            dominant_lag_frames=None,
            dominant_lag_pair_fraction=None,
        )

    deterministic_pairs = 0
    maximum_diagonal = 0
    lag_counts = []
    for lag in range(RECURRENCE_EXCLUSION_FRAMES, STFT_FRAMES):
        diagonal = np.diagonal(full, offset=lag)
        lag_counts.append((lag, int(np.count_nonzero(diagonal))))
        run = 0
        for recurrent in (*diagonal, False):
            if recurrent:
                run += 1
            else:
                if run >= RECURRENCE_MINIMUM_DIAGONAL_FRAMES:
                    deterministic_pairs += run
                    maximum_diagonal = max(maximum_diagonal, run)
                run = 0
    dominant_lag, dominant_pairs = max(lag_counts, key=lambda item: (item[1], -item[0]))
    return RecurrenceProfile(
        observable_frames=observable_frames,
        undefined_frames=undefined_frames,
        active_feature_dimensions=features.active_dimensions,
        mutual_neighbor_pairs=recurrence_pairs,
        determinism=deterministic_pairs / recurrence_pairs,
        maximum_diagonal_frames=maximum_diagonal,
        dominant_lag_frames=dominant_lag,
        dominant_lag_pair_fraction=dominant_pairs / recurrence_pairs,
    )


def waveform_profile(samples: np.ndarray) -> SpectralWaveformProfile:
    spectra = checked_stft(samples)
    flux, flux_undefined = normalized_half_wave_flux(spectra)
    kurtosis, kurtosis_undefined = spectral_kurtosis(spectra)
    (
        coherence,
        coherence_undefined,
        phase_observable,
        phase_low_coherence,
        phase_weight,
        phase_real,
        phase_imag,
        phase_concentration,
    ) = stereo_coherence(spectra)
    return SpectralWaveformProfile(
        flux=flux,
        flux_undefined_transitions=flux_undefined,
        kurtosis_by_band=kurtosis,
        kurtosis_undefined_by_band=kurtosis_undefined,
        coherence=coherence,
        coherence_power_undefined_bins=coherence_undefined,
        phase_observable_bins=phase_observable,
        phase_low_coherence_bins=phase_low_coherence,
        phase_weight=phase_weight,
        phase_vector_real=phase_real,
        phase_vector_imag=phase_imag,
        phase_concentration=phase_concentration,
        recurrence=recurrence_profile(spectra),
        population_descriptor=population_descriptor(spectra),
    )


def summarize_waveforms(
    profiles: list[SpectralWaveformProfile], expected_waveforms: int
) -> dict[str, Any]:
    if (
        expected_waveforms <= 0
        or expected_waveforms > MAXIMUM_WAVEFORMS
        or len(profiles) != expected_waveforms
    ):
        raise ValueError("spectral-profile waveform denominator mismatch")

    flux = [value for profile in profiles for value in profile.flux]
    flux_undefined = sum(profile.flux_undefined_transitions for profile in profiles)
    expected_transitions = expected_waveforms * CHANNELS * (STFT_FRAMES - 1)
    if len(flux) + flux_undefined != expected_transitions:
        raise ValueError("spectral-flux transition denominator mismatch")

    kurtosis_report = {}
    for name, _, _ in BANDS_HZ:
        values = [
            value for profile in profiles for value in profile.kurtosis_by_band[name]
        ]
        undefined = sum(
            profile.kurtosis_undefined_by_band[name] for profile in profiles
        )
        index = next(index for index, band in enumerate(BANDS_HZ) if band[0] == name)
        frequency_grid = np.fft.rfftfreq(WINDOW_FRAMES, d=1.0 / SAMPLE_RATE)[1:]
        mask = band_mask(frequency_grid, index)
        expected_bins = expected_waveforms * CHANNELS * int(np.count_nonzero(mask))
        if len(values) + undefined != expected_bins:
            raise ValueError("spectral-kurtosis bin denominator mismatch")
        kurtosis_report[name] = {
            "bins": expected_bins,
            "undefined_bins": undefined,
            "excess_kurtosis": quantiles(values) if values else None,
        }

    coherence = [value for profile in profiles for value in profile.coherence]
    coherence_undefined = sum(
        profile.coherence_power_undefined_bins for profile in profiles
    )
    expected_coherence_bins = expected_waveforms * FREQUENCY_BINS
    if len(coherence) + coherence_undefined != expected_coherence_bins:
        raise ValueError("stereo-coherence bin denominator mismatch")
    phase_observable = sum(profile.phase_observable_bins for profile in profiles)
    phase_low = sum(profile.phase_low_coherence_bins for profile in profiles)
    if phase_observable + phase_low != len(coherence):
        raise ValueError("inter-channel phase denominator mismatch")
    phase_weight = sum(profile.phase_weight for profile in profiles)
    phase_real = sum(profile.phase_vector_real for profile in profiles)
    phase_imag = sum(profile.phase_vector_imag for profile in profiles)
    phase_concentrations = [
        profile.phase_concentration
        for profile in profiles
        if profile.phase_concentration is not None
    ]
    if phase_weight > 0.0 and phase_observable > 0:
        phase_vector = complex(phase_real, phase_imag)
        pooled_concentration = min(1.0, abs(phase_vector) / phase_weight)
        pooled_angle = (
            math.atan2(phase_imag, phase_real)
            if pooled_concentration >= PHASE_DIRECTION_MINIMUM_CONCENTRATION
            else None
        )
        pooled = {
            "angle_radians": pooled_angle,
            "concentration": pooled_concentration,
        }
    else:
        pooled = None

    recurrence_profiles = [profile.recurrence for profile in profiles]
    recurrence_frames = expected_waveforms * STFT_FRAMES
    if any(
        not all(
            type(value) is int
            for value in (
                recurrence.observable_frames,
                recurrence.undefined_frames,
                recurrence.active_feature_dimensions,
                recurrence.mutual_neighbor_pairs,
            )
        )
        or not 0 <= recurrence.observable_frames <= STFT_FRAMES
        or not 0 <= recurrence.undefined_frames <= STFT_FRAMES
        or recurrence.observable_frames + recurrence.undefined_frames != STFT_FRAMES
        or not 0
        <= recurrence.active_feature_dimensions
        <= RECURRENCE_FEATURE_DIMENSIONS
        or not 0
        <= recurrence.mutual_neighbor_pairs
        <= recurrence.observable_frames * (recurrence.observable_frames - 1) // 2
        for recurrence in recurrence_profiles
    ):
        raise ValueError("recurrence profile violates its bounded geometry")
    defined_recurrence = []
    for recurrence in recurrence_profiles:
        optional = (
            recurrence.determinism,
            recurrence.maximum_diagonal_frames,
            recurrence.dominant_lag_frames,
            recurrence.dominant_lag_pair_fraction,
        )
        if recurrence.mutual_neighbor_pairs == 0:
            if any(value is not None for value in optional):
                raise ValueError("undefined recurrence profile carries measurements")
            continue
        if any(value is None for value in optional):
            raise ValueError("defined recurrence profile is missing measurements")
        if not (
            type(recurrence.determinism) is float
            and type(recurrence.maximum_diagonal_frames) is int
            and type(recurrence.dominant_lag_frames) is int
            and type(recurrence.dominant_lag_pair_fraction) is float
            and 0.0 <= recurrence.determinism <= 1.0
            and 0 <= recurrence.maximum_diagonal_frames <= STFT_FRAMES
            and RECURRENCE_EXCLUSION_FRAMES
            <= recurrence.dominant_lag_frames
            < STFT_FRAMES
            and 0.0 < recurrence.dominant_lag_pair_fraction <= 1.0
        ):
            raise ValueError("recurrence measurement left its bounded domain")
        defined_recurrence.append(recurrence)
    undefined_recurrence_frames = sum(
        recurrence.undefined_frames for recurrence in recurrence_profiles
    )
    if (
        sum(recurrence.observable_frames for recurrence in recurrence_profiles)
        + undefined_recurrence_frames
        != recurrence_frames
    ):
        raise ValueError("recurrence frame denominator mismatch")

    return {
        "waveforms": expected_waveforms,
        "spectral_flux": {
            "transitions": expected_transitions,
            "undefined_transitions": flux_undefined,
            "normalized_half_wave": quantiles(flux) if flux else None,
        },
        "spectral_kurtosis": {"by_band": kurtosis_report},
        "recurrence": {
            "waveforms": expected_waveforms,
            "undefined_waveforms": expected_waveforms - len(defined_recurrence),
            "frames": {
                "total": recurrence_frames,
                "undefined": undefined_recurrence_frames,
            },
            "active_feature_dimensions": quantiles(
                [
                    recurrence.active_feature_dimensions
                    for recurrence in recurrence_profiles
                ]
            ),
            "mutual_neighbor_pairs": (
                quantiles(
                    [
                        recurrence.mutual_neighbor_pairs
                        for recurrence in defined_recurrence
                    ]
                )
                if defined_recurrence
                else None
            ),
            "determinism": (
                quantiles([recurrence.determinism for recurrence in defined_recurrence])
                if defined_recurrence
                else None
            ),
            "maximum_diagonal_frames": (
                quantiles(
                    [
                        recurrence.maximum_diagonal_frames
                        for recurrence in defined_recurrence
                    ]
                )
                if defined_recurrence
                else None
            ),
            "dominant_lag": {
                "frames": (
                    quantiles(
                        [
                            recurrence.dominant_lag_frames
                            for recurrence in defined_recurrence
                        ]
                    )
                    if defined_recurrence
                    else None
                ),
                "seconds": (
                    quantiles(
                        [
                            recurrence.dominant_lag_frames * HOP_FRAMES / SAMPLE_RATE
                            for recurrence in defined_recurrence
                        ]
                    )
                    if defined_recurrence
                    else None
                ),
                "pair_fraction": (
                    quantiles(
                        [
                            recurrence.dominant_lag_pair_fraction
                            for recurrence in defined_recurrence
                        ]
                    )
                    if defined_recurrence
                    else None
                ),
            },
        },
        "stereo": {
            "coherence": {
                "bins": expected_coherence_bins,
                "power_undefined_bins": coherence_undefined,
                "magnitude_squared": quantiles(coherence) if coherence else None,
            },
            "interchannel_phase": {
                "observable_bins": phase_observable,
                "low_coherence_bins": phase_low,
                "undefined_power_bins": coherence_undefined,
                "pooled_coherence_and_power_weighted_unit_vector": pooled,
                "per_waveform_concentration": (
                    quantiles(phase_concentrations) if phase_concentrations else None
                ),
                "undefined_waveforms": expected_waveforms - len(phase_concentrations),
            },
        },
    }
