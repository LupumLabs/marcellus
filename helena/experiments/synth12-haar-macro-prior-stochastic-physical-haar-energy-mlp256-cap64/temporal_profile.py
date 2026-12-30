#!/usr/bin/env python3
"""Report bounded temporal and PCM-hygiene diagnostics for cap-64 previews."""

from __future__ import annotations

import argparse
import importlib.util
import json
import math
from pathlib import Path
from typing import Any

import numpy as np

BASE_ANALYZER_PATH = Path(__file__).with_name("diagnose_regression.py")
BASE_SPEC = importlib.util.spec_from_file_location(
    "cap64_regression_metrics", BASE_ANALYZER_PATH
)
if BASE_SPEC is None or BASE_SPEC.loader is None:
    raise RuntimeError(f"cannot load shared regression metrics: {BASE_ANALYZER_PATH}")
BASE = importlib.util.module_from_spec(BASE_SPEC)
BASE_SPEC.loader.exec_module(BASE)

SPECTRAL_ANALYZER_PATH = Path(__file__).with_name("waveform_spectral.py")
SPECTRAL_SPEC = importlib.util.spec_from_file_location(
    "cap64_waveform_spectral", SPECTRAL_ANALYZER_PATH
)
if SPECTRAL_SPEC is None or SPECTRAL_SPEC.loader is None:
    raise RuntimeError(f"cannot load spectral diagnostics: {SPECTRAL_ANALYZER_PATH}")
SPECTRAL = importlib.util.module_from_spec(SPECTRAL_SPEC)
SPECTRAL_SPEC.loader.exec_module(SPECTRAL)

POPULATION_ANALYZER_PATH = Path(__file__).with_name("waveform_population.py")
POPULATION_SPEC = importlib.util.spec_from_file_location(
    "cap64_waveform_population", POPULATION_ANALYZER_PATH
)
if POPULATION_SPEC is None or POPULATION_SPEC.loader is None:
    raise RuntimeError(
        f"cannot load population diagnostics: {POPULATION_ANALYZER_PATH}"
    )
POPULATION = importlib.util.module_from_spec(POPULATION_SPEC)
POPULATION_SPEC.loader.exec_module(POPULATION)

MODULATION_ANALYZER_PATH = Path(__file__).with_name("waveform_modulation.py")
MODULATION_SPEC = importlib.util.spec_from_file_location(
    "cap64_waveform_modulation", MODULATION_ANALYZER_PATH
)
if MODULATION_SPEC is None or MODULATION_SPEC.loader is None:
    raise RuntimeError(
        f"cannot load modulation diagnostics: {MODULATION_ANALYZER_PATH}"
    )
MODULATION = importlib.util.module_from_spec(MODULATION_SPEC)
MODULATION_SPEC.loader.exec_module(MODULATION)

if (
    SPECTRAL.SAMPLE_RATE != BASE.SAMPLE_RATE
    or SPECTRAL.CHANNELS != BASE.CHANNELS
    or SPECTRAL.SUFFIX_FRAMES != BASE.TARGET_TOKENS * BASE.TOKEN_FRAMES
    or POPULATION.DESCRIPTOR_DIMENSIONS != SPECTRAL.POPULATION_DESCRIPTOR_DIMENSIONS
    or POPULATION.MAXIMUM_WAVEFORMS != SPECTRAL.MAXIMUM_WAVEFORMS
    or MODULATION.SAMPLE_RATE != SPECTRAL.SAMPLE_RATE
    or MODULATION.CHANNELS != SPECTRAL.CHANNELS
    or MODULATION.SUFFIX_FRAMES != SPECTRAL.SUFFIX_FRAMES
    or MODULATION.HOP_FRAMES != SPECTRAL.HOP_FRAMES
    or MODULATION.MAXIMUM_WAVEFORMS != SPECTRAL.MAXIMUM_WAVEFORMS
):
    raise RuntimeError("waveform diagnostic contracts differ")

PCM_CLIP_MAGNITUDE = 32_767 / 32_768
SILENCE_RMS = 1e-8


def checked_suffix(
    item: dict[str, str], preview_root: Path, control: str
) -> np.ndarray:
    path = Path(item["path"])
    if not path.is_absolute():
        raise ValueError(f"{control} preview path must be absolute")
    return BASE.checked_wav(path, preview_root, item["sha256"])[
        -BASE.TARGET_TOKENS * BASE.TOKEN_FRAMES :
    ]


def quantiles(values: list[float]) -> dict[str, float]:
    if not values or not np.isfinite(values).all():
        raise ValueError("profile summary requires finite values")
    return {
        "minimum": float(np.min(values)),
        "p05": float(np.percentile(values, 5)),
        "median": float(np.median(values)),
        "p95": float(np.percentile(values, 95)),
        "maximum": float(np.max(values)),
    }


def token_profiles(samples: np.ndarray) -> tuple[list[dict[str, float]], int]:
    """Measure scale-invariant local motion and raw PCM hygiene per token."""
    expected_samples = BASE.TARGET_TOKENS * BASE.TOKEN_FRAMES
    if samples.ndim != 1 or samples.size != expected_samples:
        raise ValueError("temporal-profile channel has the wrong suffix extent")
    if not np.isfinite(samples).all():
        raise ValueError("temporal-profile channel contains non-finite samples")

    profiles = []
    degenerate_tokens = 0
    for token in samples.reshape(BASE.TARGET_TOKENS, BASE.TOKEN_FRAMES):
        mean = float(np.mean(token))
        centered = token - mean
        rms = math.sqrt(float(np.mean(np.square(centered))))
        if rms <= SILENCE_RMS:
            degenerate_tokens += 1
        difference_rms = math.sqrt(float(np.mean(np.square(np.diff(token)))))
        profiles.append(
            {
                "normalized_first_difference_rms": (
                    difference_rms / rms if rms > SILENCE_RMS else 0.0
                ),
                "absolute_dc_offset": abs(mean),
                "peak_absolute_amplitude": float(np.max(np.abs(token))),
                "pcm_endpoint_sample_fraction": float(
                    np.mean((token <= -1.0) | (token >= PCM_CLIP_MAGNITUDE))
                ),
            }
        )
    return profiles, degenerate_tokens


def summarize_profiles(
    profiles: list[dict[str, float]],
    degenerate_tokens: int,
    expected_tokens: int,
) -> dict[str, Any]:
    if not profiles:
        raise ValueError("cannot summarize an empty temporal profile")
    if len(profiles) != expected_tokens or degenerate_tokens > expected_tokens:
        raise ValueError("temporal-profile token denominator mismatch")

    metrics = {
        name: quantiles(values)
        for name in profiles[0]
        for values in [[profile[name] for profile in profiles]]
    }
    return {
        "token_channels": expected_tokens,
        "degenerate_token_channels": degenerate_tokens,
        "metrics": metrics,
    }


def summarize_paired_ratios(
    ratios: list[float],
    unsafe_denominators: int,
    expected_pairs: int,
) -> dict[str, Any]:
    if len(ratios) + unsafe_denominators != expected_pairs:
        raise ValueError("temporal-profile pair denominator mismatch")
    if not ratios:
        raise ValueError("identity first differences are never ratio-safe")
    return {
        "paired_token_channels": expected_pairs,
        "ratio_unsafe_identity_token_channels": unsafe_denominators,
        "normalized_first_difference_rms_ratio_to_identity": quantiles(ratios),
    }


def stereo_profile(samples: np.ndarray) -> dict[str, Any]:
    """Measure centered stereo identity and side-energy without a quality label."""
    expected_frames = BASE.TARGET_TOKENS * BASE.TOKEN_FRAMES
    if samples.shape != (expected_frames, BASE.CHANNELS) or BASE.CHANNELS != 2:
        raise ValueError("stereo profile requires the exact stereo suffix extent")
    if not np.isfinite(samples).all():
        raise ValueError("stereo profile contains non-finite samples")

    centered = samples - np.mean(samples, axis=0, keepdims=True)
    left = centered[:, 0]
    right = centered[:, 1]
    left_rms = math.sqrt(float(np.mean(np.square(left))))
    right_rms = math.sqrt(float(np.mean(np.square(right))))
    if left_rms > SILENCE_RMS and right_rms > SILENCE_RMS:
        correlation = float(np.mean(left * right) / (left_rms * right_rms))
        correlation = min(1.0, max(-1.0, correlation))
    else:
        correlation = None

    mid = 0.5 * (left + right)
    side = 0.5 * (left - right)
    mid_energy = float(np.mean(np.square(mid)))
    side_energy = float(np.mean(np.square(side)))
    total_energy = mid_energy + side_energy
    side_energy_fraction = (
        side_energy / total_energy
        if math.sqrt(total_energy) > SILENCE_RMS
        else None
    )
    return {
        "channels_are_exact_duplicates": bool(
            np.array_equal(samples[:, 0], samples[:, 1])
        ),
        "centered_channel_correlation": correlation,
        "centered_side_energy_fraction": side_energy_fraction,
    }


def seed_pair_profile(waveforms: list[np.ndarray]) -> dict[str, Any]:
    """Measure all fixed-seed waveform pairs after per-channel centering."""
    expected_shape = (
        BASE.TARGET_TOKENS * BASE.TOKEN_FRAMES,
        BASE.CHANNELS,
    )
    if len(waveforms) != len(BASE.EXPECTED_SEEDS):
        raise ValueError("seed profile requires every declared seed")
    if any(waveform.shape != expected_shape for waveform in waveforms):
        raise ValueError("seed profile waveform has the wrong suffix extent")
    if any(not np.isfinite(waveform).all() for waveform in waveforms):
        raise ValueError("seed profile waveform contains non-finite samples")

    centered = [
        waveform - np.mean(waveform, axis=0, keepdims=True)
        for waveform in waveforms
    ]
    distances = []
    unsafe_pairs = 0
    duplicate_pairs = 0
    for first in range(len(waveforms)):
        for second in range(first + 1, len(waveforms)):
            if np.array_equal(waveforms[first], waveforms[second]):
                duplicate_pairs += 1
            member_rms = math.sqrt(
                0.5
                * float(
                    np.mean(np.square(centered[first]))
                    + np.mean(np.square(centered[second]))
                )
            )
            if member_rms <= SILENCE_RMS:
                unsafe_pairs += 1
            else:
                distance_rms = math.sqrt(
                    float(np.mean(np.square(centered[first] - centered[second])))
                )
                distances.append(distance_rms / member_rms)
    return {
        "distances": distances,
        "rms_scale_unsafe_pairs": unsafe_pairs,
        "exact_duplicate_pairs": duplicate_pairs,
    }


def summarize_stereo_profiles(
    profiles: list[dict[str, Any]], expected_waveforms: int
) -> dict[str, Any]:
    if expected_waveforms <= 0 or len(profiles) != expected_waveforms:
        raise ValueError("stereo-profile waveform denominator mismatch")
    correlation = [
        profile["centered_channel_correlation"]
        for profile in profiles
        if profile["centered_channel_correlation"] is not None
    ]
    side_fraction = [
        profile["centered_side_energy_fraction"]
        for profile in profiles
        if profile["centered_side_energy_fraction"] is not None
    ]
    return {
        "waveforms": expected_waveforms,
        "exact_duplicate_channel_waveforms": sum(
            profile["channels_are_exact_duplicates"] for profile in profiles
        ),
        "correlation_undefined_waveforms": expected_waveforms - len(correlation),
        "centered_channel_correlation": quantiles(correlation) if correlation else None,
        "side_energy_undefined_waveforms": expected_waveforms - len(side_fraction),
        "centered_side_energy_fraction": (
            quantiles(side_fraction) if side_fraction else None
        ),
    }


def summarize_seed_pairs(
    profiles: list[dict[str, Any]], expected_pairs: int
) -> dict[str, Any]:
    distances = [distance for profile in profiles for distance in profile["distances"]]
    unsafe_pairs = sum(profile["rms_scale_unsafe_pairs"] for profile in profiles)
    duplicate_pairs = sum(profile["exact_duplicate_pairs"] for profile in profiles)
    if (
        expected_pairs <= 0
        or len(distances) + unsafe_pairs != expected_pairs
        or not 0 <= duplicate_pairs <= expected_pairs
    ):
        raise ValueError("seed-profile pair denominator mismatch")
    return {
        "seed_pairs": expected_pairs,
        "exact_duplicate_seed_pairs": duplicate_pairs,
        "rms_scale_unsafe_seed_pairs": unsafe_pairs,
        "centered_rms_distance_relative_to_member_rms": (
            quantiles(distances) if distances else None
        ),
    }


def population_profile(
    report: dict[str, Any],
    preview_root: Path,
    expected_population: str,
) -> dict[str, Any]:
    groups = {
        "identity": ([], 0),
        "true_prefix_one_step": ([], 0),
        "autoregressive": ([], 0),
    }
    generated_controls = {
        "true_prefix_one_step": tuple(
            f"teacher-forced-seed-{seed}" for seed in BASE.EXPECTED_SEEDS
        ),
        "autoregressive": tuple(f"prior-seed-{seed}" for seed in BASE.EXPECTED_SEEDS),
    }
    paired_ratios = {
        "true_prefix_one_step": ([], 0),
        "autoregressive": ([], 0),
    }
    stereo_profiles = {group: [] for group in groups}
    spectral_profiles = {group: [] for group in groups}
    modulation_profiles = {group: [] for group in groups}
    seed_profiles = {group: [] for group in generated_controls}
    for files in BASE.authenticated_preview_files(report, expected_population):
        identity_item = files["four-channel-identity"]
        identity_suffix = checked_suffix(
            identity_item, preview_root, "four-channel-identity"
        )
        stereo_profiles["identity"].append(stereo_profile(identity_suffix))
        spectral_profiles["identity"].append(
            SPECTRAL.waveform_profile(identity_suffix)
        )
        modulation_profiles["identity"].append(
            MODULATION.waveform_profile(identity_suffix)
        )
        identity_by_channel = []
        identity_profiles, identity_degenerate = groups["identity"]
        for channel in range(BASE.CHANNELS):
            channel_profiles, channel_degenerate = token_profiles(
                identity_suffix[:, channel]
            )
            identity_profiles.extend(channel_profiles)
            identity_degenerate += channel_degenerate
            identity_by_channel.append(channel_profiles)
        groups["identity"] = (identity_profiles, identity_degenerate)

        for group, names in generated_controls.items():
            profiles, degenerate = groups[group]
            ratios, unsafe_denominators = paired_ratios[group]
            seeded_suffixes = []
            for name in names:
                item = files[name]
                suffix = checked_suffix(item, preview_root, name)
                seeded_suffixes.append(suffix)
                stereo_profiles[group].append(stereo_profile(suffix))
                spectral_profiles[group].append(SPECTRAL.waveform_profile(suffix))
                modulation_profiles[group].append(MODULATION.waveform_profile(suffix))
                for channel in range(BASE.CHANNELS):
                    channel_profiles, channel_degenerate = token_profiles(
                        suffix[:, channel]
                    )
                    profiles.extend(channel_profiles)
                    degenerate += channel_degenerate
                    for candidate, identity in zip(
                        channel_profiles, identity_by_channel[channel]
                    ):
                        denominator = identity["normalized_first_difference_rms"]
                        if denominator <= 0.0:
                            unsafe_denominators += 1
                        else:
                            ratios.append(
                                candidate["normalized_first_difference_rms"]
                                / denominator
                            )
            groups[group] = (profiles, degenerate)
            paired_ratios[group] = (ratios, unsafe_denominators)
            seed_profiles[group].append(seed_pair_profile(seeded_suffixes))

    summarized = {}
    for group, (profiles, degenerate) in groups.items():
        seeds = 1 if group == "identity" else len(BASE.EXPECTED_SEEDS)
        expected_tokens = (
            BASE.EXPECTED_EXCERPTS * seeds * BASE.CHANNELS * BASE.TARGET_TOKENS
        )
        summarized[group] = summarize_profiles(profiles, degenerate, expected_tokens)
    expected_pairs = (
        BASE.EXPECTED_EXCERPTS
        * len(BASE.EXPECTED_SEEDS)
        * BASE.CHANNELS
        * BASE.TARGET_TOKENS
    )
    seed_pairs_per_excerpt = len(BASE.EXPECTED_SEEDS) * (
        len(BASE.EXPECTED_SEEDS) - 1
    ) // 2
    spectral_expected = {
        group: BASE.EXPECTED_EXCERPTS
        * (1 if group == "identity" else len(BASE.EXPECTED_SEEDS))
        for group in spectral_profiles
    }
    population_descriptors = {
        group: [profile.population_descriptor for profile in profiles]
        for group, profiles in spectral_profiles.items()
    }
    population_distances = {
        "identity_to_true_prefix_one_step": POPULATION.energy_distance(
            population_descriptors["identity"],
            spectral_expected["identity"],
            population_descriptors["true_prefix_one_step"],
            spectral_expected["true_prefix_one_step"],
        ),
        "identity_to_autoregressive": POPULATION.energy_distance(
            population_descriptors["identity"],
            spectral_expected["identity"],
            population_descriptors["autoregressive"],
            spectral_expected["autoregressive"],
        ),
        "true_prefix_one_step_to_autoregressive": POPULATION.energy_distance(
            population_descriptors["true_prefix_one_step"],
            spectral_expected["true_prefix_one_step"],
            population_descriptors["autoregressive"],
            spectral_expected["autoregressive"],
        ),
    }
    return {
        "groups": summarized,
        "comparisons": {
            group: summarize_paired_ratios(ratios, unsafe, expected_pairs)
            for group, (ratios, unsafe) in paired_ratios.items()
        },
        "waveform_collapse": {
            "stereo": {
                group: summarize_stereo_profiles(
                    profiles,
                    BASE.EXPECTED_EXCERPTS
                    * (1 if group == "identity" else len(BASE.EXPECTED_SEEDS)),
                )
                for group, profiles in stereo_profiles.items()
            },
            "seed_dispersion": {
                group: summarize_seed_pairs(
                    profiles,
                    BASE.EXPECTED_EXCERPTS * seed_pairs_per_excerpt,
                )
                for group, profiles in seed_profiles.items()
            },
        },
        "spectral_structure": {
            "policy": SPECTRAL.policy_report(),
            "population_distance_policy": POPULATION.policy_report(),
            "groups": {
                group: SPECTRAL.summarize_waveforms(
                    profiles, spectral_expected[group]
                )
                for group, profiles in spectral_profiles.items()
            },
            "population_distances": population_distances,
        },
        "modulation_structure": {
            "policy": MODULATION.policy_report(),
            "groups": {
                group: MODULATION.summarize_waveforms(
                    profiles, spectral_expected[group]
                )
                for group, profiles in modulation_profiles.items()
            },
        },
    }


def analyze(
    training_report: dict[str, Any],
    training_previews: Path,
    held_out_report: dict[str, Any],
    held_out_previews: Path,
) -> dict[str, Any]:
    provenance = BASE.report_provenance(training_report)
    BASE.require_same_provenance(provenance, BASE.report_provenance(held_out_report))
    return {
        "schema_version": 6,
        "method": "macro_prior_temporal_profile_v6",
        "numpy_version": np.__version__,
        "matched_provenance": provenance,
        "input_trust": (
            "The caller must authenticate both evaluator reports externally. This profile "
            "checks required grid and provenance fields for cross-report consistency, then "
            "verifies the consumed identity and sampled-output WAV digests."
        ),
        "training": population_profile(training_report, training_previews, "training"),
        "held_out": population_profile(held_out_report, held_out_previews, "held_out"),
        "decision_scope": (
            "Report-only waveform diagnostics. These values neither change the ordered gate "
            "nor establish perceptual quality."
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--training-report", required=True, type=Path)
    parser.add_argument("--training-previews", required=True, type=Path)
    parser.add_argument("--held-out-report", required=True, type=Path)
    parser.add_argument("--held-out-previews", required=True, type=Path)
    args = parser.parse_args()
    if np.__version__ != "1.26.2":
        raise ValueError(
            f"temporal profile requires numpy 1.26.2, got {np.__version__}"
        )
    result = analyze(
        BASE.checked_json(args.training_report),
        args.training_previews,
        BASE.checked_json(args.held_out_report),
        args.held_out_previews,
    )
    json.dump(result, fp=__import__("sys").stdout, indent=2, sort_keys=True)
    print()


if __name__ == "__main__":
    main()
