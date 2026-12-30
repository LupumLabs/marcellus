#!/usr/bin/env python3
"""Report reconstruction and causal predictability of compact waveform tokens."""

from __future__ import annotations

import argparse
import importlib.util
import json
import math
from enum import Enum
from pathlib import Path
from typing import Any, NamedTuple

import numpy as np

DIMENSION_PATH = Path(__file__).with_name("dimension_profile.py")
DIMENSION_SPEC = importlib.util.spec_from_file_location(
    "cap64_dimension_profile", DIMENSION_PATH
)
if DIMENSION_SPEC is None or DIMENSION_SPEC.loader is None:
    raise RuntimeError(f"cannot load waveform dimension profile: {DIMENSION_PATH}")
DIMENSION = importlib.util.module_from_spec(DIMENSION_SPEC)
DIMENSION_SPEC.loader.exec_module(DIMENSION)
BASE = DIMENSION.BASE

CANDIDATE_DIMENSIONS = (8, 16, 32, 64, 128)
RIDGE_RELATIVE_PENALTY = 1e-3
ENVELOPE_FRAMES = 64
HAAR_BAND_NAMES = ("low", "low_mid", "high_mid", "high")


class TokenLayout(str, Enum):
    """Closed ownership of waveform lanes within one candidate token."""

    INDEPENDENT_LANES = "independent_lanes"
    JOINT_STEREO = "joint_stereo"


class PopulationSequences(NamedTuple):
    values: np.ndarray
    source_indices: np.ndarray
    suffix_pcm_sha256: frozenset[str]
    token_channel_pcm_sha256: frozenset[str]
    duplicate_token_channels: int


class LinearTokenCodec(NamedTuple):
    layout: TokenLayout
    dimensions_per_lane: int
    mean: np.ndarray
    basis: np.ndarray
    numerical_rank: int
    training_observations: int
    explained_variance_fraction: float

    @property
    def token_dimensions(self) -> int:
        lanes = BASE.CHANNELS if self.layout is TokenLayout.JOINT_STEREO else 1
        return self.dimensions_per_lane * lanes


def load_population(
    report: dict[str, Any],
    preview_root: Path,
    expected_population: str,
) -> PopulationSequences:
    originals = DIMENSION.authenticated_originals(report, expected_population)
    if len(originals) != BASE.EXPECTED_EXCERPTS:
        raise ValueError(f"{expected_population} original preview denominator mismatch")

    suffixes = []
    source_indices = []
    suffix_digests = []
    token_channel_digests = []
    for original in originals:
        samples = BASE.checked_wav(original.path, preview_root, original.sha256)
        suffix = samples[-BASE.TARGET_TOKENS * BASE.TOKEN_FRAMES :]
        suffixes.append(
            suffix.reshape(BASE.TARGET_TOKENS, BASE.TOKEN_FRAMES, BASE.CHANNELS)
            .transpose(2, 0, 1)
            .copy()
        )
        source_indices.append(original.source_index)
        suffix_digests.append(DIMENSION.canonical_suffix_pcm_sha256(suffix))
        token_channel_digests.extend(DIMENSION.token_channel_pcm_sha256(suffix))

    if len(set(suffix_digests)) != len(suffix_digests):
        raise ValueError(
            f"{expected_population} population repeats canonical suffix PCM"
        )
    values = np.asarray(suffixes, dtype=np.float64)
    expected_shape = (
        BASE.EXPECTED_EXCERPTS,
        BASE.CHANNELS,
        BASE.TARGET_TOKENS,
        BASE.TOKEN_FRAMES,
    )
    if values.shape != expected_shape or not np.isfinite(values).all():
        raise ValueError(
            f"{expected_population} token sequences require {expected_shape!r}, "
            f"got {values.shape!r}"
        )
    return PopulationSequences(
        values=values,
        source_indices=np.asarray(source_indices, dtype=np.int64),
        suffix_pcm_sha256=frozenset(suffix_digests),
        token_channel_pcm_sha256=frozenset(token_channel_digests),
        duplicate_token_channels=len(token_channel_digests)
        - len(set(token_channel_digests)),
    )


def require_disjoint_population_pcm(
    training: PopulationSequences, held_out: PopulationSequences
) -> None:
    if training.suffix_pcm_sha256 & held_out.suffix_pcm_sha256:
        raise ValueError("training and held-out populations reuse canonical suffix PCM")
    if training.token_channel_pcm_sha256 & held_out.token_channel_pcm_sha256:
        raise ValueError("training and held-out populations reuse token-channel PCM")


def token_matrix(values: np.ndarray, layout: TokenLayout) -> np.ndarray:
    checked_sequences(values)
    excerpts, channels, tokens, frames = values.shape
    if layout is TokenLayout.INDEPENDENT_LANES:
        return values.reshape(excerpts * channels * tokens, frames)
    return values.transpose(0, 2, 1, 3).reshape(excerpts * tokens, channels * frames)


def checked_sequences(values: np.ndarray) -> None:
    expected_tail = (BASE.CHANNELS, BASE.TARGET_TOKENS, BASE.TOKEN_FRAMES)
    if (
        values.ndim != 4
        or values.shape[0] < 2
        or values.shape[1:] != expected_tail
        or not np.isfinite(values).all()
    ):
        raise ValueError(
            "token population requires finite [excerpts, channels, tokens, frames]"
        )


def fit_codec(
    training: np.ndarray,
    layout: TokenLayout,
    dimensions_per_lane: int,
) -> LinearTokenCodec:
    if dimensions_per_lane not in CANDIDATE_DIMENSIONS:
        raise ValueError(
            f"unsupported token dimensions per lane: {dimensions_per_lane}"
        )
    matrix = token_matrix(training, layout)
    dimensions = dimensions_per_lane * (
        BASE.CHANNELS if layout is TokenLayout.JOINT_STEREO else 1
    )
    maximum_rank = min(matrix.shape[0] - 1, matrix.shape[1])
    if dimensions > maximum_rank:
        raise ValueError(
            f"{layout.value} token dimension {dimensions} exceeds empirical rank "
            f"ceiling {maximum_rank}"
        )
    mean = np.mean(matrix, axis=0, keepdims=True)
    _, singular_values, right_vectors = np.linalg.svd(
        matrix - mean, full_matrices=False
    )
    leading = float(singular_values[0])
    if not math.isfinite(leading) or leading <= 0.0:
        raise ValueError("training token population has no centered variation")
    tolerance = max(matrix.shape) * np.finfo(np.float64).eps * leading
    numerical_rank = int(np.count_nonzero(singular_values > tolerance))
    if dimensions > numerical_rank:
        raise ValueError(
            f"{layout.value} token dimension {dimensions} exceeds numerical rank "
            f"{numerical_rank}"
        )
    total_variance = float(np.sum(np.square(singular_values[:maximum_rank])))
    explained = float(np.sum(np.square(singular_values[:dimensions])) / total_variance)
    return LinearTokenCodec(
        layout=layout,
        dimensions_per_lane=dimensions_per_lane,
        mean=mean,
        basis=right_vectors[:dimensions],
        numerical_rank=numerical_rank,
        training_observations=matrix.shape[0],
        explained_variance_fraction=min(1.0, max(0.0, explained)),
    )


def encode(codec: LinearTokenCodec, values: np.ndarray) -> np.ndarray:
    excerpts, channels, tokens, _ = values.shape
    coordinates = (token_matrix(values, codec.layout) - codec.mean) @ codec.basis.T
    if codec.layout is TokenLayout.INDEPENDENT_LANES:
        return coordinates.reshape(excerpts, channels, tokens, codec.token_dimensions)
    return coordinates.reshape(excerpts, tokens, codec.token_dimensions)


def decode(codec: LinearTokenCodec, coordinates: np.ndarray) -> np.ndarray:
    matrix = coordinates.reshape(-1, codec.token_dimensions) @ codec.basis + codec.mean
    if codec.layout is TokenLayout.INDEPENDENT_LANES:
        excerpts, channels, tokens, _ = coordinates.shape
        return matrix.reshape(excerpts, channels, tokens, BASE.TOKEN_FRAMES)
    excerpts, tokens, _ = coordinates.shape
    return matrix.reshape(excerpts, tokens, BASE.CHANNELS, BASE.TOKEN_FRAMES).transpose(
        0, 2, 1, 3
    )


def flattened_channels(values: np.ndarray) -> np.ndarray:
    return values.reshape(-1, BASE.TOKEN_FRAMES)


def haar_bands(values: np.ndarray) -> np.ndarray:
    if values.shape[-1] != BASE.TOKEN_FRAMES:
        raise ValueError("Haar profile requires complete waveform tokens")
    blocks = values.reshape(*values.shape[:-1], -1, 4)
    x0, x1, x2, x3 = (blocks[..., index] for index in range(4))
    return np.stack(
        (
            (x0 + x1 + x2 + x3) * 0.5,
            (x0 + x1 - x2 - x3) * 0.5,
            (x0 - x1 - x2 + x3) * 0.5,
            (x0 - x1 + x2 - x3) * 0.5,
        ),
        axis=-2,
    )


def envelope(values: np.ndarray) -> np.ndarray:
    if BASE.TOKEN_FRAMES % ENVELOPE_FRAMES:
        raise ValueError("envelope frame does not divide the token")
    framed = values.reshape(*values.shape[:-1], -1, ENVELOPE_FRAMES)
    return np.sqrt(np.mean(np.square(framed), axis=-1))


def stereo_values(values: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    if values.shape[1] != 2:
        raise ValueError("stereo profile requires exactly two waveform lanes")
    centered = values - np.mean(values, axis=-1, keepdims=True)
    left, right = centered[:, 0], centered[:, 1]
    left_rms = np.sqrt(np.mean(np.square(left), axis=-1))
    right_rms = np.sqrt(np.mean(np.square(right), axis=-1))
    correlation = np.full(left_rms.shape, np.nan)
    correlation_safe = (left_rms > DIMENSION.SILENCE_RMS) & (
        right_rms > DIMENSION.SILENCE_RMS
    )
    correlation[correlation_safe] = np.mean(
        left[correlation_safe] * right[correlation_safe], axis=-1
    ) / (left_rms[correlation_safe] * right_rms[correlation_safe])
    mid = 0.5 * (left + right)
    side = 0.5 * (left - right)
    mid_energy = np.mean(np.square(mid), axis=-1)
    side_energy = np.mean(np.square(side), axis=-1)
    total = mid_energy + side_energy
    fraction = np.full(total.shape, np.nan)
    side_safe = np.sqrt(total) > DIMENSION.SILENCE_RMS
    fraction[side_safe] = side_energy[side_safe] / total[side_safe]
    return np.clip(correlation, -1.0, 1.0), fraction


def difference_summary(target: np.ndarray, reconstructed: np.ndarray) -> dict[str, Any]:
    safe = np.isfinite(target) & np.isfinite(reconstructed)
    values = np.abs(target[safe] - reconstructed[safe])
    return {
        "observations": int(target.size),
        "undefined_observations": int(target.size - np.count_nonzero(safe)),
        "absolute_error": DIMENSION.quantiles(values) if values.size else None,
    }


def reconstruction_summary(
    target: np.ndarray, reconstructed: np.ndarray
) -> dict[str, Any]:
    if target.shape != reconstructed.shape:
        raise ValueError("reconstruction operands require the same token extent")
    target_rows = flattened_channels(target)
    reconstructed_rows = flattened_channels(reconstructed)
    target_bands = haar_bands(target)
    reconstructed_bands = haar_bands(reconstructed)
    target_correlation, target_side = stereo_values(target)
    reconstructed_correlation, reconstructed_side = stereo_values(reconstructed)
    return {
        "waveform": DIMENSION.structure_summary(target_rows, reconstructed_rows),
        "haar_bands": {
            name: DIMENSION.structure_summary(
                target_bands[..., index, :].reshape(-1, BASE.TOKEN_FRAMES // 4),
                reconstructed_bands[..., index, :].reshape(-1, BASE.TOKEN_FRAMES // 4),
            )
            for index, name in enumerate(HAAR_BAND_NAMES)
        },
        "rms_envelope": DIMENSION.structure_summary(
            envelope(target).reshape(-1, BASE.TOKEN_FRAMES // ENVELOPE_FRAMES),
            envelope(reconstructed).reshape(-1, BASE.TOKEN_FRAMES // ENVELOPE_FRAMES),
        ),
        "stereo": {
            "centered_channel_correlation": difference_summary(
                target_correlation, reconstructed_correlation
            ),
            "centered_side_energy_fraction": difference_summary(
                target_side, reconstructed_side
            ),
        },
    }


def fit_ridge(inputs: np.ndarray, targets: np.ndarray) -> tuple[np.ndarray, float]:
    if inputs.shape != targets.shape or inputs.ndim != 2:
        raise ValueError("ridge operands require equal two-dimensional extents")
    gram = inputs.T @ inputs
    penalty = RIDGE_RELATIVE_PENALTY * float(np.trace(gram)) / inputs.shape[1]
    if not math.isfinite(penalty) or penalty <= 0.0:
        raise ValueError("ridge inputs have no finite energy")
    weights = np.linalg.solve(
        gram + penalty * np.eye(inputs.shape[1], dtype=np.float64),
        inputs.T @ targets,
    )
    return weights, penalty


def shuffled_excerpt_indices(source_indices: np.ndarray) -> np.ndarray:
    result = np.empty_like(source_indices)
    for source in sorted(set(int(value) for value in source_indices)):
        indices = np.flatnonzero(source_indices == source)
        if indices.size < 2:
            raise ValueError("source-preserving shuffle needs two excerpts per source")
        result[indices] = np.roll(indices, 1)
    return result


def prediction_coordinates(
    codec: LinearTokenCodec,
    training: np.ndarray,
    held_out: np.ndarray,
    held_out_sources: np.ndarray,
) -> tuple[np.ndarray, dict[str, np.ndarray], float]:
    training_coordinates = encode(codec, training)
    held_out_coordinates = encode(codec, held_out)
    if codec.layout is TokenLayout.INDEPENDENT_LANES:
        train_sequences = training_coordinates.reshape(
            -1, BASE.TARGET_TOKENS, codec.token_dimensions
        )
        held_sequences = held_out_coordinates.reshape(
            -1, BASE.TARGET_TOKENS, codec.token_dimensions
        )
        shuffled = shuffled_excerpt_indices(held_out_sources)
        shuffled_sequences = held_out_coordinates[shuffled].reshape(
            -1, BASE.TARGET_TOKENS, codec.token_dimensions
        )
    else:
        train_sequences = training_coordinates
        held_sequences = held_out_coordinates
        shuffled_sequences = held_out_coordinates[
            shuffled_excerpt_indices(held_out_sources)
        ]

    weights, penalty = fit_ridge(
        train_sequences[:, :-1].reshape(-1, codec.token_dimensions),
        train_sequences[:, 1:].reshape(-1, codec.token_dimensions),
    )
    targets = held_sequences[:, 1:]
    zeros = np.zeros_like(targets)
    return (
        targets,
        {
            "training_mean": zeros,
            "previous_token": held_sequences[:, :-1],
            "ridge_true_prefix": held_sequences[:, :-1] @ weights,
            "ridge_source_shuffled_prefix": shuffled_sequences[:, :-1] @ weights,
        },
        penalty,
    )


def coordinate_waveforms(
    codec: LinearTokenCodec,
    coordinates: np.ndarray,
    excerpts: int,
) -> np.ndarray:
    if codec.layout is TokenLayout.INDEPENDENT_LANES:
        shaped = coordinates.reshape(
            excerpts, BASE.CHANNELS, BASE.TARGET_TOKENS - 1, codec.token_dimensions
        )
    else:
        shaped = coordinates.reshape(
            excerpts, BASE.TARGET_TOKENS - 1, codec.token_dimensions
        )
    return decode(codec, shaped)


def residual_summary(target: np.ndarray, prediction: np.ndarray) -> dict[str, Any]:
    residual = target - prediction
    target_rows = target.reshape(target.shape[0] * target.shape[1], -1)
    residual_rows = residual.reshape(residual.shape[0] * residual.shape[1], -1)
    target_rms = np.sqrt(np.mean(np.square(target_rows), axis=1))
    residual_rms = np.sqrt(np.mean(np.square(residual_rows), axis=1))
    safe = target_rms > DIMENSION.SILENCE_RMS
    ratios = residual_rms[safe] / target_rms[safe]
    spectrum = np.abs(np.fft.rfft(residual_rows, axis=1)) ** 2
    spectrum = spectrum[:, 1:]
    spectral_safe = residual_rms > DIMENSION.SILENCE_RMS
    safe_spectrum = spectrum[spectral_safe] + np.finfo(np.float64).tiny
    flatness = np.exp(np.mean(np.log(safe_spectrum), axis=1)) / np.mean(
        safe_spectrum, axis=1
    )
    difference = np.diff(residual_rows, axis=1)
    difference_rms = np.sqrt(np.mean(np.square(difference), axis=1))
    centered = residual_rows - np.mean(residual_rows, axis=1, keepdims=True)
    centered_rms = np.sqrt(np.mean(np.square(centered), axis=1))
    roughness_safe = centered_rms > DIMENSION.SILENCE_RMS
    roughness = difference_rms[roughness_safe] / centered_rms[roughness_safe]
    residual_envelope = envelope(residual).reshape(residual_rows.shape[0], -1)
    envelope_mean = np.mean(residual_envelope, axis=1)
    modulation_safe = envelope_mean > DIMENSION.SILENCE_RMS
    modulation = (
        np.std(residual_envelope[modulation_safe], axis=1)
        / envelope_mean[modulation_safe]
    )
    return {
        "sequence_channels": int(residual_rows.shape[0]),
        "target_scale_unsafe_sequence_channels": int(np.count_nonzero(~safe)),
        "rms_relative_to_target": DIMENSION.quantiles(ratios) if ratios.size else None,
        "spectral_undefined_sequence_channels": int(np.count_nonzero(~spectral_safe)),
        "spectral_flatness": DIMENSION.quantiles(flatness) if flatness.size else None,
        "centered_scale_unsafe_sequence_channels": int(
            np.count_nonzero(~roughness_safe)
        ),
        "first_difference_rms_relative_to_centered_rms": (
            DIMENSION.quantiles(roughness) if roughness.size else None
        ),
        "envelope_mean_unsafe_sequence_channels": int(
            np.count_nonzero(~modulation_safe)
        ),
        "envelope_modulation_depth": (
            DIMENSION.quantiles(modulation) if modulation.size else None
        ),
    }


def candidate_profile(
    training: PopulationSequences,
    held_out: PopulationSequences,
    layout: TokenLayout,
    dimensions_per_lane: int,
) -> dict[str, Any]:
    codec = fit_codec(training.values, layout, dimensions_per_lane)
    held_coordinates = encode(codec, held_out.values)
    oracle = decode(codec, held_coordinates)
    target_coordinates, predictions, ridge_penalty = prediction_coordinates(
        codec,
        training.values,
        held_out.values,
        held_out.source_indices,
    )
    target = held_out.values[:, :, 1:]
    prediction_reports = {}
    for name, coordinates in predictions.items():
        waveform = coordinate_waveforms(codec, coordinates, held_out.values.shape[0])
        prediction_reports[name] = {
            "reconstruction": reconstruction_summary(target, waveform),
            "unexplained_remainder": residual_summary(target, waveform),
        }
    target_oracle = coordinate_waveforms(
        codec, target_coordinates, held_out.values.shape[0]
    )
    lanes_per_token = BASE.CHANNELS if layout is TokenLayout.JOINT_STEREO else 1
    waveform_values_per_token = BASE.TOKEN_FRAMES * lanes_per_token
    training_sequences = training.values.shape[0] * (
        BASE.CHANNELS if layout is TokenLayout.INDEPENDENT_LANES else 1
    )
    held_out_sequences = held_out.values.shape[0] * (
        BASE.CHANNELS if layout is TokenLayout.INDEPENDENT_LANES else 1
    )
    return {
        "layout": layout.value,
        "dimensions_per_lane": dimensions_per_lane,
        "token_dimensions": codec.token_dimensions,
        "tokens_per_stereo_interval": BASE.CHANNELS // lanes_per_token,
        "waveform_values_per_token": waveform_values_per_token,
        "scalar_compression_ratio": waveform_values_per_token / codec.token_dimensions,
        "training_observations": codec.training_observations,
        "training_transition_observations": training_sequences
        * (BASE.TARGET_TOKENS - 1),
        "held_out_transition_observations": held_out_sequences
        * (BASE.TARGET_TOKENS - 1),
        "training_numerical_rank": codec.numerical_rank,
        "training_explained_variance_fraction": codec.explained_variance_fraction,
        "held_out_oracle_reconstruction": reconstruction_summary(
            held_out.values, oracle
        ),
        "held_out_target_oracle_after_first_token": reconstruction_summary(
            target, target_oracle
        ),
        "ridge_relative_penalty": RIDGE_RELATIVE_PENALTY,
        "ridge_effective_penalty": ridge_penalty,
        "held_out_causal_prediction": prediction_reports,
    }


def analyze(
    training_report: dict[str, Any],
    training_previews: Path,
    held_out_report: dict[str, Any],
    held_out_previews: Path,
) -> dict[str, Any]:
    provenance = BASE.report_provenance(training_report)
    BASE.require_same_provenance(provenance, BASE.report_provenance(held_out_report))
    training_originals = DIMENSION.authenticated_originals(training_report, "training")
    held_out_originals = DIMENSION.authenticated_originals(held_out_report, "held_out")
    DIMENSION.require_disjoint_populations(training_originals, held_out_originals)
    training = load_population(training_report, training_previews, "training")
    held_out = load_population(held_out_report, held_out_previews, "held_out")
    require_disjoint_population_pcm(training, held_out)
    candidates = [
        candidate_profile(training, held_out, layout, dimensions)
        for layout in TokenLayout
        for dimensions in CANDIDATE_DIMENSIONS
    ]
    return {
        "schema_version": 1,
        "method": "macro_prior_continuous_token_profile_v1",
        "numpy_version": np.__version__,
        "matched_provenance": provenance,
        "source_control": "original",
        "candidate_dimensions_per_lane": list(CANDIDATE_DIMENSIONS),
        "candidate_layouts": [layout.value for layout in TokenLayout],
        "training_duplicate_token_channels": training.duplicate_token_channels,
        "held_out_duplicate_token_channels": held_out.duplicate_token_channels,
        "candidates": candidates,
        "input_trust": (
            "The caller must authenticate both evaluator reports externally. This profile "
            "checks their required grid and provenance fields, then authenticates each "
            "consumed original-control WAV and rejects cross-population PCM reuse."
        ),
        "decision_scope": (
            "Report-only continuous-token reconstruction, one-token causal predictability, "
            "and unexplained-remainder characterization. It selects no representation, "
            "changes no gate, and authorizes no training or promotion."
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
            f"tokenization profile requires numpy 1.26.2, got {np.__version__}"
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
