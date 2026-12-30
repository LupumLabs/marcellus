#!/usr/bin/env python3
"""Report split-aware waveform dimension support for cap-64 previews."""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import math
from pathlib import Path
from typing import Any, NamedTuple

import numpy as np

BASE_ANALYZER_PATH = Path(__file__).with_name("diagnose_regression.py")
BASE_SPEC = importlib.util.spec_from_file_location(
    "cap64_regression_metrics", BASE_ANALYZER_PATH
)
if BASE_SPEC is None or BASE_SPEC.loader is None:
    raise RuntimeError(f"cannot load shared regression metrics: {BASE_ANALYZER_PATH}")
BASE = importlib.util.module_from_spec(BASE_SPEC)
BASE_SPEC.loader.exec_module(BASE)

SILENCE_RMS = 1e-8
QUANTILES = (0.0, 0.05, 0.5, 0.95, 1.0)
QUANTILE_NAMES = ("minimum", "p05", "median", "p95", "maximum")


class OriginalPreview(NamedTuple):
    source_index: int
    start_frame: int
    end_frame: int
    path: Path
    sha256: str


class OriginalTokenPopulation(NamedTuple):
    matrix: np.ndarray
    suffix_pcm_sha256: frozenset[str]
    observation_pcm_sha256: frozenset[str]
    raw_observations: int
    duplicate_observations: int


def checked_matrix(matrix: np.ndarray, name: str) -> np.ndarray:
    value = np.asarray(matrix, dtype=np.float64)
    if value.ndim != 2 or value.shape[0] < 2 or value.shape[1] < 2:
        raise ValueError(f"{name} matrix requires at least two observations and features")
    if not np.isfinite(value).all():
        raise ValueError(f"{name} matrix contains non-finite values")
    return value


def checked_split_ranges(
    report: dict[str, Any],
    source_index: int,
) -> tuple[int, list[tuple[int, int]]]:
    split = report.get("frame_split")
    sources = split.get("sources") if isinstance(split, dict) else None
    embargo = split.get("embargo_frames") if isinstance(split, dict) else None
    if (
        not isinstance(sources, list)
        or len(sources) != BASE.EXPECTED_SOURCES
        or type(embargo) is not int
        or embargo < 0
    ):
        raise ValueError("frame split has malformed source or embargo coverage")
    source = sources[source_index]
    frames = source.get("frames") if isinstance(source, dict) else None
    evaluation = source.get("evaluation") if isinstance(source, dict) else None
    if type(frames) is not int or frames <= 0 or not isinstance(evaluation, list):
        raise ValueError(f"frame split source {source_index} is malformed")

    ranges = []
    for item in evaluation:
        start = item.get("start_frame") if isinstance(item, dict) else None
        end = item.get("end_frame") if isinstance(item, dict) else None
        if (
            type(start) is not int
            or type(end) is not int
            or not 0 <= start < end <= frames
        ):
            raise ValueError(f"frame split source {source_index} has a malformed range")
        ranges.append((start, end))
    if len(ranges) != BASE.EXPECTED_BLOCKS or any(
        left[1] > right[0] for left, right in zip(ranges, ranges[1:])
    ):
        raise ValueError(f"frame split source {source_index} range coverage is malformed")
    return embargo, ranges


def authenticated_originals(
    report: dict[str, Any],
    expected_population: str,
) -> list[OriginalPreview]:
    files_by_preview = list(
        BASE.authenticated_preview_files(report, expected_population)
    )
    previews = report["previews"]
    originals = []
    for preview, files in zip(previews, files_by_preview):
        source_index = preview["source_index"]
        block_index = preview["block_index"]
        start = preview.get("start_frame")
        end = preview.get("end_frame")
        if (
            type(start) is not int
            or type(end) is not int
            or end - start != BASE.EXCERPT_FRAMES
        ):
            raise ValueError(
                f"{expected_population} preview has a malformed frame interval"
            )
        embargo, evaluation = checked_split_ranges(report, source_index)
        source_frames = report["frame_split"]["sources"][source_index]["frames"]
        if not 0 <= start < end <= source_frames:
            raise ValueError(f"{expected_population} preview exceeds its source extent")
        if expected_population == "held_out":
            split_start, split_end = evaluation[block_index]
            if not (split_start <= start and end <= split_end):
                raise ValueError("held-out preview is outside its declared evaluation block")
        elif expected_population == "training":
            if any(
                start < min(source_frames, split_end + embargo)
                and max(0, split_start - embargo) < end
                for split_start, split_end in evaluation
            ):
                raise ValueError("training preview intersects an embargoed evaluation block")
        else:
            raise ValueError(f"unsupported evaluation population: {expected_population}")
        item = files["original"]
        path = Path(item["path"])
        if not path.is_absolute():
            raise ValueError(
                f"{expected_population} original preview path must be absolute"
            )
        originals.append(
            OriginalPreview(
                source_index=source_index,
                start_frame=start,
                end_frame=end,
                path=path,
                sha256=item["sha256"],
            )
        )
    return originals


def require_disjoint_populations(
    training: list[OriginalPreview],
    held_out: list[OriginalPreview],
) -> None:
    require_nonoverlapping_intervals(training, "training")
    require_nonoverlapping_intervals(held_out, "held-out")
    training_digests = {preview.sha256 for preview in training}
    held_out_digests = {preview.sha256 for preview in held_out}
    if training_digests & held_out_digests:
        raise ValueError("training and held-out original previews reuse WAV digests")
    if any(
        left.source_index == right.source_index
        and left.start_frame < right.end_frame
        and right.start_frame < left.end_frame
        for left in training
        for right in held_out
    ):
        raise ValueError("training and held-out original preview intervals overlap")


def require_nonoverlapping_intervals(
    previews: list[OriginalPreview],
    population: str,
) -> None:
    ordered = sorted(
        previews,
        key=lambda preview: (
            preview.source_index,
            preview.start_frame,
            preview.end_frame,
        ),
    )
    for left, right in zip(ordered, ordered[1:]):
        if left.source_index == right.source_index and right.start_frame < left.end_frame:
            raise ValueError(f"{population} original preview intervals overlap")


def canonical_suffix_pcm_sha256(suffix: np.ndarray) -> str:
    expected_shape = (
        BASE.TARGET_TOKENS * BASE.TOKEN_FRAMES,
        BASE.CHANNELS,
    )
    if suffix.shape != expected_shape or not np.isfinite(suffix).all():
        raise ValueError("canonical PCM digest requires the exact finite suffix extent")
    pcm = np.rint(suffix * 32_768).astype("<i2")
    if not np.array_equal(pcm.astype(np.float64) / 32_768.0, suffix):
        raise ValueError("decoded suffix cannot be represented as canonical int16 PCM")
    return f"sha256:{hashlib.sha256(pcm.tobytes(order='C')).hexdigest()}"


def require_disjoint_suffix_pcm(
    training: OriginalTokenPopulation,
    held_out: OriginalTokenPopulation,
) -> None:
    if training.suffix_pcm_sha256 & held_out.suffix_pcm_sha256:
        raise ValueError("training and held-out populations reuse canonical suffix PCM")
    if training.observation_pcm_sha256 & held_out.observation_pcm_sha256:
        raise ValueError("training and held-out populations reuse token-channel PCM")


def token_channel_pcm_sha256(suffix: np.ndarray) -> list[str]:
    expected_shape = (
        BASE.TARGET_TOKENS * BASE.TOKEN_FRAMES,
        BASE.CHANNELS,
    )
    if suffix.shape != expected_shape or not np.isfinite(suffix).all():
        raise ValueError("token-channel digest requires the exact finite suffix extent")
    digests = []
    for channel in range(BASE.CHANNELS):
        for token in suffix[:, channel].reshape(
            BASE.TARGET_TOKENS, BASE.TOKEN_FRAMES
        ):
            pcm = np.rint(token * 32_768).astype("<i2")
            if not np.array_equal(pcm.astype(np.float64) / 32_768.0, token):
                raise ValueError("token channel cannot be represented as canonical int16 PCM")
            digests.append(f"sha256:{hashlib.sha256(pcm.tobytes()).hexdigest()}")
    return digests


def original_token_matrix(
    originals: list[OriginalPreview],
    preview_root: Path,
    expected_population: str,
) -> OriginalTokenPopulation:
    if len(originals) != BASE.EXPECTED_EXCERPTS:
        raise ValueError(f"{expected_population} original preview denominator mismatch")
    rows = []
    observation_digests = []
    pcm_digests = []
    for original in originals:
        samples = BASE.checked_wav(
            original.path, preview_root, original.sha256
        )
        suffix = samples[-BASE.TARGET_TOKENS * BASE.TOKEN_FRAMES :]
        pcm_digests.append(canonical_suffix_pcm_sha256(suffix))
        observation_digests.extend(token_channel_pcm_sha256(suffix))
        for channel in range(BASE.CHANNELS):
            rows.extend(suffix[:, channel].reshape(BASE.TARGET_TOKENS, BASE.TOKEN_FRAMES))

    raw_matrix = np.asarray(rows, dtype=np.float64)
    expected_shape = (
        BASE.EXPECTED_EXCERPTS * BASE.CHANNELS * BASE.TARGET_TOKENS,
        BASE.TOKEN_FRAMES,
    )
    if raw_matrix.shape != expected_shape or len(observation_digests) != expected_shape[0]:
        raise ValueError(
            f"{expected_population} token matrix extent mismatch: "
            f"expected {expected_shape!r}, got {raw_matrix.shape!r}"
        )
    if len(set(pcm_digests)) != len(pcm_digests):
        raise ValueError(f"{expected_population} population repeats canonical suffix PCM")
    seen = set()
    unique_indices = []
    for index, digest in enumerate(observation_digests):
        if digest not in seen:
            seen.add(digest)
            unique_indices.append(index)
    matrix = raw_matrix[unique_indices]
    return OriginalTokenPopulation(
        checked_matrix(matrix, expected_population),
        frozenset(pcm_digests),
        frozenset(seen),
        len(observation_digests),
        len(observation_digests) - len(unique_indices),
    )


def candidate_dimensions(maximum_empirical_rank: int, numerical_rank: int) -> list[int]:
    if maximum_empirical_rank < 1:
        raise ValueError("dimension profile requires positive empirical rank support")
    if not 0 <= numerical_rank <= maximum_empirical_rank:
        raise ValueError("numerical rank exceeds empirical rank support")

    candidates = {maximum_empirical_rank}
    dimension = 1
    while dimension < maximum_empirical_rank:
        candidates.add(dimension)
        dimension *= 2
    if numerical_rank > 0:
        candidates.add(numerical_rank)
    return sorted(candidates)


def quantiles(values: np.ndarray) -> dict[str, float]:
    values = np.asarray(values, dtype=np.float64)
    if values.ndim != 1 or values.size == 0 or not np.isfinite(values).all():
        raise ValueError("dimension-profile summary requires finite scalar values")
    return {
        name: float(value)
        for name, value in zip(QUANTILE_NAMES, np.quantile(values, QUANTILES))
    }


def relative_error_summary(
    target: np.ndarray,
    reconstructed: np.ndarray,
) -> dict[str, Any]:
    if target.shape != reconstructed.shape or target.ndim != 2:
        raise ValueError("relative-error operands must have the same matrix extent")
    centered_target = target - np.mean(target, axis=1, keepdims=True)
    error = reconstructed - target
    centered_error = error.copy()
    centered_error -= np.mean(centered_error, axis=1, keepdims=True)
    centered_denominator = np.sqrt(np.mean(np.square(centered_target), axis=1))
    centered_safe = centered_denominator > SILENCE_RMS
    centered_values = np.sqrt(
        np.mean(np.square(centered_error[centered_safe]), axis=1)
    ) / centered_denominator[centered_safe]
    raw_denominator = np.sqrt(np.mean(np.square(target), axis=1))
    raw_safe = raw_denominator > SILENCE_RMS
    raw_values = np.sqrt(np.mean(np.square(error[raw_safe]), axis=1)) / raw_denominator[
        raw_safe
    ]
    dc_error = np.abs(np.mean(error, axis=1))
    return {
        "observations": int(target.shape[0]),
        "raw_scale_unsafe_target_observations": int(np.count_nonzero(~raw_safe)),
        "relative_rms_error": quantiles(raw_values) if raw_values.size else None,
        "absolute_dc_offset_error": quantiles(dc_error),
        "centered_scale_unsafe_target_observations": int(
            np.count_nonzero(~centered_safe)
        ),
        "relative_centered_rms_error": (
            quantiles(centered_values) if centered_values.size else None
        ),
    }


def first_difference_error_summary(
    target: np.ndarray,
    reconstructed: np.ndarray,
) -> dict[str, Any]:
    if target.shape != reconstructed.shape or target.ndim != 2:
        raise ValueError("first-difference operands must have the same matrix extent")
    target_difference = np.diff(target, axis=1)
    error_difference = np.diff(reconstructed, axis=1) - target_difference
    denominator = np.sqrt(np.mean(np.square(target_difference), axis=1))
    safe = denominator > SILENCE_RMS
    values = np.sqrt(np.mean(np.square(error_difference[safe]), axis=1)) / denominator[safe]
    return {
        "observations": int(target.shape[0]),
        "unsafe_target_observations": int(np.count_nonzero(~safe)),
        "relative_first_difference_rms_error": quantiles(values) if values.size else None,
    }


def centered_correlation_summary(
    target: np.ndarray,
    reconstructed: np.ndarray,
) -> dict[str, Any]:
    if target.shape != reconstructed.shape or target.ndim != 2:
        raise ValueError("correlation operands must have the same matrix extent")
    centered_target = target - np.mean(target, axis=1, keepdims=True)
    centered_reconstructed = reconstructed - np.mean(
        reconstructed, axis=1, keepdims=True
    )
    target_rms = np.sqrt(np.mean(np.square(centered_target), axis=1))
    reconstructed_rms = np.sqrt(np.mean(np.square(centered_reconstructed), axis=1))
    safe = (target_rms > SILENCE_RMS) & (reconstructed_rms > SILENCE_RMS)
    values = np.mean(
        centered_target[safe] * centered_reconstructed[safe], axis=1
    ) / (target_rms[safe] * reconstructed_rms[safe])
    values = np.clip(values, -1.0, 1.0)
    return {
        "observations": int(target.shape[0]),
        "undefined_observations": int(np.count_nonzero(~safe)),
        "centered_correlation": quantiles(values) if values.size else None,
    }


def structure_summary(
    target: np.ndarray,
    reconstructed: np.ndarray,
) -> dict[str, Any]:
    return {
        "waveform": relative_error_summary(target, reconstructed),
        "first_difference": first_difference_error_summary(target, reconstructed),
        "correlation": centered_correlation_summary(target, reconstructed),
    }


def reconstruct(matrix: np.ndarray, mean: np.ndarray, basis: np.ndarray) -> np.ndarray:
    centered = matrix - mean
    return (centered @ basis.T) @ basis + mean


def dimension_profile(
    training: np.ndarray,
    held_out: np.ndarray,
) -> dict[str, Any]:
    training = checked_matrix(training, "training")
    held_out = checked_matrix(held_out, "held-out")
    if held_out.shape[1] != training.shape[1]:
        raise ValueError("training and held-out feature extents differ")

    mean = np.mean(training, axis=0, keepdims=True)
    centered_training = training - mean
    _, singular_values, right_vectors = np.linalg.svd(
        centered_training, full_matrices=False
    )
    maximum_empirical_rank = min(training.shape[0] - 1, training.shape[1])
    leading = float(singular_values[0])
    if not math.isfinite(leading) or leading <= 0.0:
        raise ValueError("training matrix has no centered variation")
    tolerance = max(training.shape) * np.finfo(np.float64).eps * leading
    numerical_rank = int(
        np.count_nonzero(singular_values[:maximum_empirical_rank] > tolerance)
    )
    total_variance = float(
        np.sum(np.square(singular_values[:maximum_empirical_rank]))
    )
    if not math.isfinite(total_variance) or total_variance <= 0.0:
        raise ValueError("training matrix has no finite variance")

    candidates = []
    for dimensions in candidate_dimensions(maximum_empirical_rank, numerical_rank):
        supported = dimensions <= numerical_rank
        candidate = {
            "dimensions": dimensions,
            "observations_per_dimension": training.shape[0] / dimensions,
            "empirical_rank_fraction": dimensions / maximum_empirical_rank,
            "residual_training_degrees_of_freedom": (
                training.shape[0] - dimensions - 1
            ),
            "empirical_rank_saturated": dimensions == maximum_empirical_rank,
            "supported_by_training_variation": supported,
            "training_explained_variance_fraction": None,
            "training_structure": None,
            "held_out_structure": None,
        }
        if supported:
            basis = right_vectors[:dimensions]
            training_reconstructed = reconstruct(training, mean, basis)
            held_out_reconstructed = reconstruct(held_out, mean, basis)
            explained_variance = float(
                np.sum(np.square(singular_values[:dimensions])) / total_variance
            )
            candidate.update(
                {
                    "training_explained_variance_fraction": min(
                        1.0, max(0.0, explained_variance)
                    ),
                    "training_structure": structure_summary(
                        training, training_reconstructed
                    ),
                    "held_out_structure": structure_summary(
                        held_out, held_out_reconstructed
                    ),
                }
            )
        candidates.append(candidate)

    return {
        "training_observations": int(training.shape[0]),
        "held_out_observations": int(held_out.shape[0]),
        "features_per_observation": int(training.shape[1]),
        "maximum_empirical_rank": maximum_empirical_rank,
        "numerical_rank": numerical_rank,
        "numerical_rank_tolerance": tolerance,
        "singular_values": [
            float(value) for value in singular_values[:maximum_empirical_rank]
        ],
        "candidates": candidates,
    }


def analyze(
    training_report: dict[str, Any],
    training_previews: Path,
    held_out_report: dict[str, Any],
    held_out_previews: Path,
) -> dict[str, Any]:
    provenance = BASE.report_provenance(training_report)
    BASE.require_same_provenance(provenance, BASE.report_provenance(held_out_report))
    training_originals = authenticated_originals(training_report, "training")
    held_out_originals = authenticated_originals(held_out_report, "held_out")
    require_disjoint_populations(training_originals, held_out_originals)
    training = original_token_matrix(
        training_originals, training_previews, "training"
    )
    held_out = original_token_matrix(
        held_out_originals, held_out_previews, "held_out"
    )
    require_disjoint_suffix_pcm(training, held_out)
    profile = dimension_profile(training.matrix, held_out.matrix)
    profile.update(
        {
            "training_raw_observations": training.raw_observations,
            "training_duplicate_observations": training.duplicate_observations,
            "held_out_raw_observations": held_out.raw_observations,
            "held_out_duplicate_observations": held_out.duplicate_observations,
        }
    )
    return {
        "schema_version": 1,
        "method": "macro_prior_waveform_dimension_profile_v1",
        "numpy_version": np.__version__,
        "matched_provenance": provenance,
        "source_control": "original",
        "observation_unit": "one channel of one 1024-frame suffix token",
        "profile": profile,
        "input_trust": (
            "The caller must authenticate both evaluator reports externally. This profile "
            "checks required grid and provenance fields for cross-report consistency, then "
            "verifies the consumed original-control WAV digests."
        ),
        "decision_scope": (
            "Report-only empirical dimension support and held-out structure preservation. "
            "This profile does not determine discrete token cardinality, establish perceptual "
            "quality, change the ordered gate, or authorize promotion."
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
            f"dimension profile requires numpy 1.26.2, got {np.__version__}"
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
