#!/usr/bin/env python3
"""Report bounded causal predictability of authenticated continuous latents."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import stat
from enum import Enum
from pathlib import Path, PurePosixPath
from typing import Any, NamedTuple

import numpy as np

SCHEMA_VERSION = 1
METHOD = "latent_bounded_history_profile_v1"
HISTORY_FRAMES = (1, 2, 4, 8, 16, 32)
MAX_HISTORY_FRAMES = HISTORY_FRAMES[-1]
RIDGE_RELATIVE_PENALTY = 1e-3
NORMALIZATION_FLOOR = 1e-6
MAX_MANIFEST_BYTES = 1 << 20
MAX_SIDECAR_BYTES = 64 << 20
MAX_SEQUENCES = 4_096
MAX_VALUES = 16 << 20
MAX_REGRESSION_FEATURES = 2_048
MAX_HISTORY_MATRIX_ELEMENTS = 8 << 20
IDENTIFIER = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,127}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")


class Population(str, Enum):
    TRAINING = "training"
    HELD_OUT = "held_out"


class LatentClock(NamedTuple):
    sample_rate: int
    stride: int


class LatentSequence(NamedTuple):
    sequence_id: str
    source_id: str
    session_id: str
    population: Population
    values: np.ndarray
    content_sha256: str


class LatentDataset(NamedTuple):
    codec_artifact_sha256: str
    codec_evidence_sha256: str
    manifest_sha256: str
    clock: LatentClock
    latent_dim: int
    frames_per_sequence: int
    sequences: tuple[LatentSequence, ...]


class Normalization(NamedTuple):
    mean: np.ndarray
    scale: np.ndarray
    inactive_dimensions: int
    sha256: str


def checked_identifier(value: Any, label: str) -> str:
    if not isinstance(value, str) or IDENTIFIER.fullmatch(value) is None:
        raise ValueError(f"{label} must match {IDENTIFIER.pattern}")
    return value


def checked_sha256(value: Any, label: str) -> str:
    if not isinstance(value, str) or SHA256.fullmatch(value) is None:
        raise ValueError(f"{label} must be a lowercase SHA-256 digest")
    return value


def strict_json(data: bytes, label: str) -> Any:
    def object_from_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"{label} contains duplicate JSON field {key!r}")
            result[key] = value
        return result

    def reject_constant(value: str) -> None:
        raise ValueError(f"{label} contains non-finite JSON number {value}")

    try:
        return json.loads(
            data,
            object_pairs_hook=object_from_pairs,
            parse_constant=reject_constant,
        )
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ValueError(f"{label} is not valid JSON") from error


def read_bounded_descriptor(
    descriptor: int, maximum: int, label: str
) -> tuple[bytes, os.stat_result]:
    with os.fdopen(descriptor, "rb") as file:
        before = os.fstat(file.fileno())
        if not stat.S_ISREG(before.st_mode):
            raise ValueError(f"{label} must be a regular file")
        if before.st_nlink != 1:
            raise ValueError(f"{label} must not be hard-linked")
        if before.st_size > maximum:
            raise ValueError(f"{label} exceeds the {maximum}-byte limit")
        data = file.read(maximum + 1)
        after = os.fstat(file.fileno())
    identity = lambda value: (
        value.st_dev,
        value.st_ino,
        value.st_size,
        value.st_mtime_ns,
    )
    if len(data) > maximum:
        raise ValueError(f"{label} exceeds the {maximum}-byte limit")
    if identity(before) != identity(after) or len(data) != before.st_size:
        raise ValueError(f"{label} changed while being read")
    return data, after


def no_follow_flags(*, directory: bool = False) -> int:
    no_follow = getattr(os, "O_NOFOLLOW", None)
    if no_follow is None:
        raise ValueError("latent history profile requires OS no-follow support")
    flags = os.O_RDONLY | no_follow | getattr(os, "O_CLOEXEC", 0)
    if directory:
        open_directory = getattr(os, "O_DIRECTORY", None)
        if open_directory is None:
            raise ValueError("latent history profile requires directory-open support")
        flags |= open_directory
    return flags


def bounded_bytes(path: Path, maximum: int, label: str) -> tuple[bytes, os.stat_result]:
    try:
        descriptor = os.open(path, no_follow_flags())
    except OSError as error:
        raise ValueError(f"{label} cannot be opened as a non-symlink file") from error
    return read_bounded_descriptor(descriptor, maximum, label)


def sidecar_components(relative: Any) -> tuple[str, ...]:
    if not isinstance(relative, str) or not relative or "\\" in relative:
        raise ValueError("latent path must be a non-empty POSIX relative path")
    candidate = PurePosixPath(relative)
    if (
        candidate.is_absolute()
        or candidate.as_posix() != relative
        or any(part in ("", ".", "..") for part in candidate.parts)
    ):
        raise ValueError("latent path must be normalized and relative")
    return candidate.parts


def bounded_sidecar_bytes(
    root_descriptor: int,
    relative: Any,
    maximum: int,
    label: str,
) -> tuple[bytes, os.stat_result]:
    if os.open not in os.supports_dir_fd:
        raise ValueError("latent history profile requires anchored-open support")
    components = sidecar_components(relative)
    directory = os.dup(root_descriptor)
    try:
        for component in components[:-1]:
            try:
                child = os.open(
                    component,
                    no_follow_flags(directory=True),
                    dir_fd=directory,
                )
            except OSError as error:
                raise ValueError(
                    "latent path must traverse only declared-root directories"
                ) from error
            os.close(directory)
            directory = child
        try:
            descriptor = os.open(
                components[-1], no_follow_flags(), dir_fd=directory
            )
        except OSError as error:
            raise ValueError(
                f"{label} cannot be opened as a root-contained non-symlink file"
            ) from error
    finally:
        os.close(directory)
    return read_bounded_descriptor(descriptor, maximum, label)


def sidecar_payload(data: bytes, label: str) -> tuple[np.ndarray, LatentClock]:
    outer = strict_json(data, label)
    if not isinstance(outer, dict) or set(outer) != {"continuous"}:
        raise ValueError(f"{label} must contain exactly one continuous latent")
    latent = outer["continuous"]
    if not isinstance(latent, dict) or set(latent) != {"repr", "time_base"}:
        raise ValueError(f"{label} continuous payload has an invalid schema")
    representation = latent["repr"]
    clock = latent["time_base"]
    if not isinstance(representation, dict) or set(representation) != {
        "shape",
        "values",
    }:
        raise ValueError(f"{label} representation has an invalid schema")
    if not isinstance(clock, dict) or set(clock) != {"rate", "stride"}:
        raise ValueError(f"{label} time base has an invalid schema")
    shape = representation["shape"]
    if (
        not isinstance(shape, list)
        or len(shape) != 2
        or any(type(value) is not int or value <= 0 for value in shape)
    ):
        raise ValueError(f"{label} shape must be positive [frames, latent_dim]")
    sample_rate = clock["rate"]
    stride = clock["stride"]
    if (
        type(sample_rate) is not int
        or sample_rate <= 0
        or type(stride) is not int
        or stride <= 0
    ):
        raise ValueError(f"{label} time base must contain positive integers")
    raw_values = representation["values"]
    expected = shape[0] * shape[1]
    if expected > MAX_VALUES:
        raise ValueError(f"{label} exceeds the {MAX_VALUES}-value limit")
    if (
        not isinstance(raw_values, list)
        or len(raw_values) != expected
        or any(type(value) not in (int, float) for value in raw_values)
    ):
        raise ValueError(f"{label} values do not match its finite declared shape")
    try:
        with np.errstate(over="ignore", invalid="ignore"):
            values = np.asarray(raw_values, dtype=np.float32)
    except (OverflowError, TypeError, ValueError) as error:
        raise ValueError(
            f"{label} values do not match its finite declared shape"
        ) from error
    if not np.isfinite(values).all():
        raise ValueError(f"{label} values do not match its finite declared shape")
    return values.reshape(shape).astype(np.float64), LatentClock(sample_rate, stride)


def latent_content_sha256(values: np.ndarray, clock: LatentClock) -> str:
    digest = hashlib.sha256()
    digest.update(np.asarray(values.shape, dtype="<u8").tobytes())
    digest.update(np.asarray(clock, dtype="<u8").tobytes())
    digest.update(values.astype("<f4", copy=False).tobytes())
    return digest.hexdigest()


def load_dataset(manifest_path: Path, latent_root: Path) -> LatentDataset:
    manifest_path = manifest_path.absolute()
    manifest_bytes, _ = bounded_bytes(manifest_path, MAX_MANIFEST_BYTES, "manifest")
    manifest = strict_json(manifest_bytes, "manifest")
    required = {
        "schema_version",
        "codec_artifact_sha256",
        "codec_evidence_sha256",
        "sequences",
    }
    if not isinstance(manifest, dict) or set(manifest) != required:
        raise ValueError("manifest has an invalid schema")
    if manifest["schema_version"] != SCHEMA_VERSION:
        raise ValueError(f"manifest schema_version must be {SCHEMA_VERSION}")
    codec = checked_sha256(manifest["codec_artifact_sha256"], "codec artifact")
    evidence = checked_sha256(manifest["codec_evidence_sha256"], "codec evidence")
    records = manifest["sequences"]
    if not isinstance(records, list) or not (4 <= len(records) <= MAX_SEQUENCES):
        raise ValueError(f"manifest needs 4..={MAX_SEQUENCES} sequences")

    sequences = []
    seen_ids = set()
    seen_contents = set()
    reference_shape = None
    reference_clock = None
    total_values = 0
    try:
        root_descriptor = os.open(latent_root, no_follow_flags(directory=True))
    except OSError as error:
        raise ValueError("latent root must be a non-symlink directory") from error
    try:
        for index, record in enumerate(records):
            label = f"sequence[{index}]"
            fields = {"id", "source", "session", "population", "path", "sha256"}
            if not isinstance(record, dict) or set(record) != fields:
                raise ValueError(f"{label} has an invalid schema")
            sequence_id = checked_identifier(record["id"], f"{label}.id")
            source_id = checked_identifier(record["source"], f"{label}.source")
            session_id = checked_identifier(record["session"], f"{label}.session")
            if sequence_id in seen_ids:
                raise ValueError(f"duplicate sequence id: {sequence_id}")
            seen_ids.add(sequence_id)
            try:
                population = Population(record["population"])
            except (TypeError, ValueError) as error:
                raise ValueError(
                    f"{label}.population is not in the closed vocabulary"
                ) from error
            sidecar, _ = bounded_sidecar_bytes(
                root_descriptor, record["path"], MAX_SIDECAR_BYTES, label
            )
            expected_digest = checked_sha256(record["sha256"], f"{label}.sha256")
            if hashlib.sha256(sidecar).hexdigest() != expected_digest:
                raise ValueError(f"{label} SHA-256 mismatch")
            values, clock = sidecar_payload(sidecar, label)
            shape = values.shape
            if reference_shape is None:
                reference_shape = shape
                reference_clock = clock
            elif shape != reference_shape or clock != reference_clock:
                raise ValueError("all latent sequences must share shape and time base")
            content_digest = latent_content_sha256(values, clock)
            if content_digest in seen_contents:
                raise ValueError("latent content is reused within or across populations")
            seen_contents.add(content_digest)
            total_values += values.size
            if total_values > MAX_VALUES:
                raise ValueError(f"latent population exceeds {MAX_VALUES} values")
            sequences.append(
                LatentSequence(
                    sequence_id,
                    source_id,
                    session_id,
                    population,
                    values,
                    content_digest,
                )
            )
    finally:
        os.close(root_descriptor)

    assert reference_shape is not None and reference_clock is not None
    if reference_shape[0] <= MAX_HISTORY_FRAMES:
        raise ValueError(f"latent sequences need more than {MAX_HISTORY_FRAMES} frames")
    if reference_shape[1] * MAX_HISTORY_FRAMES > MAX_REGRESSION_FEATURES:
        raise ValueError(
            f"history feature width exceeds {MAX_REGRESSION_FEATURES} values"
        )
    validate_split(tuple(sequences))
    return LatentDataset(
        codec,
        evidence,
        hashlib.sha256(manifest_bytes).hexdigest(),
        reference_clock,
        reference_shape[1],
        reference_shape[0],
        tuple(sequences),
    )


def validate_split(sequences: tuple[LatentSequence, ...]) -> None:
    training = [value for value in sequences if value.population is Population.TRAINING]
    held_out = [value for value in sequences if value.population is Population.HELD_OUT]
    if len(training) < 2 or len(held_out) < 2:
        raise ValueError("both populations need at least two sequences")
    training_sessions = {value.session_id for value in training}
    held_out_sessions = {value.session_id for value in held_out}
    if training_sessions & held_out_sessions:
        raise ValueError("training and held-out sessions must be disjoint")
    held_sources: dict[str, int] = {}
    for sequence in held_out:
        held_sources[sequence.source_id] = held_sources.get(sequence.source_id, 0) + 1
    if any(count < 2 for count in held_sources.values()):
        raise ValueError("each held-out source needs at least two sequences")


def fit_normalization(training: tuple[LatentSequence, ...]) -> Normalization:
    values = np.concatenate([sequence.values for sequence in training], axis=0)
    mean = np.mean(values, axis=0)
    observed_std = np.std(values, axis=0)
    if not np.isfinite(mean).all() or not np.isfinite(observed_std).all():
        raise ValueError("training normalization is non-finite")
    inactive = observed_std < NORMALIZATION_FLOOR
    scale = np.maximum(observed_std, NORMALIZATION_FLOOR)
    digest = hashlib.sha256()
    digest.update(mean.astype("<f8", copy=False).tobytes())
    digest.update(scale.astype("<f8", copy=False).tobytes())
    return Normalization(
        mean, scale, int(np.count_nonzero(inactive)), digest.hexdigest()
    )


def standardized(
    sequences: tuple[LatentSequence, ...], normalization: Normalization
) -> tuple[np.ndarray, ...]:
    return tuple(
        (sequence.values - normalization.mean) / normalization.scale
        for sequence in sequences
    )


def shuffled_sequence_indices(sequences: tuple[LatentSequence, ...]) -> np.ndarray:
    result = np.empty(len(sequences), dtype=np.int64)
    sources = sorted({sequence.source_id for sequence in sequences})
    for source in sources:
        indices = np.asarray(
            [
                index
                for index, value in enumerate(sequences)
                if value.source_id == source
            ],
            dtype=np.int64,
        )
        if indices.size < 2:
            raise ValueError("source-preserving shuffle needs two held-out sequences")
        result[indices] = np.roll(indices, 1)
    return result


def history_matrix(values: np.ndarray, history: int) -> np.ndarray:
    if history not in HISTORY_FRAMES:
        raise ValueError(f"history must be one of {HISTORY_FRAMES}")
    return np.stack(
        [
            values[index - history : index].reshape(-1)
            for index in range(MAX_HISTORY_FRAMES, values.shape[0])
        ]
    )


def check_history_work(
    sequences: tuple[np.ndarray, ...], history: int, label: str
) -> None:
    observations = sum(value.shape[0] - MAX_HISTORY_FRAMES for value in sequences)
    features = history * sequences[0].shape[1]
    elements = observations * features
    if elements > MAX_HISTORY_MATRIX_ELEMENTS:
        raise ValueError(
            f"{label} history matrix exceeds {MAX_HISTORY_MATRIX_ELEMENTS} elements"
        )


def fit_ridge(inputs: np.ndarray, targets: np.ndarray) -> tuple[np.ndarray, float]:
    if inputs.ndim != 2 or targets.ndim != 2 or inputs.shape[0] != targets.shape[0]:
        raise ValueError("ridge operands require matching observation counts")
    if inputs.shape[1] > MAX_REGRESSION_FEATURES:
        raise ValueError("ridge feature width exceeds the resource bound")
    gram = inputs.T @ inputs
    penalty = RIDGE_RELATIVE_PENALTY * float(np.trace(gram)) / inputs.shape[1]
    if not math.isfinite(penalty) or penalty <= 0.0:
        raise ValueError("ridge inputs have no finite energy")
    try:
        weights = np.linalg.solve(
            gram + penalty * np.eye(inputs.shape[1], dtype=np.float64),
            inputs.T @ targets,
        )
    except np.linalg.LinAlgError as error:
        raise ValueError("ridge system is not solvable") from error
    if not np.isfinite(weights).all():
        raise ValueError("ridge weights are non-finite")
    return weights, penalty


def quantiles(values: np.ndarray) -> dict[str, float]:
    if values.ndim != 1 or values.size == 0 or not np.isfinite(values).all():
        raise ValueError("quantiles require a finite non-empty vector")
    return {
        "minimum": float(np.min(values)),
        "p25": float(np.quantile(values, 0.25)),
        "median": float(np.median(values)),
        "p75": float(np.quantile(values, 0.75)),
        "maximum": float(np.max(values)),
    }


def mse_by_sequence(
    targets: tuple[np.ndarray, ...], predictions: tuple[np.ndarray, ...]
) -> np.ndarray:
    if len(targets) != len(predictions):
        raise ValueError("prediction sequence count mismatch")
    return np.asarray(
        [
            float(np.mean(np.square(target - prediction)))
            for target, prediction in zip(targets, predictions)
        ],
        dtype=np.float64,
    )


def relative_advantage(candidate: np.ndarray, reference: np.ndarray) -> float | None:
    denominator = float(np.mean(reference))
    if denominator <= np.finfo(np.float64).eps:
        return None
    return 1.0 - float(np.mean(candidate)) / denominator


def source_advantages(
    held_out: tuple[LatentSequence, ...], candidate: np.ndarray, reference: np.ndarray
) -> dict[str, float | None]:
    result = {}
    for source in sorted({sequence.source_id for sequence in held_out}):
        indices = np.asarray(
            [
                index
                for index, value in enumerate(held_out)
                if value.source_id == source
            ],
            dtype=np.int64,
        )
        result[source] = relative_advantage(candidate[indices], reference[indices])
    return result


def innovation_summary(residuals: tuple[np.ndarray, ...]) -> dict[str, Any]:
    rms = np.asarray([np.sqrt(np.mean(np.square(value))) for value in residuals])
    roughness = []
    undefined = 0
    for value, scale in zip(residuals, rms):
        if scale <= np.finfo(np.float64).eps:
            undefined += 1
        else:
            roughness.append(
                float(np.sqrt(np.mean(np.square(np.diff(value, axis=0)))) / scale)
            )
    coordinates = np.concatenate(residuals, axis=0)
    coordinate_variance = np.var(coordinates, axis=0)
    return {
        "sequence_standardized_rms": quantiles(rms),
        "coordinate_variance": quantiles(coordinate_variance),
        "roughness_undefined_sequences": undefined,
        "lag1_difference_rms_relative_to_rms": (
            quantiles(np.asarray(roughness)) if roughness else None
        ),
    }


def history_profile(
    history: int,
    training_values: tuple[np.ndarray, ...],
    held_values: tuple[np.ndarray, ...],
    held_out: tuple[LatentSequence, ...],
) -> tuple[dict[str, Any], np.ndarray]:
    check_history_work(training_values, history, "training")
    check_history_work(held_values, history, "held-out")
    train_inputs = np.concatenate(
        [history_matrix(value, history) for value in training_values]
    )
    train_targets = np.concatenate(
        [value[MAX_HISTORY_FRAMES:] for value in training_values]
    )
    weights, penalty = fit_ridge(train_inputs, train_targets)
    true_inputs = tuple(history_matrix(value, history) for value in held_values)
    shuffled = shuffled_sequence_indices(held_out)
    shuffled_inputs = tuple(
        history_matrix(held_values[index], history) for index in shuffled
    )
    targets = tuple(value[MAX_HISTORY_FRAMES:] for value in held_values)
    true_predictions = tuple(value @ weights for value in true_inputs)
    shuffled_predictions = tuple(value @ weights for value in shuffled_inputs)
    mean_predictions = tuple(np.zeros_like(value) for value in targets)
    previous_predictions = tuple(
        value[MAX_HISTORY_FRAMES - 1 : -1] for value in held_values
    )
    errors = {
        "training_mean": mse_by_sequence(targets, mean_predictions),
        "previous_frame": mse_by_sequence(targets, previous_predictions),
        "ridge_true_prefix": mse_by_sequence(targets, true_predictions),
        "ridge_source_shuffled_prefix": mse_by_sequence(targets, shuffled_predictions),
    }
    residuals = tuple(
        target - prediction for target, prediction in zip(targets, true_predictions)
    )
    true_error = errors["ridge_true_prefix"]
    shuffled_error = errors["ridge_source_shuffled_prefix"]
    report = {
        "history_frames": history,
        "lookahead_frames": 0,
        "regression_features": int(train_inputs.shape[1]),
        "training_observations": int(train_inputs.shape[0]),
        "held_out_observations": int(sum(value.shape[0] for value in targets)),
        "ridge_relative_penalty": RIDGE_RELATIVE_PENALTY,
        "ridge_effective_penalty": penalty,
        "standardized_mse": {name: quantiles(value) for name, value in errors.items()},
        "true_prefix_advantage_over_training_mean": relative_advantage(
            true_error, errors["training_mean"]
        ),
        "true_prefix_advantage_over_shuffled_prefix": relative_advantage(
            true_error, shuffled_error
        ),
        "source_true_prefix_advantage_over_shuffled_prefix": source_advantages(
            held_out, true_error, shuffled_error
        ),
        "unexplained_latent_innovation": innovation_summary(residuals),
    }
    return report, true_error


def analyze(dataset: LatentDataset) -> dict[str, Any]:
    training = tuple(
        value for value in dataset.sequences if value.population is Population.TRAINING
    )
    held_out = tuple(
        value for value in dataset.sequences if value.population is Population.HELD_OUT
    )
    normalization = fit_normalization(training)
    training_values = standardized(training, normalization)
    held_values = standardized(held_out, normalization)
    profiles = []
    one_frame_error = None
    for history in HISTORY_FRAMES:
        profile, true_error = history_profile(
            history, training_values, held_values, held_out
        )
        if one_frame_error is None:
            one_frame_error = true_error
            profile["true_prefix_advantage_over_one_frame_history"] = None
            profile["source_true_prefix_advantage_over_one_frame_history"] = None
        else:
            profile["true_prefix_advantage_over_one_frame_history"] = (
                relative_advantage(true_error, one_frame_error)
            )
            profile["source_true_prefix_advantage_over_one_frame_history"] = (
                source_advantages(held_out, true_error, one_frame_error)
            )
        profiles.append(profile)
    return {
        "schema_version": SCHEMA_VERSION,
        "method": METHOD,
        "numpy_version": np.__version__,
        "manifest_sha256": dataset.manifest_sha256,
        "codec_artifact_sha256": dataset.codec_artifact_sha256,
        "codec_evidence_sha256": dataset.codec_evidence_sha256,
        "latent_shape": {
            "frames_per_sequence": dataset.frames_per_sequence,
            "latent_dim": dataset.latent_dim,
        },
        "time_base": {
            "sample_rate": dataset.clock.sample_rate,
            "stride": dataset.clock.stride,
        },
        "history_frames": list(HISTORY_FRAMES),
        "training_sequences": len(training),
        "held_out_sequences": len(held_out),
        "normalization": {
            "fit_population": Population.TRAINING.value,
            "scale_floor": NORMALIZATION_FLOOR,
            "inactive_dimensions": normalization.inactive_dimensions,
            "sha256": normalization.sha256,
        },
        "profiles": profiles,
        "evidence_floor": {
            "codec_ready_gate": (
                "The authenticated codec evidence must independently establish the "
                "reconstruction, spectral, responsiveness, stability, and stream-equivalence gates."
            ),
            "bounded_history": (
                "Before a learned prior arm, at least one history above one frame must have "
                "strictly positive true-prefix advantage over both the one-frame history and "
                "the source-preserving shuffled prefix overall and for every held-out source."
            ),
        },
        "input_trust": (
            "The caller authenticates the manifest, codec artifact, and codec evidence report. "
            "This profile verifies sidecar digests, canonical latent content, common shape and "
            "clock, and session-disjoint populations, then records the consumed manifest digest."
        ),
        "decision_scope": (
            "Report-only bounded-history floor over continuous latents. It selects no block "
            "size or model, changes no codec gate, and authorizes no training or promotion."
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--latent-root", required=True, type=Path)
    args = parser.parse_args()
    if np.__version__ != "1.26.2":
        raise ValueError(
            f"latent history profile requires numpy 1.26.2, got {np.__version__}"
        )
    report = analyze(load_dataset(args.manifest, args.latent_root))
    json.dump(report, fp=__import__("sys").stdout, indent=2, sort_keys=True)
    print()


if __name__ == "__main__":
    main()
