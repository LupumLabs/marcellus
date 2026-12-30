#!/usr/bin/env python3
"""Blind, report-only triage for bounded listening-package clips."""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import io
import json
import math
import os
import re
import stat
import wave
from collections import Counter, defaultdict
from pathlib import Path, PurePosixPath
from typing import Any, NamedTuple

import numpy as np


def load_sibling(name: str, filename: str):
    path = Path(__file__).with_name(filename)
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load clip-triage dependency: {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


BASE = load_sibling("cap64_triage_base", "diagnose_regression.py")
SPECTRAL = load_sibling("cap64_triage_spectral", "waveform_spectral.py")
TEMPORAL = load_sibling("cap64_triage_temporal", "temporal_profile.py")
MODULATION = load_sibling("cap64_triage_modulation", "waveform_modulation.py")

if (
    BASE.SAMPLE_RATE != SPECTRAL.SAMPLE_RATE
    or BASE.CHANNELS != SPECTRAL.CHANNELS
    or SPECTRAL.SUFFIX_FRAMES != BASE.TARGET_TOKENS * BASE.TOKEN_FRAMES
    or TEMPORAL.SILENCE_RMS != SPECTRAL.SILENCE_RMS
    or MODULATION.SUFFIX_FRAMES != SPECTRAL.SUFFIX_FRAMES
):
    raise RuntimeError("clip-triage diagnostic contracts differ")

METHOD = "blinded_clip_novelty_triage_v1"
SCHEMA_VERSION = 1
MAX_JSON_BYTES = 256 * 1024
MAX_WAV_BYTES = 4 * 1024 * 1024
MAX_WAV_FRAMES = 10 * BASE.SAMPLE_RATE
MAX_TRIALS = 256
MAX_REFERENCES = 64
SHA256 = re.compile(r"sha256:[0-9a-f]{64}")

# These thresholds identify obvious failure controls. They do not qualify quality.
RELATIVE_LEVEL_COLLAPSE_MAXIMUM = 0.30
COPY_CORRELATION_MINIMUM = 0.95
COPY_RESIDUAL_MAXIMUM = 0.25
COPY_LEVEL_MINIMUM = 0.50
COPY_LEVEL_MAXIMUM = 2.00
MISMATCH_RESIDUAL_MINIMUM = 0.90
NOISE_RESIDUAL_MINIMUM = 0.95
NOISE_FLATNESS_RATIO_MINIMUM = 20.0
NOISE_STEREO_COHERENCE_MAXIMUM = 0.10
STRUCTURED_COHERENCE_MINIMUM = 0.10
STRUCTURED_RECURRENCE_MINIMUM = 0.20
STRUCTURED_DIAGONAL_MINIMUM = 3
STRUCTURED_FLUX_MAXIMUM = 0.20
STRUCTURED_SHAPE_COSINE_MINIMUM = 0.80
MINIMUM_STRUCTURE_INDICATORS = 2


class TriageError(ValueError):
    """The public package or its audio violates the bounded triage contract."""


class Trial(NamedTuple):
    trial_id: str
    candidate: PurePosixPath
    reference: PurePosixPath
    suffix_start_frame: int


class PackageStudy(NamedTuple):
    study_id: str
    preparation_id: str
    trials: tuple[Trial, ...]


class PairedMetrics(NamedTuple):
    level_ratio: float
    centered_correlation: float | None
    scale_adjusted_residual_ratio: float | None
    fitted_reference_gain: float | None
    normalized_error: float | None
    spectral_shape_cosine: float | None
    spectral_shape_l1_distance: float | None


def bounded_json(path: Path, kind: str) -> tuple[dict[str, Any], bytes]:
    data = bounded_file(path, MAX_JSON_BYTES, kind)
    try:
        value = json.loads(data)
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise TriageError(f"{kind} is not valid JSON") from error
    if not isinstance(value, dict):
        raise TriageError(f"{kind} root must be an object")
    return value, data


def bounded_file(path: Path, maximum: int, kind: str) -> bytes:
    flags = os.O_RDONLY | getattr(os, "O_CLOEXEC", 0) | getattr(os, "O_NOFOLLOW", 0)
    try:
        descriptor = os.open(path, flags)
    except OSError as error:
        raise TriageError(f"{kind} must be a readable regular file") from error
    try:
        before = os.fstat(descriptor)
        if (
            not stat.S_ISREG(before.st_mode)
            or before.st_nlink != 1
            or before.st_size > maximum
        ):
            raise TriageError(f"{kind} violates its regular-file bound")
        chunks = []
        remaining = maximum + 1
        while remaining:
            chunk = os.read(descriptor, min(remaining, 64 * 1024))
            if not chunk:
                break
            chunks.append(chunk)
            remaining -= len(chunk)
        data = b"".join(chunks)
        after = os.fstat(descriptor)
        before_identity = (
            before.st_dev,
            before.st_ino,
            before.st_size,
            before.st_mtime_ns,
            before.st_ctime_ns,
        )
        after_identity = (
            after.st_dev,
            after.st_ino,
            after.st_size,
            after.st_mtime_ns,
            after.st_ctime_ns,
        )
        if len(data) > maximum or len(data) != before.st_size:
            raise TriageError(f"{kind} exceeds its byte bound")
        if before_identity != after_identity:
            raise TriageError(f"{kind} changed while being read")
        return data
    finally:
        os.close(descriptor)


def required_digest(value: Any, field: str) -> str:
    if not isinstance(value, str) or SHA256.fullmatch(value) is None:
        raise TriageError(f"{field} must be a canonical SHA-256 digest")
    return value


def audio_path(value: Any, kind: str) -> PurePosixPath:
    if not isinstance(value, str):
        raise TriageError(f"{kind} path must be a string")
    path = PurePosixPath(value)
    if (
        path.is_absolute()
        or path.suffix != ".wav"
        or len(path.parts) != 2
        or path.parts[0] != "audio"
        or any(part in ("", ".", "..") for part in path.parts)
    ):
        raise TriageError(f"{kind} path must be a direct WAV child of audio")
    return path


def checked_study(
    package: Path, contract_path: Path
) -> tuple[PackageStudy, bytes, bytes]:
    if package.is_symlink() or not package.is_dir():
        raise TriageError("package must be a regular directory")
    contract, contract_data = bounded_json(contract_path, "preparation contract")
    study, study_data = bounded_json(package / "study.json", "public study")
    if contract.get("schema_version") != 1:
        raise TriageError("preparation contract schema is unsupported")
    study_id = required_digest(contract.get("study_id"), "contract study_id")
    preparation_id = required_digest(
        contract.get("preparation_id"), "contract preparation_id"
    )
    if (
        study.get("schema_version") != 1
        or study.get("phase") != "quality"
        or study.get("study_id") != study_id
        or study.get("preparation_id") != preparation_id
    ):
        raise TriageError("public study identity differs from its preparation contract")

    try:
        completed_value = (
            bounded_file(package / "completed", 256, "public package completion marker")
            .decode("ascii")
            .strip()
        )
    except UnicodeDecodeError as error:
        raise TriageError("public package completion marker is invalid") from error
    if completed_value != preparation_id:
        raise TriageError("public package completion marker differs from preparation")

    rows = study.get("quality_trials")
    if not isinstance(rows, list) or not 1 <= len(rows) <= MAX_TRIALS:
        raise TriageError("public study trial count is outside its bound")
    trials = []
    ids: set[str] = set()
    candidates: set[PurePosixPath] = set()
    references: set[PurePosixPath] = set()
    for index, row in enumerate(rows, start=1):
        if not isinstance(row, dict) or set(row) != {
            "trial_id",
            "candidate",
            "reference",
            "suffix_start_seconds",
        }:
            raise TriageError("public trial has an unexpected schema")
        trial_id = row["trial_id"]
        if not isinstance(trial_id, str) or trial_id != f"quality-{index:02}":
            raise TriageError("public trial identifiers are not canonical and ordered")
        candidate = audio_path(row["candidate"], "candidate")
        reference = audio_path(row["reference"], "reference")
        if (
            candidate.name != f"candidate-{index:02}.wav"
            or re.fullmatch(r"reference-[0-9a-f]{16}\.wav", reference.name) is None
        ):
            raise TriageError("public trial audio roles are not canonical")
        seconds = row["suffix_start_seconds"]
        if (
            type(seconds) not in (int, float)
            or not math.isfinite(seconds)
            or seconds < 0
        ):
            raise TriageError("suffix start must be a finite non-negative number")
        frame_value = float(seconds) * BASE.SAMPLE_RATE
        suffix_start_frame = round(frame_value)
        if not math.isclose(frame_value, suffix_start_frame, abs_tol=1e-8):
            raise TriageError("suffix start is not aligned to a sample frame")
        if trial_id in ids or candidate in candidates or candidate == reference:
            raise TriageError("public study trial identity is duplicated")
        ids.add(trial_id)
        candidates.add(candidate)
        references.add(reference)
        trials.append(Trial(trial_id, candidate, reference, suffix_start_frame))
    if len(references) > MAX_REFERENCES or candidates & references:
        raise TriageError("public study reference coverage is invalid")

    audio_root = package / "audio"
    if audio_root.is_symlink() or not audio_root.is_dir():
        raise TriageError("public audio directory is invalid")
    expected = {Path(*path.parts) for path in candidates | references}
    actual = set()
    for child in audio_root.iterdir():
        relative = Path("audio", child.name)
        if child.is_symlink() or not child.is_file():
            raise TriageError("public audio contains a non-regular entry")
        actual.add(relative)
    if actual != expected:
        raise TriageError("public audio coverage differs from the declared study")
    return (
        PackageStudy(study_id, preparation_id, tuple(trials)),
        study_data,
        contract_data,
    )


def checked_wav(package: Path, relative: PurePosixPath) -> tuple[np.ndarray, str]:
    root = package.resolve(strict=True)
    path = package / Path(*relative.parts)
    resolved = path.resolve(strict=True)
    if not resolved.is_relative_to(root):
        raise TriageError("public audio escapes its package")
    data = bounded_file(path, MAX_WAV_BYTES, "public audio")
    try:
        with wave.open(io.BytesIO(data), "rb") as source:
            parameters = source.getparams()
            if (
                parameters.nchannels != BASE.CHANNELS
                or parameters.sampwidth != 2
                or parameters.framerate != BASE.SAMPLE_RATE
                or not SPECTRAL.SUFFIX_FRAMES <= parameters.nframes <= MAX_WAV_FRAMES
                or parameters.comptype != "NONE"
            ):
                raise TriageError("public audio has an unsupported PCM contract")
            raw = source.readframes(parameters.nframes)
            if source.readframes(1):
                raise TriageError("public audio contains trailing frames")
    except (wave.Error, EOFError) as error:
        raise TriageError("public audio is not a valid WAV file") from error
    expected_bytes = parameters.nframes * BASE.CHANNELS * 2
    if len(raw) != expected_bytes:
        raise TriageError("public audio PCM extent is incomplete")
    samples = (
        np.frombuffer(raw, dtype="<i2")
        .reshape(parameters.nframes, BASE.CHANNELS)
        .astype(np.float64)
        / 32768.0
    )
    return samples, f"sha256:{hashlib.sha256(data).hexdigest()}"


def centered_rms(samples: np.ndarray) -> float:
    centered = samples - np.mean(samples, axis=0, keepdims=True)
    return math.sqrt(float(np.mean(np.square(centered))))


def spectral_shape(spectra) -> np.ndarray:
    power = np.mean(np.square(np.abs(spectra.values)), axis=1)
    mass = np.sum(power, axis=1, keepdims=True)
    normalized = np.zeros_like(power)
    np.divide(power, mass, out=normalized, where=mass > 0.0)
    return normalized


def paired_metrics(candidate: np.ndarray, reference: np.ndarray) -> PairedMetrics:
    candidate_rms = centered_rms(candidate)
    reference_rms = centered_rms(reference)
    level_ratio = candidate_rms / reference_rms if reference_rms > 0.0 else math.inf
    candidate_centered = candidate - np.mean(candidate, axis=0, keepdims=True)
    reference_centered = reference - np.mean(reference, axis=0, keepdims=True)
    candidate_energy = float(np.sum(np.square(candidate_centered)))
    reference_energy = float(np.sum(np.square(reference_centered)))
    if candidate_energy > 0.0 and reference_energy > 0.0:
        cross = float(np.sum(candidate_centered * reference_centered))
        correlation = cross / math.sqrt(candidate_energy * reference_energy)
        correlation = min(1.0, max(-1.0, correlation))
        gain = cross / reference_energy
        residual = (
            math.sqrt(
                float(
                    np.mean(np.square(candidate_centered - gain * reference_centered))
                )
            )
            / candidate_rms
        )
    else:
        correlation = None
        gain = None
        residual = None
    reference_raw_rms = math.sqrt(float(np.mean(np.square(reference))))
    normalized_error = (
        math.sqrt(float(np.mean(np.square(candidate - reference)))) / reference_raw_rms
        if reference_raw_rms > 0.0
        else None
    )
    candidate_shape = spectral_shape(SPECTRAL.checked_stft(candidate))
    reference_shape = spectral_shape(SPECTRAL.checked_stft(reference))
    norms = np.sqrt(
        np.sum(np.square(candidate_shape), axis=1)
        * np.sum(np.square(reference_shape), axis=1)
    )
    valid = norms > 0.0
    shape_cosine = (
        float(
            np.mean(
                np.sum(candidate_shape[valid] * reference_shape[valid], axis=1)
                / norms[valid]
            )
        )
        if np.any(valid)
        else None
    )
    shape_l1 = float(np.mean(np.sum(np.abs(candidate_shape - reference_shape), axis=1)))
    return PairedMetrics(
        level_ratio,
        correlation,
        residual,
        gain,
        normalized_error,
        shape_cosine,
        shape_l1,
    )


def finite_ratio(numerator: float, denominator: float) -> float | None:
    if denominator <= np.finfo(np.float64).tiny:
        return None
    value = numerator / denominator
    return value if math.isfinite(value) else None


def median_or_none(values: tuple[float, ...]) -> float | None:
    return float(np.median(values)) if values else None


def spectral_descriptor_report(
    descriptor: tuple[float, ...] | None,
) -> dict[str, Any] | None:
    if descriptor is None:
        return None
    features = [
        *(name + "_power_fraction" for name, _, _ in SPECTRAL.BANDS_HZ),
        "normalized_spectral_centroid",
        "spectral_flatness",
    ]
    per_channel = len(features)
    expected = 2 * BASE.CHANNELS * per_channel + BASE.CHANNELS
    if len(descriptor) != expected:
        raise TriageError("spectral population descriptor has the wrong extent")
    medians = descriptor[: BASE.CHANNELS * per_channel]
    interquartile_ranges = descriptor[
        BASE.CHANNELS * per_channel : 2 * BASE.CHANNELS * per_channel
    ]
    observable = descriptor[-BASE.CHANNELS :]
    return {
        "channels": [
            {
                "median": dict(
                    zip(
                        features,
                        medians[lane * per_channel : (lane + 1) * per_channel],
                    )
                ),
                "interquartile_range": dict(
                    zip(
                        features,
                        interquartile_ranges[
                            lane * per_channel : (lane + 1) * per_channel
                        ],
                    )
                ),
                "observable_frame_fraction": observable[lane],
            }
            for lane in range(BASE.CHANNELS)
        ]
    }


def waveform_metrics(samples: np.ndarray) -> dict[str, Any]:
    rms = centered_rms(samples)
    channel = []
    for lane in range(BASE.CHANNELS):
        try:
            channel.append(BASE.channel_metrics(samples[:, lane]))
        except BASE.DegenerateAudioError:
            channel.append(None)
    temporal_profiles = []
    degenerate_tokens = 0
    for lane in range(BASE.CHANNELS):
        profiles, degenerate = TEMPORAL.token_profiles(samples[:, lane])
        temporal_profiles.extend(profiles)
        degenerate_tokens += degenerate
    spectral = SPECTRAL.waveform_profile(samples)
    modulation = MODULATION.waveform_profile(samples)
    centered = samples - np.mean(samples, axis=0, keepdims=True)
    centered_peak = float(np.max(np.abs(centered)))
    valid_channels = [item for item in channel if item is not None]
    channel_summary = {
        name: (
            float(np.mean([item[name] for item in valid_channels]))
            if valid_channels
            else None
        )
        for name in (
            "zero_crossing_rate",
            "spectral_flatness",
            "spectral_entropy",
            "maximum_absolute_autocorrelation_lag_32_2048",
        )
    }
    return {
        "centered_rms": rms,
        "raw_rms": math.sqrt(float(np.mean(np.square(samples)))),
        "centered_crest_factor": centered_peak / rms if rms > 0.0 else None,
        "absolute_dc_offset": float(np.mean(np.abs(np.mean(samples, axis=0)))),
        "peak_absolute_amplitude": float(np.max(np.abs(samples))),
        "degenerate_token_channels": degenerate_tokens,
        "token_channels": len(temporal_profiles),
        **channel_summary,
        "median_spectral_flux": median_or_none(spectral.flux),
        "median_stereo_spectral_coherence": median_or_none(spectral.coherence),
        "spectral_kurtosis_excess_by_band": {
            name: {
                "median": median_or_none(spectral.kurtosis_by_band[name]),
                "undefined_bins": spectral.kurtosis_undefined_by_band[name],
            }
            for name, _, _ in SPECTRAL.BANDS_HZ
        },
        "recurrence": spectral.recurrence._asdict(),
        "modulation": {
            "undefined_input_channels": modulation.undefined_input_channels,
            "undefined_low_carrier_channels": modulation.undefined_low_carrier_channels,
            "static_envelope_channels": modulation.static_envelope_channels,
            "outside_supported_band_channels": modulation.outside_supported_band_channels,
            "median_depth": median_or_none(modulation.depth),
            "median_dominant_rate_hz": median_or_none(modulation.dominant_rate_hz),
        },
        "spectral_frame_structure": spectral_descriptor_report(
            spectral.population_descriptor
        ),
        "population_descriptor": spectral.population_descriptor,
    }


def classify(
    candidate: dict[str, Any], reference: dict[str, Any], paired: PairedMetrics
) -> dict[str, Any]:
    flatness_ratio = (
        finite_ratio(candidate["spectral_flatness"], reference["spectral_flatness"])
        if candidate["spectral_flatness"] is not None
        and reference["spectral_flatness"] is not None
        else None
    )
    crossing_ratio = (
        finite_ratio(candidate["zero_crossing_rate"], reference["zero_crossing_rate"])
        if candidate["zero_crossing_rate"] is not None
        and reference["zero_crossing_rate"] is not None
        else None
    )
    autocorrelation_ratio = (
        finite_ratio(
            candidate["maximum_absolute_autocorrelation_lag_32_2048"],
            reference["maximum_absolute_autocorrelation_lag_32_2048"],
        )
        if candidate["maximum_absolute_autocorrelation_lag_32_2048"] is not None
        and reference["maximum_absolute_autocorrelation_lag_32_2048"] is not None
        else None
    )
    classic_noise_signature = (
        flatness_ratio is not None
        and crossing_ratio is not None
        and autocorrelation_ratio is not None
        and flatness_ratio >= BASE.FLATNESS_RATIO_THRESHOLD
        and crossing_ratio >= BASE.ZERO_CROSSING_RATIO_THRESHOLD
        and autocorrelation_ratio <= BASE.AUTOCORRELATION_RATIO_THRESHOLD
    )
    effectively_silent = candidate["centered_rms"] <= SPECTRAL.SILENCE_RMS
    relative_level_collapse = (
        not effectively_silent
        and math.isfinite(paired.level_ratio)
        and paired.level_ratio <= RELATIVE_LEVEL_COLLAPSE_MAXIMUM
    )
    copy_like = (
        paired.centered_correlation is not None
        and paired.scale_adjusted_residual_ratio is not None
        and COPY_LEVEL_MINIMUM <= paired.level_ratio <= COPY_LEVEL_MAXIMUM
        and paired.centered_correlation >= COPY_CORRELATION_MINIMUM
        and paired.scale_adjusted_residual_ratio <= COPY_RESIDUAL_MAXIMUM
    )
    mismatch = (
        paired.scale_adjusted_residual_ratio is not None
        and paired.scale_adjusted_residual_ratio >= MISMATCH_RESIDUAL_MINIMUM
    )
    coherence = candidate["median_stereo_spectral_coherence"]
    noise_like = (
        not effectively_silent
        and not relative_level_collapse
        and not copy_like
        and paired.scale_adjusted_residual_ratio is not None
        and paired.scale_adjusted_residual_ratio >= NOISE_RESIDUAL_MINIMUM
        and flatness_ratio is not None
        and flatness_ratio >= NOISE_FLATNESS_RATIO_MINIMUM
        and (
            classic_noise_signature
            or (coherence is not None and coherence <= NOISE_STEREO_COHERENCE_MAXIMUM)
        )
    )
    recurrence = candidate["recurrence"]
    structure = []
    if coherence is not None and coherence >= STRUCTURED_COHERENCE_MINIMUM:
        structure.append("stereo_spectral_coherence")
    if (
        recurrence["determinism"] is not None
        and recurrence["determinism"] >= STRUCTURED_RECURRENCE_MINIMUM
    ):
        structure.append("spectral_recurrence")
    if (
        recurrence["maximum_diagonal_frames"] is not None
        and recurrence["maximum_diagonal_frames"] >= STRUCTURED_DIAGONAL_MINIMUM
    ):
        structure.append("recurrent_diagonal")
    if (
        candidate["median_spectral_flux"] is not None
        and candidate["median_spectral_flux"] <= STRUCTURED_FLUX_MAXIMUM
    ):
        structure.append("bounded_spectral_change")
    if (
        paired.spectral_shape_cosine is not None
        and paired.spectral_shape_cosine >= STRUCTURED_SHAPE_COSINE_MINIMUM
    ):
        structure.append("reference_related_spectral_shape")
    structured_mismatch = (
        mismatch
        and not effectively_silent
        and not relative_level_collapse
        and not copy_like
        and not noise_like
        and len(structure) >= MINIMUM_STRUCTURE_INDICATORS
    )
    uncertain_mismatch = (
        mismatch
        and not effectively_silent
        and not relative_level_collapse
        and not copy_like
        and not noise_like
        and not structured_mismatch
    )
    novelty_candidate = structured_mismatch
    if effectively_silent:
        primary = "silent_or_constant"
    elif relative_level_collapse:
        primary = "relative_level_collapse"
    elif copy_like:
        primary = "copy_like"
    elif noise_like:
        primary = "noise_like_mismatch"
    elif structured_mismatch:
        primary = "structured_mismatch"
    elif uncertain_mismatch:
        primary = "uncertain_mismatch"
    else:
        primary = "insufficient_evidence"
    return {
        "primary": primary,
        "attention_candidate": novelty_candidate or uncertain_mismatch,
        "flags": {
            "effectively_silent": effectively_silent,
            "relative_level_collapse": relative_level_collapse,
            "copy_like": copy_like,
            "noise_like_mismatch": noise_like,
            "structured_mismatch": structured_mismatch,
            "uncertain_mismatch": uncertain_mismatch,
            "novelty_candidate": novelty_candidate,
        },
        "structure_indicators": structure,
        "relative_noise_evidence": {
            "spectral_flatness_ratio": flatness_ratio,
            "zero_crossing_ratio": crossing_ratio,
            "bounded_lag_autocorrelation_ratio": autocorrelation_ratio,
            "classic_three_metric_signature": classic_noise_signature,
        },
    }


def outlier_scores(rows: list[dict[str, Any]]) -> dict[str, float | None]:
    grouped: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for row in rows:
        grouped[row["reference_sha256"]].append(row)
    scores: dict[str, float | None] = {}
    for group in grouped.values():
        descriptors = [
            row["candidate_metrics"]["population_descriptor"] for row in group
        ]
        if len(group) < 3 or any(value is None for value in descriptors):
            scores.update((row["trial_id"], None) for row in group)
            continue
        matrix = np.asarray(descriptors, dtype=np.float64)
        center = np.median(matrix, axis=0)
        centered = matrix - center
        scale = np.sqrt(np.mean(np.square(centered), axis=0))
        active = scale > SPECTRAL.RECURRENCE_SCALE_FLOOR
        if not np.any(active):
            scores.update((row["trial_id"], 0.0) for row in group)
            continue
        distances = np.sqrt(
            np.mean(np.square(centered[:, active] / scale[active]), axis=1)
        )
        if distances.shape != (len(group),):
            raise RuntimeError("anonymous outlier distance extent changed")
        scores.update(
            (row["trial_id"], float(value)) for row, value in zip(group, distances)
        )
    return scores


def policy_report() -> dict[str, Any]:
    return {
        "authority": "report_only_human_review_required",
        "obvious_failure_precedence": [
            "silent_or_constant",
            "relative_level_collapse",
            "copy_like",
            "noise_like_mismatch",
        ],
        "thresholds": {
            "relative_level_collapse_maximum": RELATIVE_LEVEL_COLLAPSE_MAXIMUM,
            "copy_correlation_minimum": COPY_CORRELATION_MINIMUM,
            "copy_residual_maximum": COPY_RESIDUAL_MAXIMUM,
            "copy_level_interval_inclusive": [COPY_LEVEL_MINIMUM, COPY_LEVEL_MAXIMUM],
            "mismatch_residual_minimum": MISMATCH_RESIDUAL_MINIMUM,
            "noise_residual_minimum": NOISE_RESIDUAL_MINIMUM,
            "noise_flatness_ratio_minimum": NOISE_FLATNESS_RATIO_MINIMUM,
            "noise_stereo_coherence_maximum": NOISE_STEREO_COHERENCE_MAXIMUM,
            "minimum_structure_indicators": MINIMUM_STRUCTURE_INDICATORS,
        },
        "attention_rule": (
            "retain every structured or uncertain mismatch after obvious-failure exclusions"
        ),
        "diagnostic_outlier_rule": (
            "retain up to three reference-local descriptor outliers per primary class"
        ),
        "limitations": [
            "novelty_candidate means inspect, not good or qualified",
            "anonymous outlier scores are relative only within one reference group",
            "waveform metrics do not establish semantic or perceptual quality",
            "the public contract cannot authenticate the private package manifest",
        ],
    }


def analyze(package: Path, contract_path: Path) -> dict[str, Any]:
    study, study_data, contract_data = checked_study(package, contract_path)
    loaded: dict[PurePosixPath, tuple[np.ndarray, str]] = {}
    for relative in {trial.candidate for trial in study.trials} | {
        trial.reference for trial in study.trials
    }:
        loaded[relative] = checked_wav(package, relative)
    references: dict[PurePosixPath, dict[str, Any]] = {}
    rows = []
    for trial in study.trials:
        candidate_full, candidate_sha = loaded[trial.candidate]
        reference_full, reference_sha = loaded[trial.reference]
        expected_end = trial.suffix_start_frame + SPECTRAL.SUFFIX_FRAMES
        if (
            candidate_full.shape != reference_full.shape
            or expected_end != candidate_full.shape[0]
        ):
            raise TriageError(
                "trial audio does not end after the declared suffix extent"
            )
        candidate = candidate_full[trial.suffix_start_frame : expected_end]
        reference = reference_full[trial.suffix_start_frame : expected_end]
        candidate_metrics = waveform_metrics(candidate)
        reference_metrics = references.get(trial.reference)
        if reference_metrics is None:
            reference_metrics = waveform_metrics(reference)
            if reference_metrics["centered_rms"] <= SPECTRAL.SILENCE_RMS:
                raise TriageError("paired reference is effectively silent")
            references[trial.reference] = reference_metrics
        paired = paired_metrics(candidate, reference)
        classification = classify(candidate_metrics, reference_metrics, paired)
        rows.append(
            {
                "trial_id": trial.trial_id,
                "candidate": trial.candidate.as_posix(),
                "candidate_sha256": candidate_sha,
                "reference": trial.reference.as_posix(),
                "reference_sha256": reference_sha,
                "suffix_start_frame": trial.suffix_start_frame,
                "candidate_metrics": candidate_metrics,
                "paired_metrics": paired._asdict(),
                "classification": classification,
            }
        )
    outliers = outlier_scores(rows)
    for row in rows:
        row["classification"]["anonymous_reference_group_outlier_score"] = outliers[
            row["trial_id"]
        ]
    counts = Counter(row["classification"]["primary"] for row in rows)
    attention = sorted(
        (
            {
                "trial_id": row["trial_id"],
                "candidate": row["candidate"],
                "primary": row["classification"]["primary"],
                "structure_indicators": row["classification"]["structure_indicators"],
                "anonymous_reference_group_outlier_score": row["classification"][
                    "anonymous_reference_group_outlier_score"
                ],
            }
            for row in rows
            if row["classification"]["attention_candidate"]
        ),
        key=lambda row: (
            -len(row["structure_indicators"]),
            -(row["anonymous_reference_group_outlier_score"] or 0.0),
            row["trial_id"],
        ),
    )
    diagnostic_outliers = []
    for primary in sorted(counts):
        ranked = sorted(
            (row for row in rows if row["classification"]["primary"] == primary),
            key=lambda row: (
                -(
                    row["classification"]["anonymous_reference_group_outlier_score"]
                    or 0.0
                ),
                row["trial_id"],
            ),
        )[:3]
        diagnostic_outliers.extend(
            {
                "trial_id": row["trial_id"],
                "candidate": row["candidate"],
                "primary": primary,
                "structure_indicators": row["classification"]["structure_indicators"],
                "anonymous_reference_group_outlier_score": row["classification"][
                    "anonymous_reference_group_outlier_score"
                ],
            }
            for row in ranked
        )
    final_study, final_study_data, final_contract_data = checked_study(
        package, contract_path
    )
    if (
        final_study != study
        or final_study_data != study_data
        or final_contract_data != contract_data
    ):
        raise TriageError("public study or contract changed during analysis")
    for relative, (_, expected_digest) in loaded.items():
        _, actual_digest = checked_wav(package, relative)
        if actual_digest != expected_digest:
            raise TriageError("public audio changed during analysis")
    return {
        "schema_version": SCHEMA_VERSION,
        "method": METHOD,
        "study_id": study.study_id,
        "preparation_id": study.preparation_id,
        "study_sha256": f"sha256:{hashlib.sha256(study_data).hexdigest()}",
        "contract_sha256": f"sha256:{hashlib.sha256(contract_data).hexdigest()}",
        "policy": policy_report(),
        "summary": {
            "trials": len(rows),
            "references": len(references),
            "primary_counts": dict(sorted(counts.items())),
            "attention_candidates": len(attention),
        },
        "references": [
            {
                "path": relative.as_posix(),
                "sha256": loaded[relative][1],
                "metrics": metrics,
            }
            for relative, metrics in sorted(
                references.items(), key=lambda item: item[0].as_posix()
            )
        ],
        "attention_queue": attention,
        "diagnostic_outliers": diagnostic_outliers,
        "trials": rows,
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--contract", type=Path, required=True)
    parser.add_argument("--pretty", action="store_true")
    return parser.parse_args()


def report_json(report: dict[str, Any], pretty: bool) -> str:
    try:
        return json.dumps(
            report, indent=2 if pretty else None, sort_keys=True, allow_nan=False
        )
    except (TypeError, ValueError) as error:
        raise TriageError("clip triage produced a non-serializable metric") from error


def main() -> None:
    args = parse_args()
    try:
        report = analyze(args.package, args.contract)
        encoded = report_json(report, args.pretty)
    except TriageError as error:
        raise SystemExit(f"clip triage failed: {error}") from None
    print(encoded)


if __name__ == "__main__":
    main()
