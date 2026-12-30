#!/usr/bin/env python3
"""Compare cap-64 one-step samples and feedback rollouts across populations."""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import math
import wave
from collections.abc import Iterator
from pathlib import Path
from typing import Any

import numpy as np


MAX_REPORT_BYTES = 2 * 1024 * 1024
MAX_PREVIEW_BYTES = 1024 * 1024
SAMPLE_RATE = 48_000
CHANNELS = 2
EXCERPT_FRAMES = 196_608
TARGET_TOKENS = 32
TOKEN_FRAMES = 1_024
EXPECTED_SEEDS = [101, 211, 307, 401, 503, 601, 701, 809]
EXPECTED_EXCERPTS = 9
EXPECTED_SOURCES = 3
EXPECTED_BLOCKS = 3
FLATNESS_RATIO_THRESHOLD = 20.0
ZERO_CROSSING_RATIO_THRESHOLD = 1.75
AUTOCORRELATION_RATIO_THRESHOLD = 0.80
PROVENANCE_FIELDS = (
    "project",
    "experiment_name",
    "backend",
    "batch_size",
    "audio_files",
    "excerpt_samples",
    "excerpt_tokens",
    "selection_hop_samples",
    "target_tokens",
    "context_tokens",
    "scored_samples",
    "sample_seeds",
    "innovation_draw_policy",
    "sample_rate",
    "channels",
    "training_learning_contract",
    "topology",
    "objective",
    "synthesis_path",
    "checkpoint_dir",
    "recipe_hash",
    "checkpoint_run_id",
    "checkpoint_step",
    "checkpoint_weights",
    "source",
    "frame_split",
    "input_audio",
)


class DegenerateAudioError(ValueError):
    """The authenticated PCM is unsuitable for waveform diagnostics."""


def checked_json(path: Path) -> dict[str, Any]:
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"report must be a regular file: {path}")
    if path.stat().st_size > MAX_REPORT_BYTES:
        raise ValueError(f"report exceeds {MAX_REPORT_BYTES} bytes: {path}")
    value = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(value, dict):
        raise ValueError(f"report root must be an object: {path}")
    return value


def checked_wav(path: Path, root: Path, expected_sha256: str) -> np.ndarray:
    resolved_root = root.resolve(strict=True)
    resolved = path.resolve(strict=True)
    if not resolved.is_relative_to(resolved_root):
        raise ValueError(f"preview escapes its declared root: {path}")
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"preview must be a regular file: {path}")
    if path.stat().st_size > MAX_PREVIEW_BYTES:
        raise ValueError(f"preview exceeds {MAX_PREVIEW_BYTES} bytes: {path}")
    raw_file = path.read_bytes()
    actual_sha256 = f"sha256:{hashlib.sha256(raw_file).hexdigest()}"
    if actual_sha256 != expected_sha256:
        raise ValueError(
            f"preview digest mismatch: {path}: expected {expected_sha256}, got {actual_sha256}"
        )
    with wave.open(io.BytesIO(raw_file), "rb") as source:
        params = source.getparams()
        if (
            params.nchannels != CHANNELS
            or params.sampwidth != 2
            or params.framerate != SAMPLE_RATE
            or params.nframes != EXCERPT_FRAMES
            or params.comptype != "NONE"
        ):
            raise ValueError(f"preview has unexpected PCM contract: {path}: {params}")
        raw = source.readframes(EXCERPT_FRAMES)
        if source.readframes(1):
            raise ValueError(f"preview contains trailing frames: {path}")
    expected_bytes = EXCERPT_FRAMES * CHANNELS * 2
    if len(raw) != expected_bytes:
        raise ValueError(f"preview PCM extent mismatch: {path}")
    return np.frombuffer(raw, dtype="<i2").reshape(EXCERPT_FRAMES, CHANNELS).astype(np.float64) / 32768.0


def channel_metrics(samples: np.ndarray) -> dict[str, float]:
    if samples.ndim != 1 or samples.size != TARGET_TOKENS * TOKEN_FRAMES:
        raise ValueError("diagnostic channel has the wrong suffix extent")
    if not np.isfinite(samples).all():
        raise ValueError("diagnostic channel contains non-finite samples")
    centered = samples - samples.mean()
    rms = math.sqrt(float(np.mean(np.square(centered))))
    if rms <= 1e-8:
        raise DegenerateAudioError("diagnostic channel is effectively silent")

    zero_crossing_rate = float(np.mean(np.signbit(centered[1:]) != np.signbit(centered[:-1])))
    window = np.hanning(2_048)
    flatness = []
    entropy = []
    for start in range(0, samples.size - window.size + 1, 1_024):
        spectrum = np.fft.rfft(centered[start : start + window.size] * window)
        power = np.square(np.abs(spectrum[1:]))
        floor = max(float(power.mean()) * 1e-12, np.finfo(np.float64).tiny)
        stabilized = power + floor
        flatness.append(float(np.exp(np.mean(np.log(stabilized))) / np.mean(stabilized)))
        probabilities = stabilized / stabilized.sum()
        entropy.append(float(-np.sum(probabilities * np.log(probabilities)) / np.log(probabilities.size)))

    transform_size = 1 << (2 * samples.size - 1).bit_length()
    spectrum = np.fft.rfft(centered, transform_size)
    autocorrelation = np.fft.irfft(spectrum * spectrum.conjugate(), transform_size)[:2_049]
    autocorrelation /= autocorrelation[0]
    return {
        "rms": rms,
        "zero_crossing_rate": zero_crossing_rate,
        "spectral_flatness": float(np.median(flatness)),
        "spectral_entropy": float(np.median(entropy)),
        "maximum_absolute_autocorrelation_lag_32_2048": float(
            np.max(np.abs(autocorrelation[32:]))
        ),
    }


def wav_metrics(path: Path, root: Path, sha256: str) -> dict[str, float]:
    suffix = checked_wav(path, root, sha256)[-TARGET_TOKENS * TOKEN_FRAMES :]
    channels = [channel_metrics(suffix[:, channel]) for channel in range(CHANNELS)]
    return {
        name: float(np.mean([item[name] for item in channels]))
        for name in channels[0]
    }


def summarize(items: list[dict[str, float]]) -> dict[str, dict[str, float]]:
    if not items:
        raise ValueError("cannot summarize an empty diagnostic group")
    return {
        name: {
            "minimum": float(np.min(values)),
            "median": float(np.median(values)),
            "maximum": float(np.max(values)),
        }
        for name in items[0]
        for values in [[item[name] for item in items]]
    }


def noise_signature(
    generated: dict[str, dict[str, float]],
    identity: dict[str, dict[str, float]],
) -> dict[str, Any]:
    ratios = {
        "spectral_flatness": generated["spectral_flatness"]["median"]
        / identity["spectral_flatness"]["median"],
        "zero_crossing_rate": generated["zero_crossing_rate"]["median"]
        / identity["zero_crossing_rate"]["median"],
        "maximum_absolute_autocorrelation_lag_32_2048": generated[
            "maximum_absolute_autocorrelation_lag_32_2048"
        ]["median"]
        / identity["maximum_absolute_autocorrelation_lag_32_2048"]["median"],
    }
    matches = (
        ratios["spectral_flatness"] >= FLATNESS_RATIO_THRESHOLD
        and ratios["zero_crossing_rate"] >= ZERO_CROSSING_RATIO_THRESHOLD
        and ratios["maximum_absolute_autocorrelation_lag_32_2048"]
        <= AUTOCORRELATION_RATIO_THRESHOLD
    )
    return {"matches": matches, "ratios_to_identity": ratios}


def report_provenance(report: dict[str, Any]) -> dict[str, Any]:
    energy = report.get("physical_energy_score")
    if not isinstance(energy, dict) or not isinstance(energy.get("direct_baseline"), dict):
        raise ValueError("evaluation report has no direct-baseline provenance")
    provenance = {name: report.get(name) for name in PROVENANCE_FIELDS}
    if any(value is None for value in provenance.values()):
        raise ValueError("evaluation report has incomplete provenance")
    provenance["direct_baseline"] = energy["direct_baseline"]
    return provenance


def require_same_provenance(training: dict[str, Any], held_out: dict[str, Any]) -> None:
    if training != held_out:
        differing = sorted(
            name for name in training.keys() | held_out.keys() if training.get(name) != held_out.get(name)
        )
        raise ValueError(f"training and held-out provenance differ: {', '.join(differing)}")


def authenticated_preview_files(
    report: dict[str, Any],
    expected_population: str,
) -> Iterator[dict[str, dict[str, str]]]:
    """Yield the closed preview set after validating its report contract."""
    expected = {
        "evaluation_population": expected_population,
        "excerpts": EXPECTED_EXCERPTS,
        "target_tokens": TARGET_TOKENS,
        "sample_seeds": EXPECTED_SEEDS,
        "synthesis_path": "stochastic_physical_haar",
    }
    actual = {name: report.get(name) for name in expected}
    if actual != expected:
        raise ValueError(f"{expected_population} report contract mismatch: {actual!r}")
    energy = report.get("physical_energy_score")
    if not isinstance(energy, dict):
        raise ValueError(f"{expected_population} report has no physical energy score")
    expected_eligible = expected_population == "held_out"
    if energy.get("qualification_eligible") is not expected_eligible:
        raise ValueError(f"{expected_population} qualification eligibility mismatch")
    previews = report.get("previews")
    if not isinstance(previews, list) or len(previews) != EXPECTED_EXCERPTS:
        raise ValueError(f"{expected_population} preview denominator mismatch")
    expected_controls = {
        "original",
        "four-channel-identity",
        "macro-context",
        "direct-baseline-teacher-forced",
        "direct-baseline-autoregressive",
        *{f"teacher-forced-seed-{seed}" for seed in EXPECTED_SEEDS},
        *{f"prior-seed-{seed}" for seed in EXPECTED_SEEDS},
    }
    if EXPECTED_SOURCES * EXPECTED_BLOCKS != EXPECTED_EXCERPTS:
        raise RuntimeError("diagnostic cell geometry does not match its excerpt count")
    for expected_index, preview in enumerate(previews):
        expected_cell = (
            expected_index,
            expected_index % EXPECTED_SOURCES,
            expected_index // EXPECTED_SOURCES,
        )
        actual_cell = (
            preview.get("index") if isinstance(preview, dict) else None,
            preview.get("source_index") if isinstance(preview, dict) else None,
            preview.get("block_index") if isinstance(preview, dict) else None,
        )
        if not all(type(value) is int for value in actual_cell):
            raise ValueError(f"{expected_population} preview cell identity is malformed")
        if actual_cell != expected_cell:
            raise ValueError(
                f"{expected_population} preview cell grid mismatch: "
                f"expected {expected_cell!r}, got {actual_cell!r}"
            )
        files = preview.get("files") if isinstance(preview, dict) else None
        if not isinstance(files, list):
            raise ValueError(f"{expected_population} preview files are malformed")
        by_control = {
            item.get("control"): item
            for item in files
            if isinstance(item, dict)
        }
        if (
            len(files) != len(expected_controls)
            or set(by_control) != expected_controls
            or not all(
                isinstance(item.get("path"), str)
                and isinstance(item.get("sha256"), str)
                for item in by_control.values()
            )
        ):
            raise ValueError(f"{expected_population} preview control set mismatch")
        yield by_control


def analyze_population(
    report: dict[str, Any],
    preview_root: Path,
    expected_population: str,
    include_true_prefix: bool = True,
    include_autoregressive: bool = True,
    reject_degenerate_generated: bool = False,
) -> dict[str, Any]:
    if not include_true_prefix and not include_autoregressive:
        raise ValueError("population analysis requires at least one generated path")

    identities: list[dict[str, float]] = []
    teacher_forced: list[dict[str, float]] = []
    autoregressive: list[dict[str, float]] = []
    teacher_forced_degenerate = 0
    autoregressive_degenerate = 0
    for by_control in authenticated_preview_files(report, expected_population):
        identity = by_control["four-channel-identity"]
        identities.append(
            wav_metrics(Path(identity["path"]), preview_root, identity["sha256"])
        )
        for seed in EXPECTED_SEEDS:
            if include_true_prefix:
                teacher = by_control[f"teacher-forced-seed-{seed}"]
                try:
                    teacher_forced.append(
                        wav_metrics(Path(teacher["path"]), preview_root, teacher["sha256"])
                    )
                except DegenerateAudioError:
                    if not reject_degenerate_generated:
                        raise
                    teacher_forced_degenerate += 1
            if include_autoregressive:
                rollout = by_control[f"prior-seed-{seed}"]
                try:
                    autoregressive.append(
                        wav_metrics(Path(rollout["path"]), preview_root, rollout["sha256"])
                    )
                except DegenerateAudioError:
                    if not reject_degenerate_generated:
                        raise
                    autoregressive_degenerate += 1

    groups = {
        "identity": summarize(identities),
    }
    result = {"groups": groups}
    if include_true_prefix:
        if teacher_forced_degenerate:
            groups["true_prefix_one_step"] = {
                "degenerate_preview_count": teacher_forced_degenerate,
            }
            result["true_prefix_noise_signature"] = {
                "matches": False,
                "ratios_to_identity": None,
                "diagnostic_failure": "effectively_silent_or_constant_generated_preview",
            }
        else:
            groups["true_prefix_one_step"] = summarize(teacher_forced)
            result["true_prefix_noise_signature"] = noise_signature(
                groups["true_prefix_one_step"], groups["identity"]
            )
    if include_autoregressive:
        if autoregressive_degenerate:
            groups["autoregressive"] = {
                "degenerate_preview_count": autoregressive_degenerate,
            }
            result["autoregressive_noise_signature"] = {
                "matches": False,
                "ratios_to_identity": None,
                "diagnostic_failure": "effectively_silent_or_constant_generated_preview",
            }
        else:
            groups["autoregressive"] = summarize(autoregressive)
            result["autoregressive_noise_signature"] = noise_signature(
                groups["autoregressive"], groups["identity"]
            )
    return result


def diagnosis(training: dict[str, Any], held_out: dict[str, Any]) -> str:
    training_one_step = training["true_prefix_noise_signature"]["matches"]
    held_out_one_step = held_out["true_prefix_noise_signature"]["matches"]
    training_rollout = training["autoregressive_noise_signature"]["matches"]
    held_out_rollout = held_out["autoregressive_noise_signature"]["matches"]
    if training_one_step and held_out_one_step:
        return "noise_signature_precedes_autoregressive_feedback"
    if not training_one_step and held_out_one_step:
        return "held_out_generalization_gap"
    if not training_one_step and not held_out_one_step and (training_rollout or held_out_rollout):
        return "noise_signature_emerges_under_autoregressive_feedback"
    return "inconclusive"


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--training-report", required=True, type=Path)
    parser.add_argument("--training-previews", required=True, type=Path)
    parser.add_argument("--held-out-report", required=True, type=Path)
    parser.add_argument("--held-out-previews", required=True, type=Path)
    args = parser.parse_args()
    if np.__version__ != "1.26.2":
        raise ValueError(f"diagnostic requires numpy 1.26.2, got {np.__version__}")
    training_report = checked_json(args.training_report)
    held_out_report = checked_json(args.held_out_report)
    provenance = report_provenance(training_report)
    require_same_provenance(provenance, report_provenance(held_out_report))
    training = analyze_population(training_report, args.training_previews, "training")
    held_out = analyze_population(held_out_report, args.held_out_previews, "held_out")
    result = {
        "schema_version": 1,
        "method": "suffix_noise_signature_v1",
        "numpy_version": np.__version__,
        "thresholds": {
            "spectral_flatness_ratio_to_identity_minimum": FLATNESS_RATIO_THRESHOLD,
            "zero_crossing_ratio_to_identity_minimum": ZERO_CROSSING_RATIO_THRESHOLD,
            "maximum_absolute_autocorrelation_ratio_to_identity_maximum": AUTOCORRELATION_RATIO_THRESHOLD,
        },
        "matched_provenance": provenance,
        "training": training,
        "held_out": held_out,
        "diagnosis": diagnosis(training, held_out),
        "causal_scope": (
            "The signature localizes when the observed failure is present. It does not identify "
            "whether the objective, stochastic parameterization, data volume, or another shared "
            "component caused it."
        ),
    }
    json.dump(result, fp=__import__("sys").stdout, indent=2, sort_keys=True)
    print()


if __name__ == "__main__":
    main()
