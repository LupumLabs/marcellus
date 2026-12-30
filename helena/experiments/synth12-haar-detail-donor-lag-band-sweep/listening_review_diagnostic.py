#!/usr/bin/env python3
"""Bind and diagnose one stopped-review trial without scoring the study."""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import math
import struct
import sys
import wave
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any


MAX_JSON_BYTES = 8 * 1024 * 1024
MAX_WAV_BYTES = 128 * 1024
EXPECTED_CHANNELS = 2
EXPECTED_RATE = 48_000
EXPECTED_SAMPLE_WIDTH = 2
EXPECTED_FRAMES = 12_000
CONCENTRATION_MILLISECONDS = 10


class DiagnosticError(Exception):
    """An invalid or unauthenticated diagnostic input."""


@dataclass(frozen=True)
class WavePcm:
    channels: int
    rate: int
    sample_width: int
    frames: int
    samples: tuple[int, ...]


@dataclass(frozen=True)
class DifferenceMetrics:
    rms_pcm: float
    peak_abs_pcm: int
    peak_frame: int
    peak_seconds: float
    best_10ms_squared_error_fraction: float
    best_10ms_start_frame: int
    best_10ms_start_seconds: float


def sha256_bytes(data: bytes) -> str:
    return "sha256:" + hashlib.sha256(data).hexdigest()


def json_bytes(value: Any) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def bounded_bytes(path: Path, limit: int, kind: str) -> bytes:
    if path.is_symlink() or not path.is_file():
        raise DiagnosticError(f"{kind} is not a regular file: {path}")
    size = path.stat().st_size
    if size > limit:
        raise DiagnosticError(f"{kind} exceeds {limit} bytes: {path}")
    return path.read_bytes()


def load_json(path: Path, kind: str) -> tuple[dict[str, Any], bytes]:
    data = bounded_bytes(path, MAX_JSON_BYTES, kind)
    try:
        value = json.loads(data)
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise DiagnosticError(f"invalid {kind}: {error}") from error
    if not isinstance(value, dict):
        raise DiagnosticError(f"{kind} must be a JSON object")
    return value, data


def contained_file(root: Path, relative: str, kind: str) -> Path:
    candidate = Path(relative)
    if candidate.is_absolute():
        raise DiagnosticError(f"{kind} path must be relative: {candidate}")
    root = root.resolve(strict=True)
    resolved = (root / candidate).resolve(strict=True)
    try:
        resolved.relative_to(root)
    except ValueError as error:
        raise DiagnosticError(f"{kind} escapes its root: {candidate}") from error
    return resolved


def source_file(root: Path, raw_path: str, kind: str) -> Path:
    root = root.resolve(strict=True)
    resolved = Path(raw_path).resolve(strict=True)
    try:
        resolved.relative_to(root)
    except ValueError as error:
        raise DiagnosticError(f"{kind} escapes source evidence: {resolved}") from error
    return resolved


def require_digest(path: Path, expected: Any, kind: str, limit: int) -> bytes:
    if not isinstance(expected, str):
        raise DiagnosticError(f"{kind} digest is missing")
    data = bounded_bytes(path, limit, kind)
    actual = sha256_bytes(data)
    if actual != expected:
        raise DiagnosticError(f"{kind} digest mismatch: expected {expected}, found {actual}")
    return data


def read_wave(path: Path, expected_digest: Any, kind: str) -> WavePcm:
    data = require_digest(path, expected_digest, kind, MAX_WAV_BYTES)
    try:
        with wave.open(io.BytesIO(data), "rb") as reader:
            params = reader.getparams()
            frames = reader.readframes(params.nframes)
            trailing = reader.readframes(1)
    except (EOFError, wave.Error) as error:
        raise DiagnosticError(f"invalid {kind}: {error}") from error
    actual = (
        params.nchannels,
        params.framerate,
        params.sampwidth,
        params.nframes,
        params.comptype,
    )
    expected = (
        EXPECTED_CHANNELS,
        EXPECTED_RATE,
        EXPECTED_SAMPLE_WIDTH,
        EXPECTED_FRAMES,
        "NONE",
    )
    if actual != expected or trailing:
        raise DiagnosticError(f"{kind} layout mismatch: expected {expected}, found {actual}")
    sample_count = EXPECTED_CHANNELS * EXPECTED_FRAMES
    if len(frames) != sample_count * EXPECTED_SAMPLE_WIDTH:
        raise DiagnosticError(f"{kind} PCM is truncated")
    samples = struct.unpack(f"<{sample_count}h", frames)
    return WavePcm(
        channels=EXPECTED_CHANNELS,
        rate=EXPECTED_RATE,
        sample_width=EXPECTED_SAMPLE_WIDTH,
        frames=EXPECTED_FRAMES,
        samples=samples,
    )


def require_same_pcm(left: WavePcm, right: WavePcm, kind: str) -> None:
    if left != right:
        raise DiagnosticError(f"{kind} decoded PCM mismatch")


def difference_metrics(left: WavePcm, right: WavePcm) -> DifferenceMetrics:
    if (
        left.channels,
        left.rate,
        left.sample_width,
        left.frames,
    ) != (
        right.channels,
        right.rate,
        right.sample_width,
        right.frames,
    ):
        raise DiagnosticError("difference inputs do not share one PCM layout")
    differences = tuple(
        right_sample - left_sample
        for left_sample, right_sample in zip(left.samples, right.samples)
    )
    if not differences:
        raise DiagnosticError("difference inputs are empty")
    squared = tuple(value * value for value in differences)
    total = sum(squared)
    peak_index = max(range(len(differences)), key=lambda index: abs(differences[index]))
    window_frames = left.rate * CONCENTRATION_MILLISECONDS // 1000
    frame_energy = tuple(
        sum(squared[frame * left.channels : (frame + 1) * left.channels])
        for frame in range(left.frames)
    )
    window_energy = sum(frame_energy[:window_frames])
    best_energy = window_energy
    best_start = 0
    for frame in range(window_frames, left.frames):
        window_energy += frame_energy[frame] - frame_energy[frame - window_frames]
        if window_energy > best_energy:
            best_energy = window_energy
            best_start = frame - window_frames + 1
    return DifferenceMetrics(
        rms_pcm=math.sqrt(total / len(differences)),
        peak_abs_pcm=abs(differences[peak_index]),
        peak_frame=peak_index // left.channels,
        peak_seconds=(peak_index // left.channels) / left.rate,
        best_10ms_squared_error_fraction=best_energy / total if total else 0.0,
        best_10ms_start_frame=best_start,
        best_10ms_start_seconds=best_start / left.rate,
    )


def full_scale_sample_count(waveform: WavePcm) -> int:
    return sum(sample in (-32768, 32767) for sample in waveform.samples)


def exact_object_keys(value: dict[str, Any], expected: set[str], kind: str) -> None:
    if set(value) != expected:
        raise DiagnosticError(f"{kind} fields changed")


def verify_package(
    package: Path, key: dict[str, Any], contract: dict[str, Any]
) -> dict[str, dict[str, Any]]:
    manifest = key.get("package_manifest")
    if not isinstance(manifest, dict):
        raise DiagnosticError("private key package manifest is missing")
    manifest_data = json_bytes(manifest)
    if sha256_bytes(manifest_data) != contract.get("package_manifest_sha256"):
        raise DiagnosticError("private key package manifest digest mismatch")
    files = manifest.get("files")
    if not isinstance(files, list) or not files:
        raise DiagnosticError("private key package file list is missing")
    indexed: dict[str, dict[str, Any]] = {}
    for item in files:
        if not isinstance(item, dict):
            raise DiagnosticError("private key package file record is invalid")
        exact_object_keys(item, {"bytes", "path", "sha256"}, "package file")
        relative = item.get("path")
        if not isinstance(relative, str) or relative in indexed:
            raise DiagnosticError("private key package path is invalid or duplicated")
        length = item.get("bytes")
        if not isinstance(length, int) or isinstance(length, bool) or length < 0:
            raise DiagnosticError("private key package file length is invalid")
        path = contained_file(package, relative, "package file")
        data = require_digest(path, item.get("sha256"), "package file", MAX_WAV_BYTES)
        if len(data) != length:
            raise DiagnosticError(f"package file length mismatch: {relative}")
        indexed[relative] = item
    actual = {
        str(path.relative_to(package))
        for path in package.rglob("*")
        if path.is_file() or path.is_symlink()
    }
    if actual != set(indexed):
        raise DiagnosticError("participant package file set changed")
    return indexed


def trial_record(key: dict[str, Any], trial_number: int) -> dict[str, Any]:
    trials = key.get("trials")
    if not isinstance(trials, list) or not 1 <= trial_number <= len(trials):
        raise DiagnosticError("trial number is out of range")
    trial = trials[trial_number - 1]
    if not isinstance(trial, dict):
        raise DiagnosticError("private trial mapping is invalid")
    exact_object_keys(
        trial,
        {"candidate", "control", "provenance", "reference", "trial_id"},
        "private trial mapping",
    )
    return trial


def matching_preview(
    report: dict[str, Any], provenance: dict[str, Any]
) -> dict[str, Any]:
    previews = report.get("donor_previews")
    if not isinstance(previews, list):
        raise DiagnosticError("source report donor previews are missing")
    matches = [
        preview
        for preview in previews
        if isinstance(preview, dict)
        and preview.get("lag_windows") == provenance.get("lag_windows")
        and preview.get("target_source") == provenance.get("source")
        and preview.get("target_slot") == provenance.get("target_slot")
        and preview.get("target_start_frame") == provenance.get("target_start_frame")
        and preview.get("target_end_frame") == provenance.get("target_end_frame")
        and preview.get("donor_start_frame") == provenance.get("donor_start_frame")
        and preview.get("donor_end_frame") == provenance.get("donor_end_frame")
        and preview.get("distance_seconds") == provenance.get("distance_seconds")
    ]
    if len(matches) != 1:
        raise DiagnosticError("private trial provenance does not resolve one source preview")
    return matches[0]


def source_controls(preview: dict[str, Any]) -> dict[str, dict[str, Any]]:
    files = preview.get("files")
    if not isinstance(files, list):
        raise DiagnosticError("source preview files are missing")
    controls: dict[str, dict[str, Any]] = {}
    for item in files:
        if not isinstance(item, dict):
            raise DiagnosticError("source preview file is invalid")
        control = item.get("control")
        if not isinstance(control, str) or control in controls:
            raise DiagnosticError("source preview control is invalid or duplicated")
        controls[control] = item
    expected = {"original", "identity", "donor_high", "donor_high_mid_high"}
    if set(controls) != expected:
        raise DiagnosticError("source preview control set changed")
    return controls


def diagnose(args: argparse.Namespace) -> dict[str, Any]:
    package_argument = Path(args.package)
    if package_argument.is_symlink() or not package_argument.is_dir():
        raise DiagnosticError("participant package is not a regular directory")
    package = package_argument.resolve(strict=True)
    key_path = Path(args.key)
    contract_path = Path(args.contract)
    report_path = Path(args.source_report)
    source_root = report_path.parent
    script_path = Path(__file__).resolve(strict=True)

    contract, contract_data = load_json(contract_path, "tracked contract")
    key, key_data = load_json(key_path, "private key")
    report, report_data = load_json(report_path, "source report")
    if sha256_bytes(key_data) != contract.get("key_sha256"):
        raise DiagnosticError("private key digest does not match the tracked contract")
    if sha256_bytes(report_data) != contract.get("study_id"):
        raise DiagnosticError("source report digest does not match the tracked contract")
    for field in ("preparation_id", "preparation_revision", "study_id"):
        if key.get(field) != contract.get(field):
            raise DiagnosticError(f"private key {field} does not match the tracked contract")
    package_completed = bounded_bytes(package / "completed", 128, "package completion")
    if package_completed.decode().strip() != contract.get("preparation_id"):
        raise DiagnosticError("package completion does not match the tracked contract")
    key_completed = bounded_bytes(key_path.parent / "completed", 128, "key completion")
    if key_completed.decode().strip() != contract.get("key_sha256"):
        raise DiagnosticError("key completion does not match the tracked contract")
    if (package / "failed").exists() or (key_path.parent / "failed").exists():
        raise DiagnosticError("participant package or private key is marked failed")
    bounded_bytes(source_root / "completed", 1, "source completion")
    if (source_root / "failed").exists():
        raise DiagnosticError("source evidence is marked failed")
    package_files = verify_package(package, key, contract)

    trial = trial_record(key, args.trial)
    control = trial.get("control")
    if control not in {"identity", "donor_high", "donor_high_mid_high"}:
        raise DiagnosticError("private trial control is invalid")
    provenance = trial.get("provenance")
    if not isinstance(provenance, dict):
        raise DiagnosticError("private trial provenance is missing")
    preview = matching_preview(report, provenance)
    controls = source_controls(preview)

    public_waves: dict[str, WavePcm] = {}
    public_inputs: dict[str, dict[str, str]] = {}
    for role in ("reference", "candidate"):
        item = trial.get(role)
        if not isinstance(item, dict):
            raise DiagnosticError(f"private trial {role} is missing")
        relative = item.get("path")
        if not isinstance(relative, str) or relative not in package_files:
            raise DiagnosticError(f"private trial {role} is outside the package manifest")
        if package_files[relative].get("sha256") != item.get("sha256"):
            raise DiagnosticError(f"private trial {role} digest changed")
        path = contained_file(package, relative, f"trial {role}")
        public_waves[role] = read_wave(path, item.get("sha256"), f"trial {role}")
        public_inputs[role] = {"path": relative, "sha256": item["sha256"]}

    named_waves: dict[str, WavePcm] = {}
    named_inputs: dict[str, dict[str, str]] = {}
    for name, item in controls.items():
        raw_path = item.get("path")
        if not isinstance(raw_path, str):
            raise DiagnosticError(f"source {name} path is missing")
        path = source_file(source_root, raw_path, f"source {name}")
        named_waves[name] = read_wave(path, item.get("sha256"), f"source {name}")
        named_inputs[name] = {
            "path": str(path.relative_to(source_root)),
            "sha256": item["sha256"],
        }

    require_same_pcm(public_waves["reference"], named_waves["original"], "reference")
    require_same_pcm(public_waves["candidate"], named_waves[control], "candidate")

    comparisons = {
        "reference_to_candidate": difference_metrics(
            public_waves["reference"], public_waves["candidate"]
        ),
        "reference_to_identity": difference_metrics(
            named_waves["original"], named_waves["identity"]
        ),
        "identity_to_candidate": difference_metrics(
            named_waves["identity"], named_waves[control]
        ),
        "identity_to_donor_high": difference_metrics(
            named_waves["identity"], named_waves["donor_high"]
        ),
        "donor_high_to_donor_high_mid_high": difference_metrics(
            named_waves["donor_high"], named_waves["donor_high_mid_high"]
        ),
    }
    return {
        "schema_version": 1,
        "purpose": "post-stop diagnostic; not a listening score",
        "calculation_definitions": {
            "difference": "right signed 16-bit PCM sample minus left sample over interleaved channels",
            "rms_pcm": "sqrt(sum(difference^2) / interleaved_sample_count)",
            "peak_abs_pcm": "maximum absolute sample difference",
            "best_10ms_squared_error_fraction": "maximum squared-error sum over 480 contiguous stereo frames divided by total squared error",
            "full_scale_sample_count": "count of signed PCM samples equal to -32768 or 32767; rail contact alone does not prove clipping",
        },
        "input_identity": {
            "diagnostic_script_sha256": sha256_bytes(
                bounded_bytes(script_path, 512 * 1024, "diagnostic script")
            ),
            "tracked_contract_sha256": sha256_bytes(contract_data),
            "private_key_sha256": sha256_bytes(key_data),
            "package_manifest_sha256": contract["package_manifest_sha256"],
            "source_report_sha256": sha256_bytes(report_data),
            "preparation_id": contract["preparation_id"],
            "preparation_revision": contract["preparation_revision"],
        },
        "trial": {
            "number": args.trial,
            "trial_id": trial["trial_id"],
            "control": control,
            "provenance": provenance,
            "participant_files": public_inputs,
            "source_files": named_inputs,
        },
        "pcm_layout": {
            "channels": EXPECTED_CHANNELS,
            "sample_rate": EXPECTED_RATE,
            "sample_width_bits": EXPECTED_SAMPLE_WIDTH * 8,
            "frames": EXPECTED_FRAMES,
        },
        "comparisons": {
            name: asdict(metrics) for name, metrics in comparisons.items()
        },
        "full_scale_sample_counts": {
            name: full_scale_sample_count(waveform)
            for name, waveform in {
                "original": named_waves["original"],
                "identity": named_waves["identity"],
                "donor_high": named_waves["donor_high"],
                "donor_high_mid_high": named_waves["donor_high_mid_high"],
            }.items()
        },
    }


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", required=True)
    parser.add_argument("--key", required=True)
    parser.add_argument("--contract", required=True)
    parser.add_argument("--source-report", required=True)
    parser.add_argument("--trial", required=True, type=int)
    parser.add_argument("--output", required=True)
    return parser.parse_args(argv)


def main(argv: list[str]) -> int:
    try:
        args = parse_args(argv)
        output = Path(args.output)
        if output.exists() or output.is_symlink():
            raise DiagnosticError(f"refusing existing output: {output}")
        report = diagnose(args)
        with output.open("xb") as destination:
            destination.write(json_bytes(report))
        print(sha256_bytes(bounded_bytes(output, MAX_JSON_BYTES, "diagnostic report")))
        return 0
    except (DiagnosticError, OSError, ValueError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
