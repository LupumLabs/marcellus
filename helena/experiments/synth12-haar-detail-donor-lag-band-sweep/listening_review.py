#!/usr/bin/python3
"""Prepare and score the bounded fixed-lag donor listening review."""

from __future__ import annotations

import argparse
import hashlib
import hmac
import io
import json
import os
import shutil
import statistics
import struct
import sys
import tempfile
import wave
from dataclasses import dataclass
from pathlib import Path
from typing import Any

EXPECTED_REPORT_SHA256 = "9396df758e1d6727fe32e4400407517890729fbd88f8af5187d77b8ddb8eef2c"
EXPECTED_LAGS = (1, 2, 4, 8)
EXPECTED_SOURCES = (0, 1, 2)
CANDIDATE_CONTROLS = ("identity", "donor_high", "donor_high_mid_high")
TARGETS_PER_CELL = len(CANDIDATE_CONTROLS)
EXPECTED_TRIALS = len(EXPECTED_LAGS) * len(EXPECTED_SOURCES) * TARGETS_PER_CELL
EXPECTED_AUDIO_FILES = EXPECTED_TRIALS * 2
EXPECTED_PACKAGE_FILES = EXPECTED_AUDIO_FILES + 4
MAX_REPORT_BYTES = 8 * 1024 * 1024
MAX_RESPONSE_BYTES = 256 * 1024
MAX_WAV_BYTES = 128 * 1024
SCHEMA_VERSION = 1


class ReviewError(Exception):
    """An invalid input or artifact boundary."""


@dataclass(frozen=True)
class CopiedWav:
    file_sha256: str
    bytes: int
    pcm_sha256: str
    band_sha256s: tuple[str, ...]


@dataclass(frozen=True)
class SourceIdentity:
    scorer_sha256: str
    protocol_sha256: str


@dataclass(frozen=True)
class ExpectedFile:
    bytes: int
    sha256: str


def sha256_bytes(data: bytes) -> str:
    return "sha256:" + hashlib.sha256(data).hexdigest()


def expected_report_sha256() -> str:
    return EXPECTED_REPORT_SHA256


def bounded_bytes(path: Path, limit: int, kind: str) -> bytes:
    if path.is_symlink() or not path.is_file():
        raise ReviewError(f"{kind} is not a regular file: {path}")
    size = path.stat().st_size
    if size > limit:
        raise ReviewError(f"{kind} exceeds {limit} bytes: {path}")
    return path.read_bytes()


def load_json(path: Path, limit: int, kind: str) -> Any:
    try:
        return json.loads(bounded_bytes(path, limit, kind))
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ReviewError(f"invalid {kind}: {error}") from error


def json_bytes(value: Any) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def write_json(path: Path, value: Any) -> None:
    path.write_bytes(json_bytes(value))


def same_device(left: Path, right: Path) -> bool:
    return left.stat().st_dev == right.stat().st_dev


def verify_source_identity(args: argparse.Namespace) -> SourceIdentity:
    identity = SourceIdentity(
        scorer_sha256=sha256_bytes(
            bounded_bytes(Path(__file__).resolve(), 512 * 1024, "scorer")
        ),
        protocol_sha256=sha256_bytes(
            bounded_bytes(Path(args.protocol).resolve(), 256 * 1024, "protocol")
        ),
    )
    if (
        identity.scorer_sha256 != args.expected_scorer_sha256
        or identity.protocol_sha256 != args.expected_protocol_sha256
    ):
        raise ReviewError("scorer or protocol changed during the operation")
    return identity


def control_files(preview: dict[str, Any]) -> dict[str, dict[str, str]]:
    files = preview.get("files")
    if not isinstance(files, list):
        raise ReviewError("donor preview files are missing")
    controls = {item.get("control"): item for item in files if isinstance(item, dict)}
    expected = {"original", *CANDIDATE_CONTROLS}
    if set(controls) != expected or len(files) != len(expected):
        raise ReviewError("donor preview controls changed")
    return controls


def assignment_order(secret: bytes, cell_id: str) -> list[str]:
    return sorted(
        CANDIDATE_CONTROLS,
        key=lambda control: hmac.new(
            secret, f"{cell_id}\0{control}".encode(), hashlib.sha256
        ).digest(),
    )


def pcm_sha256(params: wave._wave_params, frames: bytes) -> str:
    layout = struct.pack(
        "<IIIII",
        params.nchannels,
        params.sampwidth,
        params.framerate,
        params.nframes,
        len(frames),
    )
    return sha256_bytes(layout + frames)


def pcm_band_sha256s(params: wave._wave_params, frames: bytes) -> tuple[str, ...]:
    if params.sampwidth != 2 or params.nchannels < 1 or len(frames) % 2 != 0:
        raise ReviewError("preview WAV must contain 16-bit PCM")
    samples = struct.unpack(f"<{len(frames) // 2}h", frames)
    bands = [bytearray() for _ in range(5)]
    for channel in range(params.nchannels):
        current = list(samples[channel :: params.nchannels])
        for level in range(4):
            if len(current) % 2 != 0:
                raise ReviewError("preview WAV frame count is not divisible by the Haar depth")
            detail = [left - right for left, right in zip(current[::2], current[1::2])]
            current = [left + right for left, right in zip(current[::2], current[1::2])]
            bands[level].extend(struct.pack(f"<{len(detail)}q", *detail))
        bands[4].extend(struct.pack(f"<{len(current)}q", *current))
    layout = struct.pack("<III", params.nchannels, params.framerate, params.nframes)
    return tuple(sha256_bytes(layout + bytes([index]) + band) for index, band in enumerate(bands))


def copy_bound_wav(item: dict[str, str], destination: Path) -> CopiedWav:
    source = Path(item.get("path", ""))
    data = bounded_bytes(source, MAX_WAV_BYTES, "preview WAV")
    digest = sha256_bytes(data)
    if digest != item.get("sha256"):
        raise ReviewError(f"preview WAV digest mismatch: {source}")
    with wave.open(io.BytesIO(data), "rb") as reader:
        params = reader.getparams()
        frames = reader.readframes(params.nframes)
    if data[:4] != b"RIFF" or data[8:12] != b"WAVE":
        raise ReviewError(f"preview is not a RIFF/WAVE file: {source}")
    junk = os.urandom(16)
    body = data[12:]
    anonymized = (
        b"RIFF"
        + struct.pack("<I", len(body) + len(junk) + 12)
        + b"WAVEJUNK"
        + struct.pack("<I", len(junk))
        + junk
        + body
    )
    with wave.open(io.BytesIO(anonymized), "rb") as reader:
        if reader.getparams() != params or reader.readframes(params.nframes) != frames:
            raise ReviewError(f"anonymized WAV changed decoded PCM: {source}")
    destination_digest = sha256_bytes(anonymized)
    destination.write_bytes(anonymized)
    if destination_digest == digest:
        raise ReviewError(f"anonymized WAV retained its source digest: {destination}")
    if sha256_bytes(bounded_bytes(destination, MAX_WAV_BYTES, "copied preview WAV")) != destination_digest:
        raise ReviewError(f"copied preview WAV changed: {destination}")
    return CopiedWav(
        destination_digest,
        len(anonymized),
        pcm_sha256(params, frames),
        pcm_band_sha256s(params, frames),
    )


def claim_pcm(pcm_owners: dict[str, str], trial_id: str, copied: CopiedWav) -> None:
    owner = pcm_owners.setdefault(copied.pcm_sha256, trial_id)
    if owner != trial_id:
        raise ReviewError(f"decoded PCM repeats across review trials: {owner} and {trial_id}")


def claim_candidate_bands(
    band_owners: dict[str, str], trial_id: str, copied: CopiedWav
) -> None:
    for digest in copied.band_sha256s:
        owner = band_owners.setdefault(digest, trial_id)
        if owner != trial_id:
            raise ReviewError(
                f"decoded candidate Haar band repeats across trials: {owner} and {trial_id}"
            )


def response_schema(study_id: str, preparation_id: str, trial_ids: list[str]) -> dict[str, Any]:
    rating = {"type": "integer", "minimum": 1, "maximum": 5}
    return {
        "$schema": "https://json-schema.org/draft/2020-12/schema",
        "type": "object",
        "additionalProperties": False,
        "required": ["schema_version", "study_id", "preparation_id", "listener_id", "trials"],
        "properties": {
            "schema_version": {"const": SCHEMA_VERSION},
            "study_id": {"const": study_id},
            "preparation_id": {"const": preparation_id},
            "listener_id": {"type": ["string", "null"], "maxLength": 64},
            "trials": {
                "type": "array",
                "minItems": len(trial_ids),
                "maxItems": len(trial_ids),
                "items": {
                    "type": "object",
                    "additionalProperties": False,
                    "required": ["trial_id", "rating", "notes"],
                    "properties": {
                        "trial_id": {"enum": trial_ids},
                        "rating": rating,
                        "notes": {"type": "string", "maxLength": 500},
                    },
                },
            },
        },
    }


def record_expected(
    expected: dict[str, ExpectedFile], relative: Path, data: bytes
) -> None:
    name = relative.as_posix()
    if name in expected:
        raise ReviewError(f"package file was recorded twice: {name}")
    expected[name] = ExpectedFile(len(data), sha256_bytes(data))


def record_copied(
    expected: dict[str, ExpectedFile], relative: Path, copied: CopiedWav
) -> None:
    name = relative.as_posix()
    if name in expected:
        raise ReviewError(f"package file was recorded twice: {name}")
    expected[name] = ExpectedFile(copied.bytes, copied.file_sha256)


def write_expected(
    output: Path, relative: Path, data: bytes, expected: dict[str, ExpectedFile]
) -> None:
    (output / relative).write_bytes(data)
    record_expected(expected, relative, data)


def package_manifest(
    output: Path,
    expected: dict[str, ExpectedFile],
    study_id: str,
    preparation_id: str,
) -> dict[str, Any]:
    paths = list(output.rglob("*"))
    if any(path.is_symlink() for path in paths):
        raise ReviewError("staged package contains a symlink")
    actual = {
        path.relative_to(output).as_posix()
        for path in paths
        if path.is_file()
    }
    if actual != set(expected):
        raise ReviewError("staged package file set changed")
    files = []
    for name, expected_file in sorted(expected.items()):
        path = output / name
        limit = MAX_WAV_BYTES if path.suffix == ".wav" else 512 * 1024
        data = bounded_bytes(path, limit, "staged package file")
        if len(data) != expected_file.bytes or sha256_bytes(data) != expected_file.sha256:
            raise ReviewError(f"staged package file changed: {name}")
        files.append(
            {
                "path": name,
                "bytes": expected_file.bytes,
                "sha256": expected_file.sha256,
            }
        )
    return {
        "schema_version": SCHEMA_VERSION,
        "study_id": study_id,
        "preparation_id": preparation_id,
        "files": files,
    }


def validate_trial_mapping(public: Any, key: Any, manifest: dict[str, Any]) -> None:
    if not isinstance(public, dict) or set(public) != {
        "schema_version",
        "study_id",
        "preparation_id",
        "trials",
    }:
        raise ReviewError("public trial manifest fields changed")
    if not isinstance(key, dict) or set(key) != {
        "schema_version",
        "study_id",
        "preparation_id",
        "trials",
        "package_manifest",
        "preparation_revision",
    }:
        raise ReviewError("unblinding key fields changed")
    public_trials = public["trials"]
    key_trials = key["trials"]
    if (
        not isinstance(public_trials, list)
        or not isinstance(key_trials, list)
        or len(public_trials) != EXPECTED_TRIALS
        or len(key_trials) != EXPECTED_TRIALS
    ):
        raise ReviewError("trial manifest count changed")
    public_by_id = {}
    for trial in public_trials:
        if not isinstance(trial, dict) or set(trial) != {
            "trial_id",
            "provenance",
            "reference",
            "candidate",
        }:
            raise ReviewError("public trial fields changed")
        trial_id = trial["trial_id"]
        if not isinstance(trial_id, str) or trial_id in public_by_id:
            raise ReviewError("public trial identity is invalid or duplicated")
        reference = trial["reference"]
        candidate = trial["candidate"]
        if (
            not isinstance(reference, dict)
            or not isinstance(candidate, dict)
            or set(reference) != {"path"}
            or set(candidate) != {"path"}
            or not isinstance(reference["path"], str)
            or not isinstance(candidate["path"], str)
        ):
            raise ReviewError("public trial audio fields changed")
        public_by_id[trial_id] = trial
    manifest_files = {
        item["path"]: item
        for item in manifest["files"]
        if isinstance(item, dict) and set(item) == {"path", "bytes", "sha256"}
    }
    if len(manifest_files) != len(manifest["files"]):
        raise ReviewError("package manifest file records changed")
    cells: dict[tuple[int, int], list[tuple[int, str]]] = {}
    seen_key_ids = set()
    for trial in key_trials:
        if not isinstance(trial, dict) or set(trial) != {
            "trial_id",
            "provenance",
            "control",
            "reference",
            "candidate",
        }:
            raise ReviewError("unblinding trial fields changed")
        trial_id = trial["trial_id"]
        if not isinstance(trial_id, str):
            raise ReviewError("unblinding trial identity is invalid or duplicated")
        public_trial = public_by_id.get(trial_id)
        if public_trial is None or trial_id in seen_key_ids:
            raise ReviewError("unblinding trial identity is invalid or duplicated")
        seen_key_ids.add(trial_id)
        control = trial["control"]
        reference = trial["reference"]
        candidate = trial["candidate"]
        if (
            control not in CANDIDATE_CONTROLS
            or trial["provenance"] != public_trial["provenance"]
            or not isinstance(reference, dict)
            or not isinstance(candidate, dict)
            or set(reference) != {"path", "sha256"}
            or set(candidate) != {"path", "sha256"}
            or reference["path"] != public_trial["reference"]["path"]
            or candidate["path"] != public_trial["candidate"]["path"]
            or manifest_files.get(reference["path"], {}).get("sha256")
            != reference["sha256"]
            or manifest_files.get(candidate["path"], {}).get("sha256")
            != candidate["sha256"]
        ):
            raise ReviewError("unblinding trial mapping changed")
        provenance = trial["provenance"]
        try:
            cell = (provenance["lag_windows"], provenance["source"])
            slot = provenance["target_slot"]
        except (KeyError, TypeError) as error:
            raise ReviewError("unblinding trial provenance changed") from error
        cells.setdefault(cell, []).append((slot, control))
    expected_cells = {(lag, source) for lag in EXPECTED_LAGS for source in EXPECTED_SOURCES}
    if set(cells) != expected_cells:
        raise ReviewError("unblinding cell coverage changed")
    for assignments in cells.values():
        if (
            {slot for slot, _ in assignments} != set(range(TARGETS_PER_CELL))
            or {control for _, control in assignments} != set(CANDIDATE_CONTROLS)
        ):
            raise ReviewError("unblinding cell assignment is not balanced")


def prepare(args: argparse.Namespace) -> None:
    source_identity = verify_source_identity(args)
    report_path = Path(args.report).resolve()
    template_path = Path(args.template).resolve()
    output = Path(args.output).resolve()
    key_output = Path(args.key_output).resolve()
    custody_input = Path(args.custody_root)
    if custody_input.is_symlink():
        raise ReviewError("participant custody root must not be a symlink")
    custody_root = custody_input.resolve()
    if not custody_root.is_dir():
        raise ReviewError("participant custody root must already exist")
    if output.parent != custody_root:
        raise ReviewError("participant package must be a direct child of the custody root")
    if same_device(report_path, custody_root):
        raise ReviewError("participant package must use a different volume from source evidence")
    if key_output == custody_root or custody_root in key_output.parents:
        raise ReviewError("unblinding key must remain outside participant custody")
    if key_output.parent.is_symlink() or not key_output.parent.is_dir():
        raise ReviewError("unblinding key parent must be a regular directory")
    report_bytes = bounded_bytes(report_path, MAX_REPORT_BYTES, "listening report")
    expected_report = expected_report_sha256()
    if hashlib.sha256(report_bytes).hexdigest() != expected_report:
        raise ReviewError("listening report digest mismatch")
    report = json.loads(report_bytes)
    previews = report.get("donor_previews")
    if not isinstance(previews, list) or len(previews) != EXPECTED_TRIALS:
        raise ReviewError(f"listening report must contain {EXPECTED_TRIALS} donor previews")
    ordered = sorted(
        previews,
        key=lambda item: (item["lag_windows"], item["target_source"], item["target_slot"]),
    )
    coordinates = [
        (item["lag_windows"], item["target_source"], item["target_slot"])
        for item in ordered
    ]
    expected = [
        (lag, source, slot)
        for lag in EXPECTED_LAGS
        for source in EXPECTED_SOURCES
        for slot in range(TARGETS_PER_CELL)
    ]
    if coordinates != expected:
        raise ReviewError("listening report trial coverage changed")
    targets_by_source: dict[int, list[tuple[int, int]]] = {
        source: [] for source in EXPECTED_SOURCES
    }
    for preview in ordered:
        start = preview["target_start_frame"]
        end = preview["target_end_frame"]
        intervals = targets_by_source[preview["target_source"]]
        if (
            type(start) is not int
            or type(end) is not int
            or start < 0
            or end <= start
            or any(
                start < selected_end and selected_start < end
                for selected_start, selected_end in intervals
            )
        ):
            raise ReviewError("listening report target excerpts overlap across trials")
        intervals.append((start, end))
    if output.exists() or key_output.exists():
        raise ReviewError("review or key output already exists")
    staged_output = Path(
        tempfile.mkdtemp(prefix=f".{output.name}.staging-", dir=str(output.parent))
    )
    staged_key = Path(
        tempfile.mkdtemp(prefix=f".{key_output.name}.staging-", dir=str(key_output.parent))
    )
    staged_output.chmod(0o700)
    staged_key.chmod(0o700)
    published_output = False
    published_key = False
    try:
        expected_files: dict[str, ExpectedFile] = {}
        audio_dir = staged_output / "audio"
        audio_dir.mkdir()
        study_id = "sha256:" + expected_report
        secret = os.urandom(32)
        preparation_id = sha256_bytes(hmac.new(secret, b"preparation-id", hashlib.sha256).digest())
        public_trials = []
        key_trials = []
        pcm_owners: dict[str, str] = {}
        band_owners: dict[str, str] = {}
        for index, preview in enumerate(ordered, start=1):
            lag = preview["lag_windows"]
            source = preview["target_source"]
            slot = preview["target_slot"]
            cell_id = f"lag-{lag:02}-source-{source:02}"
            trial_id = f"{cell_id}-target-{slot:02}"
            controls = control_files(preview)
            reference_path = Path("audio") / f"trial-{index:02}-reference.wav"
            reference = copy_bound_wav(controls["original"], staged_output / reference_path)
            claim_pcm(pcm_owners, trial_id, reference)
            record_copied(expected_files, reference_path, reference)
            control = assignment_order(secret, cell_id)[slot]
            candidate_path = Path("audio") / f"trial-{index:02}-candidate.wav"
            candidate = copy_bound_wav(controls[control], staged_output / candidate_path)
            claim_pcm(pcm_owners, trial_id, candidate)
            claim_candidate_bands(band_owners, trial_id, candidate)
            record_copied(expected_files, candidate_path, candidate)
            provenance = {
                "lag_windows": lag,
                "distance_seconds": preview["distance_seconds"],
                "source": source,
                "target_slot": slot,
                "target_start_frame": preview["target_start_frame"],
                "target_end_frame": preview["target_end_frame"],
                "donor_start_frame": preview["donor_start_frame"],
                "donor_end_frame": preview["donor_end_frame"],
            }
            public_trials.append(
                {
                    "trial_id": trial_id,
                    "provenance": provenance,
                    "reference": {"path": reference_path.as_posix()},
                    "candidate": {"path": candidate_path.as_posix()},
                }
            )
            key_trials.append(
                {
                    "trial_id": trial_id,
                    "provenance": provenance,
                    "control": control,
                    "reference": {
                        "path": reference_path.as_posix(),
                        "sha256": reference.file_sha256,
                    },
                    "candidate": {
                        "path": candidate_path.as_posix(),
                        "sha256": candidate.file_sha256,
                    },
                }
            )
        public = {
            "schema_version": SCHEMA_VERSION,
            "study_id": study_id,
            "preparation_id": preparation_id,
            "trials": public_trials,
        }
        key = {
            "schema_version": SCHEMA_VERSION,
            "study_id": study_id,
            "preparation_id": preparation_id,
            "trials": key_trials,
        }
        write_expected(staged_output, Path("trials.json"), json_bytes(public), expected_files)
        schema = response_schema(
            study_id, preparation_id, [item["trial_id"] for item in public_trials]
        )
        write_expected(
            staged_output, Path("response.schema.json"), json_bytes(schema), expected_files
        )
        template = bounded_bytes(template_path, 256 * 1024, "listening HTML template").decode()
        marker = "__STUDY_JSON__"
        if template.count(marker) != 1:
            raise ReviewError("listening HTML template marker changed")
        embedded = json.dumps(public, separators=(",", ":")).replace("<", "\\u003c")
        review_bytes = template.replace(marker, embedded).encode()
        write_expected(staged_output, Path("review.html"), review_bytes, expected_files)
        verify_source_identity(args)
        completion_bytes = (preparation_id + "\n").encode()
        write_expected(staged_output, Path("completed"), completion_bytes, expected_files)
        manifest = package_manifest(
            staged_output, expected_files, study_id, preparation_id
        )
        manifest_bytes = json_bytes(manifest)
        key["package_manifest"] = manifest
        key["preparation_revision"] = args.source_revision
        key_path = staged_key / "unblinding-key.json"
        key_bytes = json_bytes(key)
        key_path.write_bytes(key_bytes)
        key_path.chmod(0o600)
        contract = {
            "schema_version": SCHEMA_VERSION,
            "study_id": study_id,
            "preparation_id": preparation_id,
            "preparation_revision": args.source_revision,
            "package_manifest_sha256": sha256_bytes(manifest_bytes),
            "key_sha256": sha256_bytes(key_bytes),
            "scorer_sha256": source_identity.scorer_sha256,
            "protocol_sha256": source_identity.protocol_sha256,
        }
        contract_bytes = json_bytes(contract)
        (staged_key / "listening-review-contract.generated.json").write_bytes(contract_bytes)
        key_completion = (contract["key_sha256"] + "\n").encode()
        (staged_key / "completed").write_bytes(key_completion)
        verify_source_identity(args)
        package_manifest(staged_output, expected_files, study_id, preparation_id)
        expected_key_files = {
            "unblinding-key.json": ExpectedFile(len(key_bytes), sha256_bytes(key_bytes)),
            "listening-review-contract.generated.json": ExpectedFile(
                len(contract_bytes), sha256_bytes(contract_bytes)
            ),
            "completed": ExpectedFile(len(key_completion), sha256_bytes(key_completion)),
        }
        package_manifest(staged_key, expected_key_files, study_id, preparation_id)
        verify_source_identity(args)
        if output.exists() or key_output.exists():
            raise ReviewError("review or key output appeared during preparation")
        staged_key.rename(key_output)
        published_key = True
        staged_output.rename(output)
        published_output = True
        print(f"review={output}")
        print(f"preparation_id={preparation_id}")
        print(f"package_manifest_sha256={contract['package_manifest_sha256']}")
        print(f"key_sha256={contract['key_sha256']}")
        print(f"trials={len(public_trials)} audio_files={EXPECTED_AUDIO_FILES}")
    except Exception:
        if published_output:
            (output / "failed").write_text("preparation failed\n", encoding="utf-8")
        if published_key:
            (key_output / "failed").write_text("preparation failed\n", encoding="utf-8")
        raise
    finally:
        if staged_output.exists():
            shutil.rmtree(staged_output)
        if staged_key.exists():
            shutil.rmtree(staged_key)


def verify_package(
    package: Path,
    key_path: Path,
    contract_path: Path,
    source_identity: SourceIdentity,
) -> tuple[dict[str, Any], dict[str, Any]]:
    key_root = key_path.parent
    package_failed = package / "failed"
    key_failed = key_root / "failed"
    if (
        package_failed.exists()
        or package_failed.is_symlink()
        or key_failed.exists()
        or key_failed.is_symlink()
    ):
        raise ReviewError("review package or unblinding key has a failure marker")
    contract = load_json(contract_path, 16 * 1024, "listening contract")
    expected_contract_fields = {
        "schema_version",
        "study_id",
        "preparation_id",
        "preparation_revision",
        "package_manifest_sha256",
        "key_sha256",
        "scorer_sha256",
        "protocol_sha256",
    }
    if not isinstance(contract, dict) or set(contract) != expected_contract_fields:
        raise ReviewError("listening contract fields changed")
    study_id = "sha256:" + expected_report_sha256()
    if contract["schema_version"] != SCHEMA_VERSION or contract["study_id"] != study_id:
        raise ReviewError("listening contract study identity mismatch")
    preparation_id = contract["preparation_id"]
    if not isinstance(preparation_id, str) or not preparation_id.startswith("sha256:"):
        raise ReviewError("listening contract preparation identity is invalid")
    if contract["scorer_sha256"] != source_identity.scorer_sha256:
        raise ReviewError("scorer changed after the listening contract was pinned")
    if contract["protocol_sha256"] != source_identity.protocol_sha256:
        raise ReviewError("protocol changed after the listening contract was pinned")
    key_bytes = bounded_bytes(key_path, 512 * 1024, "unblinding key")
    if contract["key_sha256"] != sha256_bytes(key_bytes):
        raise ReviewError("unblinding key digest mismatch")
    key_paths = list(key_root.iterdir())
    if any(path.is_symlink() for path in key_paths):
        raise ReviewError("unblinding key directory contains a symlink")
    key_files = {path.name for path in key_paths if path.is_file() and path.name != "failed"}
    if key_files != {
        "unblinding-key.json",
        "listening-review-contract.generated.json",
        "completed",
    }:
        raise ReviewError("unblinding key file set changed")
    key_completed = bounded_bytes(key_root / "completed", 256, "key completion marker")
    if key_completed.decode().strip() != contract["key_sha256"]:
        raise ReviewError("unblinding key completion identity mismatch")
    generated_contract = bounded_bytes(
        key_root / "listening-review-contract.generated.json",
        16 * 1024,
        "generated listening contract",
    )
    if generated_contract != json_bytes(contract):
        raise ReviewError("generated and tracked listening contracts differ")
    key = json.loads(key_bytes)
    if not isinstance(key, dict):
        raise ReviewError("unblinding key must be a JSON object")
    if (
        key.get("study_id") != study_id
        or key.get("preparation_id") != preparation_id
        or key.get("preparation_revision") != contract["preparation_revision"]
    ):
        raise ReviewError("unblinding key contract mismatch")
    manifest = key.get("package_manifest")
    if not isinstance(manifest, dict):
        raise ReviewError("unblinding key omitted the package manifest")
    manifest_bytes = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    if contract["package_manifest_sha256"] != sha256_bytes(manifest_bytes):
        raise ReviewError("package manifest trusted digest mismatch")
    files = manifest.get("files")
    if (
        not isinstance(files, list)
        or len(files) != EXPECTED_PACKAGE_FILES
        or manifest.get("study_id") != study_id
        or manifest.get("preparation_id") != preparation_id
    ):
        raise ReviewError("package manifest identity or file count changed")
    declared = {item.get("path") for item in files if isinstance(item, dict)}
    package_paths = list(package.rglob("*"))
    if any(path.is_symlink() for path in package_paths):
        raise ReviewError("review package contains a symlink")
    actual = {
        path.relative_to(package).as_posix()
        for path in package_paths
        if path.is_file() and path.name != "failed"
    }
    if len(declared) != len(files) or declared != actual:
        raise ReviewError("package file set changed")
    for item in files:
        relative = Path(item["path"])
        if relative.is_absolute() or ".." in relative.parts:
            raise ReviewError("package manifest path escaped the review root")
        limit = MAX_WAV_BYTES if relative.suffix == ".wav" else 512 * 1024
        data = bounded_bytes(package / relative, limit, "package file")
        if len(data) != item["bytes"] or sha256_bytes(data) != item["sha256"]:
            raise ReviewError(f"package file changed: {relative}")
    public = load_json(package / "trials.json", 256 * 1024, "trial manifest")
    if not isinstance(public, dict):
        raise ReviewError("public trial manifest must be a JSON object")
    completed = bounded_bytes(package / "completed", 256, "completion marker").decode().strip()
    if (
        completed != preparation_id
        or key.get("study_id") != public.get("study_id")
        or public.get("preparation_id") != preparation_id
    ):
        raise ReviewError("package study identity mismatch")
    validate_trial_mapping(public, key, manifest)
    return public, key


def validated_response(response: Any, public: dict[str, Any]) -> dict[str, dict[str, Any]]:
    if not isinstance(response, dict) or set(response) != {
        "schema_version",
        "study_id",
        "preparation_id",
        "listener_id",
        "trials",
    }:
        raise ReviewError("response root fields changed")
    if (
        response["schema_version"] != SCHEMA_VERSION
        or response["study_id"] != public["study_id"]
        or response["preparation_id"] != public["preparation_id"]
    ):
        raise ReviewError("response study identity mismatch")
    listener = response["listener_id"]
    if listener is not None and (not isinstance(listener, str) or len(listener) > 64):
        raise ReviewError("listener_id must be null or at most 64 characters")
    trials = response["trials"]
    if not isinstance(trials, list) or len(trials) != EXPECTED_TRIALS:
        raise ReviewError(f"response must contain {EXPECTED_TRIALS} trials")
    by_id = {}
    for trial in trials:
        if not isinstance(trial, dict) or set(trial) != {"trial_id", "rating", "notes"}:
            raise ReviewError("response trial fields changed")
        trial_id = trial["trial_id"]
        if trial_id in by_id:
            raise ReviewError("response contains a duplicate trial")
        rating = trial["rating"]
        if type(rating) is not int or not 1 <= rating <= 5:
            raise ReviewError("response rating must be an integer from 1 through 5")
        notes = trial["notes"]
        if not isinstance(notes, str) or len(notes) > 500:
            raise ReviewError("response notes must be at most 500 characters")
        by_id[trial_id] = trial
    expected = {trial["trial_id"] for trial in public["trials"]}
    if set(by_id) != expected:
        raise ReviewError("response trial coverage changed")
    return by_id


def summarize_control(values: list[tuple[int, int, int]]) -> dict[str, Any]:
    ratings = [rating for _, _, rating in values]
    by_source = {
        str(source): sum(
            rating >= 3 for _, item_source, rating in values if item_source == source
        )
        for source in EXPECTED_SOURCES
    }
    by_lag = {
        str(lag): sum(rating >= 3 for item_lag, _, rating in values if item_lag == lag)
        for lag in EXPECTED_LAGS
    }
    return {
        "ratings": ratings,
        "median": statistics.median(ratings),
        "plausible_count": sum(rating >= 3 for rating in ratings),
        "conflicting_count": sum(rating == 1 for rating in ratings),
        "plausible_by_source": by_source,
        "plausible_by_lag": by_lag,
    }


def donor_passes(summary: dict[str, Any]) -> bool:
    return (
        summary["plausible_count"] >= 10
        and summary["conflicting_count"] == 0
        and min(summary["plausible_by_source"].values()) >= 3
        and min(summary["plausible_by_lag"].values()) >= 2
    )


def identity_calibrates(summary: dict[str, Any]) -> bool:
    return summary["plausible_count"] >= 10 and summary["median"] >= 4


def score(args: argparse.Namespace) -> None:
    source_identity = verify_source_identity(args)
    package = Path(args.package).resolve()
    public, key = verify_package(
        package,
        Path(args.key).resolve(),
        Path(args.contract).resolve(),
        source_identity,
    )
    response = load_json(Path(args.response).resolve(), MAX_RESPONSE_BYTES, "listening response")
    by_id = validated_response(response, public)
    values = {control: [] for control in CANDIDATE_CONTROLS}
    for trial in key["trials"]:
        response_trial = by_id[trial["trial_id"]]
        lag = trial["provenance"]["lag_windows"]
        source = trial["provenance"]["source"]
        values[trial["control"]].append((lag, source, response_trial["rating"]))
    summaries = {control: summarize_control(items) for control, items in values.items()}
    identity = summaries["identity"]
    calibrated = identity_calibrates(identity)
    accepted = []
    if calibrated:
        for control in ("donor_high", "donor_high_mid_high"):
            if donor_passes(summaries[control]):
                accepted.append(control)
    result = {
        "schema_version": SCHEMA_VERSION,
        "study_id": public["study_id"],
        "preparation_id": public["preparation_id"],
        "listener_id": response["listener_id"],
        "calibrated": calibrated,
        "decision": "accept" if accepted else ("reject" if calibrated else "invalid_review"),
        "accepted_controls": accepted,
        "criteria": {
            "identity_calibration": "at least 10/12 ratings >= 3 and median >= 4",
            "donor_acceptance": (
                "at least 10/12 ratings >= 3, no rating 1, at least 3/4 "
                "plausible per source, and at least 2/3 plausible per lag"
            ),
        },
        "summaries": summaries,
    }
    verify_source_identity(args)
    print(json.dumps(result, indent=2, sort_keys=True))


def parser() -> argparse.ArgumentParser:
    root = argparse.ArgumentParser()
    commands = root.add_subparsers(dest="command", required=True)
    prepare_command = commands.add_parser("prepare")
    prepare_command.add_argument("--report", required=True)
    prepare_command.add_argument("--template", required=True)
    prepare_command.add_argument("--protocol", required=True)
    prepare_command.add_argument("--expected-scorer-sha256", required=True)
    prepare_command.add_argument("--expected-protocol-sha256", required=True)
    prepare_command.add_argument("--custody-root", required=True)
    prepare_command.add_argument("--output", required=True)
    prepare_command.add_argument("--key-output", required=True)
    prepare_command.add_argument("--source-revision", required=True)
    prepare_command.set_defaults(run=prepare)
    score_command = commands.add_parser("score")
    score_command.add_argument("--package", required=True)
    score_command.add_argument("--key", required=True)
    score_command.add_argument("--contract", required=True)
    score_command.add_argument("--protocol", required=True)
    score_command.add_argument("--expected-scorer-sha256", required=True)
    score_command.add_argument("--expected-protocol-sha256", required=True)
    score_command.add_argument("--response", required=True)
    score_command.set_defaults(run=score)
    return root


def main() -> int:
    args = parser().parse_args()
    try:
        args.run(args)
    except (OSError, ReviewError, KeyError, TypeError, ValueError) as error:
        print(f"listening review failed: {error}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
