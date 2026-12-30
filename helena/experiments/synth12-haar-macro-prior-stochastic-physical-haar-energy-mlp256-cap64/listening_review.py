#!/usr/bin/env python3
"""Prepare and score the cap-64 stochastic continuation listening review."""

from __future__ import annotations

import argparse
import hashlib
import hmac
import io
import json
import os
import shutil
import stat
import statistics
import struct
import tempfile
import wave
from dataclasses import dataclass
from pathlib import Path
from typing import Any

REPORT_SHA256 = "9e86ae2fc2fd9944afe05e5a18e4f0e76abdd4495e6b48aa4763db27d9b90c73"
TOPOLOGY = "stochastic_physical_haar_energy_mlp256_cap64_v1"
CHECKPOINT_WEIGHTS = "sha256:a9a079b17277d76f67a229f85b2ea87a7ce6ecc72ac8b757513fc57e841b12a7"
SEEDS = (101, 211, 307, 401, 503, 601, 701, 809)
SOURCES = (0, 1, 2)
BLOCK = 1
CONTEXT_FRAMES = 163_840
EXCERPT_FRAMES = 196_608
SAMPLE_RATE = 48_000
CHANNELS = 2
SCHEMA = 1
MAX_REPORT = 1024 * 1024
MAX_WAV = 2 * 1024 * 1024
MAX_RESPONSE = 256 * 1024
CONTROLS = (
    "macro-context",
    "direct-baseline-autoregressive",
    *(f"prior-seed-{seed}" for seed in SEEDS),
)


class ReviewError(Exception):
    """An invalid review input or artifact."""


@dataclass(frozen=True)
class FileIdentity:
    size: int
    sha256: str


def digest(data: bytes) -> str:
    return "sha256:" + hashlib.sha256(data).hexdigest()


def json_bytes(value: Any) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def bounded_file(path: Path, limit: int, kind: str) -> tuple[bytes, os.stat_result]:
    flags = (
        os.O_RDONLY
        | os.O_NONBLOCK
        | getattr(os, "O_CLOEXEC", 0)
        | getattr(os, "O_NOFOLLOW", 0)
    )
    try:
        descriptor = os.open(path, flags)
    except OSError as error:
        raise ReviewError(f"{kind} is not a regular file: {path}") from error
    try:
        metadata = os.fstat(descriptor)
        if not stat.S_ISREG(metadata.st_mode):
            raise ReviewError(f"{kind} is not a regular file: {path}")
        if metadata.st_size > limit:
            raise ReviewError(f"{kind} exceeds {limit} bytes: {path}")
        with os.fdopen(descriptor, "rb", closefd=False) as reader:
            data = reader.read(limit + 1)
        if len(data) > limit:
            raise ReviewError(f"{kind} exceeds {limit} bytes: {path}")
        return data, metadata
    finally:
        os.close(descriptor)


def bounded(path: Path, limit: int, kind: str) -> bytes:
    return bounded_file(path, limit, kind)[0]


def checked_path(value: str | os.PathLike[str], kind: str) -> Path:
    path = Path(os.path.abspath(os.fspath(value)))
    for component in (*reversed(path.parents), path):
        try:
            metadata = component.lstat()
        except FileNotFoundError:
            continue
        if stat.S_ISLNK(metadata.st_mode):
            raise ReviewError(f"{kind} traverses a symlink: {component}")
    return path


def decode_json(data: bytes, kind: str) -> Any:
    try:
        return json.loads(data)
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ReviewError(f"invalid {kind}: {error}") from error


def load_json(path: Path, limit: int, kind: str) -> Any:
    return decode_json(bounded(path, limit, kind), kind)


def source_identity(protocol: Path) -> tuple[str, str]:
    return (
        digest(
            bounded(
                checked_path(__file__, "scorer"),
                512 * 1024,
                "scorer",
            )
        ),
        digest(bounded(checked_path(protocol, "protocol"), 256 * 1024, "protocol")),
    )


def require_source_identity(args: argparse.Namespace, protocol: Path) -> tuple[str, str]:
    identity = source_identity(protocol)
    if identity != (
        args.expected_scorer_sha256,
        args.expected_protocol_sha256,
    ):
        raise ReviewError("verified source snapshot identity changed")
    return identity


def same_device(left: Path, right: Path) -> bool:
    return left.stat().st_dev == right.stat().st_dev


def device_of(path: Path) -> int:
    return path.stat().st_dev


def source_device_matches(metadata: os.stat_result, custody_device: int) -> bool:
    return metadata.st_dev == custody_device


def require_custody_device(path: Path, expected: int, kind: str) -> None:
    if device_of(path) != expected:
        raise ReviewError(f"{kind} left the authenticated custody volume")


def require_custody_boundary(
    package: Path,
    key_path: Path,
    ensemble_package: Path | None = None,
) -> None:
    custody = package.parent
    key_root = key_path.parent
    if key_root == custody or custody in key_root.parents:
        raise ReviewError("private key must remain outside participant custody")
    if ensemble_package is not None and ensemble_package.parent != custody:
        raise ReviewError("ensemble package must share participant custody")


def read_wave(data: bytes) -> tuple[wave._wave_params, bytes]:
    try:
        with wave.open(io.BytesIO(data), "rb") as reader:
            params = reader.getparams()
            frames = reader.readframes(params.nframes)
    except (wave.Error, EOFError) as error:
        raise ReviewError(f"invalid preview WAV: {error}") from error
    if (
        params.nchannels != CHANNELS
        or params.sampwidth != 2
        or params.framerate != SAMPLE_RATE
        or params.nframes != EXCERPT_FRAMES
        or params.comptype != "NONE"
    ):
        raise ReviewError("preview WAV layout changed")
    return params, frames


def wave_bytes(params: wave._wave_params, frames: bytes) -> bytes:
    output = io.BytesIO()
    with wave.open(output, "wb") as writer:
        writer.setparams(params)
        writer.writeframes(frames)
    return output.getvalue()


def anonymize(data: bytes, suffix_only: bool) -> tuple[bytes, str]:
    params, frames = read_wave(data)
    pcm = frames
    output_params = params
    if suffix_only:
        frame_bytes = params.nchannels * params.sampwidth
        pcm = frames[CONTEXT_FRAMES * frame_bytes :]
        output_params = params._replace(nframes=EXCERPT_FRAMES - CONTEXT_FRAMES)
    canonical = wave_bytes(output_params, pcm)
    junk = os.urandom(16)
    body = canonical[12:]
    copied = (
        b"RIFF"
        + struct.pack("<I", len(body) + len(junk) + 12)
        + b"WAVEJUNK"
        + struct.pack("<I", len(junk))
        + junk
        + body
    )
    with wave.open(io.BytesIO(copied), "rb") as reader:
        if (
            reader.getparams() != output_params
            or reader.readframes(output_params.nframes) != pcm
        ):
            raise ReviewError("WAV anonymization changed decoded PCM")
    layout = struct.pack(
        "<IIIII",
        output_params.nchannels,
        output_params.sampwidth,
        output_params.framerate,
        output_params.nframes,
        len(pcm),
    )
    return copied, digest(layout + pcm)


def ordered(secret: bytes, label: str, values: tuple[str, ...]) -> list[str]:
    return sorted(
        values,
        key=lambda value: hmac.new(
            secret, f"{label}\0{value}".encode(), hashlib.sha256
        ).digest(),
    )


def expected_previews(report: Any) -> dict[int, dict[str, Any]]:
    if not isinstance(report, dict):
        raise ReviewError("evaluation report must be an object")
    if (
        report.get("topology", {}).get("topology") != TOPOLOGY
        or report.get("checkpoint_weights") != CHECKPOINT_WEIGHTS
        or tuple(report.get("sample_seeds", ())) != SEEDS
        or report.get("excerpt_samples") != EXCERPT_FRAMES
        or report.get("context_tokens") != 160
        or report.get("target_tokens") != 32
        or report.get("sample_rate") != SAMPLE_RATE
        or report.get("channels") != CHANNELS
    ):
        raise ReviewError("evaluation report identity changed")
    selected: dict[int, dict[str, Any]] = {}
    for preview in report.get("previews", ()):
        if not isinstance(preview, dict):
            raise ReviewError("evaluation preview is invalid")
        source = preview.get("source_index")
        block = preview.get("block_index")
        if source in SOURCES and block == BLOCK:
            if source in selected:
                raise ReviewError("selected source/block cell is duplicated")
            files = preview.get("files")
            if not isinstance(files, list):
                raise ReviewError("preview file list is missing")
            by_control = {
                item.get("control"): item for item in files if isinstance(item, dict)
            }
            required = {"original", *CONTROLS}
            if not required.issubset(by_control):
                raise ReviewError("selected preview controls changed")
            selected[source] = {**preview, "by_control": by_control}
    if set(selected) != set(SOURCES):
        raise ReviewError("selected source/block coverage changed")
    return selected


def source_wav(item: dict[str, Any], custody_device: int) -> bytes:
    path = checked_path(item.get("path", ""), "source WAV")
    data, metadata = bounded_file(path, MAX_WAV, "source WAV")
    if source_device_matches(metadata, custody_device):
        raise ReviewError("participant custody must differ from every source WAV")
    if digest(data) != item.get("sha256"):
        raise ReviewError(f"source WAV digest mismatch: {path}")
    read_wave(data)
    return data


def write_file(
    root: Path,
    relative: str,
    data: bytes,
    identities: dict[str, FileIdentity],
) -> None:
    if relative in identities:
        raise ReviewError(f"duplicate package path: {relative}")
    path = root / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    identities[relative] = FileIdentity(len(data), digest(data))


def bounded_tree_files(
    root: Path,
    allowed_files: set[str],
    kind: str,
) -> set[str]:
    allowed_directories = {
        parent.as_posix()
        for relative in allowed_files
        for parent in Path(relative).parents
        if parent != Path(".")
    }
    entry_limit = len(allowed_files) + len(allowed_directories)
    depth_limit = max(
        (len(Path(relative).parts) for relative in allowed_files),
        default=0,
    )
    actual = set()
    entries_seen = 0
    pending = [(root, Path("."))]
    while pending:
        directory, relative_root = pending.pop()
        try:
            entries = os.scandir(directory)
        except OSError as error:
            raise ReviewError(f"{kind} cannot be traversed") from error
        with entries:
            for entry in entries:
                entries_seen += 1
                if entries_seen > entry_limit:
                    raise ReviewError(f"{kind} entry budget exceeded")
                relative = (
                    Path(entry.name)
                    if relative_root == Path(".")
                    else relative_root / entry.name
                )
                relative_text = relative.as_posix()
                if len(relative.parts) > depth_limit:
                    raise ReviewError(f"{kind} depth budget exceeded")
                if entry.is_symlink():
                    raise ReviewError(f"{kind} contains a symlink")
                if entry.is_file(follow_symlinks=False):
                    if relative_text not in allowed_files:
                        raise ReviewError(f"{kind} contains an unexpected file")
                    actual.add(relative_text)
                elif entry.is_dir(follow_symlinks=False):
                    if relative_text not in allowed_directories:
                        raise ReviewError(f"{kind} contains an unexpected directory")
                    pending.append((Path(entry.path), relative))
                else:
                    raise ReviewError(f"{kind} contains a non-regular entry")
    return actual


def manifest(
    root: Path,
    identities: dict[str, FileIdentity],
    study_id: str,
    preparation_id: str,
) -> dict[str, Any]:
    actual = bounded_tree_files(root, set(identities), "package")
    if actual != set(identities):
        raise ReviewError("package file set changed")
    files = []
    for relative, identity in sorted(identities.items()):
        data = bounded(root / relative, MAX_WAV if relative.endswith(".wav") else 512 * 1024, "package file")
        if len(data) != identity.size or digest(data) != identity.sha256:
            raise ReviewError(f"package file changed: {relative}")
        files.append({"path": relative, "bytes": identity.size, "sha256": identity.sha256})
    return {
        "schema_version": SCHEMA,
        "study_id": study_id,
        "preparation_id": preparation_id,
        "files": files,
    }


def review_html(study: dict[str, Any]) -> bytes:
    embedded = json.dumps(study, separators=(",", ":")).replace("<", "\\u003c")
    return HTML.replace("__STUDY_JSON__", embedded).replace(
        "__PHASE__", study["phase"]
    ).encode()


def prepare(args: argparse.Namespace) -> None:
    protocol = checked_path(args.protocol, "protocol")
    scorer_sha, protocol_sha = require_source_identity(args, protocol)
    report_path = checked_path(args.report, "evaluation report")
    report_data = bounded(report_path, MAX_REPORT, "evaluation report")
    if hashlib.sha256(report_data).hexdigest() != REPORT_SHA256:
        raise ReviewError("evaluation report digest mismatch")
    previews = expected_previews(json.loads(report_data))
    custody = checked_path(args.custody_root, "custody root")
    output = checked_path(args.output, "participant package")
    key_output = checked_path(args.key_output, "private key")
    if not custody.is_dir() or output.parent != custody:
        raise ReviewError("participant package must be a direct child of custody root")
    if same_device(report_path, custody):
        raise ReviewError("participant custody must use another volume")
    custody_device = device_of(custody)
    if key_output == custody or custody in key_output.parents:
        raise ReviewError("private key must remain outside participant custody")
    if key_output.parent.is_symlink() or not key_output.parent.is_dir():
        raise ReviewError("private key parent is invalid")
    if output.exists() or key_output.exists():
        raise ReviewError("review package or key already exists")

    staged = Path(tempfile.mkdtemp(prefix=f".{output.name}.staging-", dir=output.parent))
    staged_key = Path(tempfile.mkdtemp(prefix=f".{key_output.name}.staging-", dir=key_output.parent))
    staged.chmod(0o700)
    staged_key.chmod(0o700)
    published = [False, False]
    try:
        secret = os.urandom(32)
        study_id = "sha256:" + REPORT_SHA256
        preparation_id = digest(hmac.new(secret, b"preparation", hashlib.sha256).digest())
        quality_identities: dict[str, FileIdentity] = {}
        ensemble_identities: dict[str, FileIdentity] = {}
        quality_key = []
        quality_public = []
        ensembles_key = []
        ensembles_public = []
        deferred = staged_key / "deferred-ensemble"
        deferred.mkdir()

        quality_coordinates = tuple(
            f"{source}:{control}" for source in SOURCES for control in CONTROLS
        )
        quality_order = ordered(secret, "quality", quality_coordinates)
        for source in SOURCES:
            original = source_wav(
                previews[source]["by_control"]["original"],
                custody_device,
            )
            copied, _ = anonymize(original, False)
            write_file(
                staged,
                f"audio/reference-{source + 1:02}.wav",
                copied,
                quality_identities,
            )
        for index, coordinate in enumerate(quality_order, start=1):
            source_text, control = coordinate.split(":", 1)
            source = int(source_text)
            data = source_wav(
                previews[source]["by_control"][control],
                custody_device,
            )
            copied, _ = anonymize(data, False)
            relative = f"audio/candidate-{index:02}.wav"
            write_file(staged, relative, copied, quality_identities)
            trial_id = f"quality-{index:02}"
            quality_public.append(
                {
                    "trial_id": trial_id,
                    "reference": f"audio/reference-{source + 1:02}.wav",
                    "candidate": relative,
                    "suffix_start_seconds": CONTEXT_FRAMES / SAMPLE_RATE,
                }
            )
            quality_key.append(
                {
                    "trial_id": trial_id,
                    "source": source,
                    "block": BLOCK,
                    "control": control,
                    "source_sha256": previews[source]["by_control"][control]["sha256"],
                }
            )

        for source in SOURCES:
            ensemble_id = f"ensemble-{source + 1:02}"
            clips_public = []
            clips_key = []
            seed_controls = tuple(f"prior-seed-{seed}" for seed in SEEDS)
            for index, control in enumerate(ordered(secret, ensemble_id, seed_controls), start=1):
                data = source_wav(
                    previews[source]["by_control"][control],
                    custody_device,
                )
                copied, _ = anonymize(data, True)
                relative = f"ensemble/{ensemble_id}-clip-{index:02}.wav"
                write_file(deferred, relative, copied, ensemble_identities)
                clips_public.append(relative)
                clips_key.append(
                    {
                        "path": relative,
                        "seed": int(control.removeprefix("prior-seed-")),
                        "source_sha256": previews[source]["by_control"][control]["sha256"],
                    }
                )
            ensembles_public.append({"ensemble_id": ensemble_id, "clips": clips_public})
            ensembles_key.append(
                {"ensemble_id": ensemble_id, "source": source, "block": BLOCK, "clips": clips_key}
            )

        quality_study = {
            "schema_version": SCHEMA,
            "study_id": study_id,
            "preparation_id": preparation_id,
            "phase": "quality",
            "quality_trials": quality_public,
        }
        ensemble_study = {
            "schema_version": SCHEMA,
            "study_id": study_id,
            "preparation_id": preparation_id,
            "phase": "ensemble",
            "ensembles": ensembles_public,
        }
        write_file(
            staged,
            "study.json",
            json_bytes(quality_study),
            quality_identities,
        )
        write_file(
            staged,
            "review.html",
            review_html(quality_study),
            quality_identities,
        )
        write_file(
            staged,
            "completed",
            (preparation_id + "\n").encode(),
            quality_identities,
        )
        write_file(
            deferred,
            "study.json",
            json_bytes(ensemble_study),
            ensemble_identities,
        )
        write_file(
            deferred,
            "review.html",
            review_html(ensemble_study),
            ensemble_identities,
        )
        write_file(
            deferred,
            "completed",
            (preparation_id + "\n").encode(),
            ensemble_identities,
        )
        quality_manifest = manifest(
            staged,
            quality_identities,
            study_id,
            preparation_id,
        )
        ensemble_manifest = manifest(
            deferred,
            ensemble_identities,
            study_id,
            preparation_id,
        )
        key = {
            "schema_version": SCHEMA,
            "study_id": study_id,
            "preparation_id": preparation_id,
            "preparation_revision": args.source_revision,
            "custody_device": custody_device,
            "quality_trials": quality_key,
            "ensembles": ensembles_key,
            "quality_package_manifest": quality_manifest,
            "ensemble_package_manifest": ensemble_manifest,
        }
        key_data = json_bytes(key)
        key_sha = digest(key_data)
        contract = {
            "schema_version": SCHEMA,
            "study_id": study_id,
            "preparation_id": preparation_id,
            "preparation_revision": args.source_revision,
            "custody_device": custody_device,
            "quality_package_manifest_sha256": digest(json_bytes(quality_manifest)),
            "ensemble_package_manifest_sha256": digest(json_bytes(ensemble_manifest)),
            "key_sha256": key_sha,
            "scorer_sha256": scorer_sha,
            "protocol_sha256": protocol_sha,
        }
        (staged_key / "unblinding-key.json").write_bytes(key_data)
        (staged_key / "unblinding-key.json").chmod(0o600)
        (staged_key / "listening-review-contract.generated.json").write_bytes(json_bytes(contract))
        (staged_key / "completed").write_text(key_sha + "\n")
        if require_source_identity(args, protocol) != (scorer_sha, protocol_sha):
            raise ReviewError("scorer or protocol changed during preparation")
        if output.exists() or key_output.exists():
            raise ReviewError("review package or key appeared during preparation")
        staged_key.rename(key_output)
        published[1] = True
        staged.rename(output)
        published[0] = True
        print(json.dumps(contract, indent=2, sort_keys=True))
    except Exception:
        if published[0]:
            (output / "failed").write_text("preparation failed\n")
        if published[1]:
            (key_output / "failed").write_text("preparation failed\n")
        raise
    finally:
        if staged.exists():
            shutil.rmtree(staged)
        if staged_key.exists():
            shutil.rmtree(staged_key)


def verify_manifest(
    root: Path,
    manifest_value: Any,
    kind: str,
) -> dict[str, Any]:
    if root.is_symlink() or not root.is_dir():
        raise ReviewError(f"{kind} is not a regular directory")
    if (root / "failed").exists() or (root / "failed").is_symlink():
        raise ReviewError(f"{kind} has a failure marker")
    if not isinstance(manifest_value, dict) or set(manifest_value) != {
        "schema_version",
        "study_id",
        "preparation_id",
        "files",
    }:
        raise ReviewError(f"{kind} manifest is invalid")
    files = manifest_value["files"]
    if not isinstance(files, list):
        raise ReviewError(f"{kind} manifest file list is invalid")
    declared = set()
    for item in files:
        if not isinstance(item, dict) or set(item) != {"path", "bytes", "sha256"}:
            raise ReviewError(f"{kind} manifest entry is invalid")
        relative_text = item["path"]
        if (
            not isinstance(relative_text, str)
            or not relative_text
            or type(item["bytes"]) is not int
            or item["bytes"] < 0
            or not isinstance(item["sha256"], str)
        ):
            raise ReviewError(f"{kind} manifest value is invalid")
        relative = Path(relative_text)
        if relative.is_absolute() or ".." in relative.parts or relative_text in declared:
            raise ReviewError(f"{kind} manifest path is invalid")
        declared.add(relative_text)
    actual = bounded_tree_files(root, declared, kind)
    if declared != actual:
        raise ReviewError(f"{kind} file set changed")
    verified: dict[str, bytes] = {}
    for item in files:
        relative = Path(item["path"])
        data = bounded(
            root / relative,
            MAX_WAV if relative.suffix == ".wav" else 512 * 1024,
            f"{kind} file",
        )
        if len(data) != item["bytes"] or digest(data) != item["sha256"]:
            raise ReviewError(f"{kind} file changed: {relative}")
        verified[item["path"]] = data
    study_data = verified.get("study.json")
    completed_data = verified.get("completed")
    if study_data is None or completed_data is None:
        raise ReviewError(f"{kind} required files are missing")
    public = decode_json(study_data, f"{kind} study")
    if (
        not isinstance(public, dict)
        or public.get("schema_version") != SCHEMA
        or public.get("study_id") != manifest_value["study_id"]
        or public.get("preparation_id") != manifest_value["preparation_id"]
        or completed_data.decode().strip() != manifest_value["preparation_id"]
    ):
        raise ReviewError(f"{kind} identity mismatch")
    return public


def verify_preparation(
    package: Path,
    key_path: Path,
    contract_path: Path,
    protocol: Path,
    args: argparse.Namespace,
    *,
    committed: bool,
    ensemble_committed: bool = False,
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any], dict[str, Any]]:
    scorer_sha, protocol_sha = require_source_identity(args, protocol)
    contract = load_json(contract_path, 16 * 1024, "tracked contract")
    expected_fields = {
        "schema_version", "study_id", "preparation_id", "preparation_revision",
        "custody_device",
        "quality_package_manifest_sha256", "ensemble_package_manifest_sha256",
        "key_sha256", "scorer_sha256", "protocol_sha256",
    }
    if not isinstance(contract, dict) or set(contract) != expected_fields:
        raise ReviewError("tracked contract fields changed")
    if (
        contract["schema_version"] != SCHEMA
        or contract["study_id"] != "sha256:" + REPORT_SHA256
        or not isinstance(contract["preparation_id"], str)
        or not contract["preparation_id"].startswith("sha256:")
        or type(contract["custody_device"]) is not int
        or contract["custody_device"] < 0
        or contract["scorer_sha256"] != scorer_sha
        or contract["protocol_sha256"] != protocol_sha
    ):
        raise ReviewError("tracked contract identity changed")
    if (package / "failed").exists() or (key_path.parent / "failed").exists():
        raise ReviewError("review package or key has a failure marker")
    if committed and (
        (key_path.parent / "quality-commitment" / "failed").exists()
        or (key_path.parent / "quality-commitment" / "failed").is_symlink()
    ):
        raise ReviewError("quality commitment has a failure marker")
    if ensemble_committed and (
        (key_path.parent / "ensemble-commitment" / "failed").exists()
        or (key_path.parent / "ensemble-commitment" / "failed").is_symlink()
    ):
        raise ReviewError("ensemble commitment has a failure marker")
    key_root = key_path.parent
    if key_root.is_symlink() or not key_root.is_dir():
        raise ReviewError("private key directory is invalid")
    key_data = bounded(key_path, 512 * 1024, "unblinding key")
    if digest(key_data) != contract["key_sha256"]:
        raise ReviewError("unblinding key digest mismatch")
    key = decode_json(key_data, "unblinding key")
    if not isinstance(key, dict):
        raise ReviewError("unblinding key is invalid")
    quality_manifest = key.get("quality_package_manifest")
    ensemble_manifest = key.get("ensemble_package_manifest")
    deferred_files = (
        ensemble_manifest.get("files")
        if isinstance(ensemble_manifest, dict)
        else None
    )
    if not isinstance(deferred_files, list):
        raise ReviewError("deferred ensemble manifest is invalid")
    expected_key_files = {
        "unblinding-key.json",
        "listening-review-contract.generated.json",
        "completed",
        *(
            f"deferred-ensemble/{item.get('path')}"
            for item in deferred_files
            if isinstance(item, dict)
        ),
    }
    if committed:
        expected_key_files.update(
            {
                "quality-commitment/response.json",
                "quality-commitment/listening-quality-contract.generated.json",
                "quality-commitment/completed",
            }
        )
    if ensemble_committed:
        expected_key_files.update(
            {
                "ensemble-commitment/response.json",
                "ensemble-commitment/listening-ensemble-contract.generated.json",
                "ensemble-commitment/completed",
            }
        )
    actual_key_files = bounded_tree_files(
        key_root,
        expected_key_files,
        "private key directory",
    )
    if actual_key_files != expected_key_files:
        raise ReviewError("private key file set changed")
    if bounded(
        key_root / "listening-review-contract.generated.json",
        16 * 1024,
        "generated contract",
    ) != json_bytes(contract):
        raise ReviewError("generated and tracked contracts differ")
    if (
        bounded(key_root / "completed", 256, "key completion marker")
        .decode()
        .strip()
        != contract["key_sha256"]
    ):
        raise ReviewError("private key completion identity mismatch")
    if (
        digest(json_bytes(quality_manifest))
        != contract["quality_package_manifest_sha256"]
        or digest(json_bytes(ensemble_manifest))
        != contract["ensemble_package_manifest_sha256"]
    ):
        raise ReviewError("package manifest digest mismatch")
    if (
        key.get("study_id") != contract["study_id"]
        or key.get("preparation_id") != contract["preparation_id"]
        or key.get("preparation_revision") != contract["preparation_revision"]
        or key.get("custody_device") != contract["custody_device"]
    ):
        raise ReviewError("key and contract identity mismatch")
    require_custody_device(
        package,
        contract["custody_device"],
        "quality package",
    )
    public = verify_manifest(package, quality_manifest, "quality package")
    deferred_public = verify_manifest(
        key_root / "deferred-ensemble",
        ensemble_manifest,
        "deferred ensemble package",
    )
    if (
        set(public) != {
            "schema_version",
            "study_id",
            "preparation_id",
            "phase",
            "quality_trials",
        }
        or public.get("phase") != "quality"
        or set(deferred_public) != {
            "schema_version",
            "study_id",
            "preparation_id",
            "phase",
            "ensembles",
        }
        or deferred_public.get("phase") != "ensemble"
    ):
        raise ReviewError("review phase boundary changed")
    return public, deferred_public, key, contract


def checked_quality_response(response: Any, public: dict[str, Any]) -> dict[str, Any]:
    fields = {
        "schema_version", "study_id", "preparation_id", "listener_id",
        "quality_trials",
    }
    if not isinstance(response, dict) or set(response) != fields:
        raise ReviewError("response fields changed")
    if (
        response["schema_version"] != SCHEMA
        or response["study_id"] != public["study_id"]
        or response["preparation_id"] != public["preparation_id"]
        or not (
            response["listener_id"] is None
            or isinstance(response["listener_id"], str)
            and len(response["listener_id"]) <= 64
        )
    ):
        raise ReviewError("response identity is invalid")
    expected_quality = {item["trial_id"] for item in public["quality_trials"]}
    quality = response["quality_trials"]
    if not isinstance(quality, list):
        raise ReviewError("response ratings are invalid")
    quality_by_id = {}
    for item in quality:
        if not isinstance(item, dict) or set(item) != {
            "trial_id", "plausibility", "adherence", "severity", "notes"
        }:
            raise ReviewError("quality response fields changed")
        if (
            type(item["plausibility"]) is not int
            or not 1 <= item["plausibility"] <= 5
            or type(item["adherence"]) is not int
            or not 1 <= item["adherence"] <= 5
            or type(item["severity"]) is not int
            or not 0 <= item["severity"] <= 4
            or not isinstance(item["notes"], str)
            or len(item["notes"]) > 500
            or not isinstance(item["trial_id"], str)
            or item["trial_id"] in quality_by_id
        ):
            raise ReviewError("quality response value is invalid")
        quality_by_id[item["trial_id"]] = item
    if set(quality_by_id) != expected_quality:
        raise ReviewError("quality response coverage changed")
    return {
        "listener_id": response["listener_id"],
        "quality": quality_by_id,
    }


def checked_ensemble_response(response: Any, public: dict[str, Any]) -> dict[str, Any]:
    fields = {
        "schema_version",
        "study_id",
        "preparation_id",
        "listener_id",
        "ensembles",
    }
    if not isinstance(response, dict) or set(response) != fields:
        raise ReviewError("ensemble response fields changed")
    if (
        response["schema_version"] != SCHEMA
        or response["study_id"] != public["study_id"]
        or response["preparation_id"] != public["preparation_id"]
        or not (
            response["listener_id"] is None
            or isinstance(response["listener_id"], str)
            and len(response["listener_id"]) <= 64
        )
    ):
        raise ReviewError("ensemble response identity is invalid")
    expected_ensembles = {item["ensemble_id"] for item in public["ensembles"]}
    ensembles = response["ensembles"]
    if not isinstance(ensembles, list):
        raise ReviewError("ensemble response ratings are invalid")
    ensemble_by_id = {}
    for item in ensembles:
        if not isinstance(item, dict) or set(item) != {"ensemble_id", "diversity", "notes"}:
            raise ReviewError("ensemble response fields changed")
        if (
            type(item["diversity"]) is not int
            or not 1 <= item["diversity"] <= 5
            or not isinstance(item["notes"], str)
            or len(item["notes"]) > 500
            or not isinstance(item["ensemble_id"], str)
            or item["ensemble_id"] in ensemble_by_id
        ):
            raise ReviewError("ensemble response value is invalid")
        ensemble_by_id[item["ensemble_id"]] = item
    if set(ensemble_by_id) != expected_ensembles:
        raise ReviewError("ensemble response coverage changed")
    return {
        "listener_id": response["listener_id"],
        "ensembles": ensemble_by_id,
    }


def calibration_passes(
    quality: dict[str, Any],
    key: dict[str, Any],
) -> bool:
    mapping = {item["trial_id"]: item for item in key["quality_trials"]}
    calibration = [
        rating
        for trial_id, rating in quality["quality"].items()
        if mapping[trial_id]["control"] == "macro-context"
    ]
    return len(calibration) == len(SOURCES) and all(
        row["plausibility"] >= 4
        and row["adherence"] >= 4
        and row["severity"] <= 1
        for row in calibration
    )


def quality_contract_fields(
    preparation_contract: dict[str, Any],
    response_data: bytes,
    calibration_valid: bool,
) -> dict[str, Any]:
    return {
        "schema_version": SCHEMA,
        "study_id": preparation_contract["study_id"],
        "preparation_id": preparation_contract["preparation_id"],
        "preparation_contract_sha256": digest(json_bytes(preparation_contract)),
        "quality_response_sha256": digest(response_data),
        "calibration_valid": calibration_valid,
        "ensemble_package_manifest_sha256": preparation_contract[
            "ensemble_package_manifest_sha256"
        ],
    }


def commit_quality(args: argparse.Namespace) -> None:
    package = checked_path(args.package, "quality package")
    key_path = checked_path(args.key, "private key")
    contract_path = checked_path(args.contract, "tracked contract")
    protocol = checked_path(args.protocol, "protocol")
    response_path = checked_path(args.response, "quality response")
    require_custody_boundary(package, key_path)
    initial_source_identity = require_source_identity(args, protocol)
    public, _, key, preparation_contract = verify_preparation(
        package,
        key_path,
        contract_path,
        protocol,
        args,
        committed=False,
    )
    raw_response = load_json(response_path, MAX_RESPONSE, "response")
    response = checked_quality_response(raw_response, public)
    response_data = json_bytes(raw_response)
    quality_contract = quality_contract_fields(
        preparation_contract,
        response_data,
        calibration_passes(response, key),
    )
    destination = key_path.parent / "quality-commitment"
    if destination.exists() or destination.is_symlink():
        raise ReviewError("quality response is already committed")
    staged = Path(
        tempfile.mkdtemp(
            prefix=".quality-commitment.staging-",
            dir=key_path.parent,
        )
    )
    try:
        (staged / "response.json").write_bytes(response_data)
        (staged / "response.json").chmod(0o600)
        (staged / "listening-quality-contract.generated.json").write_bytes(
            json_bytes(quality_contract)
        )
        (staged / "listening-quality-contract.generated.json").chmod(0o600)
        (staged / "completed").write_text(
            quality_contract["quality_response_sha256"] + "\n"
        )
        (staged / "completed").chmod(0o600)
        if require_source_identity(args, protocol) != initial_source_identity:
            raise ReviewError("scorer or protocol changed during quality commitment")
        if destination.exists() or destination.is_symlink():
            raise ReviewError("quality commitment appeared during preparation")
        staged.rename(destination)
        print(json.dumps(quality_contract, indent=2, sort_keys=True))
    finally:
        if staged.exists():
            shutil.rmtree(staged)


def verify_quality_commitment(
    key_path: Path,
    tracked_path: Path,
    preparation_contract: dict[str, Any],
    quality_public: dict[str, Any],
    key: dict[str, Any],
) -> tuple[dict[str, Any], dict[str, Any]]:
    root = key_path.parent / "quality-commitment"
    tracked = load_json(tracked_path, 16 * 1024, "tracked quality contract")
    expected_fields = {
        "schema_version",
        "study_id",
        "preparation_id",
        "preparation_contract_sha256",
        "quality_response_sha256",
        "calibration_valid",
        "ensemble_package_manifest_sha256",
    }
    if not isinstance(tracked, dict) or set(tracked) != expected_fields:
        raise ReviewError("tracked quality contract fields changed")
    response_data = bounded(root / "response.json", MAX_RESPONSE, "committed response")
    response = checked_quality_response(json.loads(response_data), quality_public)
    expected = quality_contract_fields(
        preparation_contract,
        response_data,
        calibration_passes(response, key),
    )
    if tracked != expected:
        raise ReviewError("tracked quality contract identity changed")
    if bounded(
        root / "listening-quality-contract.generated.json",
        16 * 1024,
        "generated quality contract",
    ) != json_bytes(tracked):
        raise ReviewError("generated and tracked quality contracts differ")
    if (
        bounded(root / "completed", 256, "quality completion marker")
        .decode()
        .strip()
        != tracked["quality_response_sha256"]
    ):
        raise ReviewError("quality completion identity mismatch")
    if not tracked["calibration_valid"]:
        raise ReviewError("committed positive calibration is invalid")
    return response, tracked


def publish_ensembles(args: argparse.Namespace) -> None:
    package = checked_path(args.package, "quality package")
    key_path = checked_path(args.key, "private key")
    contract_path = checked_path(args.contract, "tracked contract")
    quality_contract_path = checked_path(
        args.quality_contract,
        "tracked quality contract",
    )
    protocol = checked_path(args.protocol, "protocol")
    output = checked_path(args.output, "ensemble package")
    require_custody_boundary(package, key_path, output)
    initial_source_identity = require_source_identity(args, protocol)
    quality_public, ensemble_public, key, preparation_contract = verify_preparation(
        package,
        key_path,
        contract_path,
        protocol,
        args,
        committed=True,
    )
    _, quality_contract = verify_quality_commitment(
        key_path,
        quality_contract_path,
        preparation_contract,
        quality_public,
        key,
    )
    require_custody_device(
        output.parent,
        preparation_contract["custody_device"],
        "ensemble package parent",
    )
    if output.exists() or output.is_symlink():
        raise ReviewError("ensemble package already exists")
    staged = Path(
        tempfile.mkdtemp(prefix=f".{output.name}.staging-", dir=output.parent)
    )
    try:
        shutil.copytree(
            key_path.parent / "deferred-ensemble",
            staged,
            dirs_exist_ok=True,
        )
        staged.chmod(0o700)
        verify_manifest(
            staged,
            key["ensemble_package_manifest"],
            "staged ensemble package",
        )
        if require_source_identity(args, protocol) != initial_source_identity:
            raise ReviewError("scorer or protocol changed during ensemble publication")
        if output.exists() or output.is_symlink():
            raise ReviewError("ensemble package appeared during publication")
        staged.rename(output)
        print(
            json.dumps(
                {
                    "study_id": ensemble_public["study_id"],
                    "preparation_id": ensemble_public["preparation_id"],
                    "quality_response_sha256": quality_contract[
                        "quality_response_sha256"
                    ],
                    "ensemble_package": str(output),
                },
                indent=2,
                sort_keys=True,
            )
        )
    finally:
        if staged.exists():
            shutil.rmtree(staged)


def ensemble_contract_fields(
    preparation_contract: dict[str, Any],
    quality_contract: dict[str, Any],
    response_data: bytes,
) -> dict[str, Any]:
    return {
        "schema_version": SCHEMA,
        "study_id": preparation_contract["study_id"],
        "preparation_id": preparation_contract["preparation_id"],
        "preparation_contract_sha256": digest(json_bytes(preparation_contract)),
        "quality_contract_sha256": digest(json_bytes(quality_contract)),
        "ensemble_package_manifest_sha256": preparation_contract[
            "ensemble_package_manifest_sha256"
        ],
        "ensemble_response_sha256": digest(response_data),
    }


def commit_ensemble(args: argparse.Namespace) -> None:
    package = checked_path(args.package, "quality package")
    ensemble_package = checked_path(args.ensemble_package, "ensemble package")
    key_path = checked_path(args.key, "private key")
    contract_path = checked_path(args.contract, "tracked contract")
    quality_contract_path = checked_path(
        args.quality_contract,
        "tracked quality contract",
    )
    protocol = checked_path(args.protocol, "protocol")
    response_path = checked_path(args.response, "ensemble response")
    require_custody_boundary(package, key_path, ensemble_package)
    initial_source_identity = require_source_identity(args, protocol)
    quality_public, ensemble_public, key, preparation_contract = verify_preparation(
        package,
        key_path,
        contract_path,
        protocol,
        args,
        committed=True,
    )
    quality_response, quality_contract = verify_quality_commitment(
        key_path,
        quality_contract_path,
        preparation_contract,
        quality_public,
        key,
    )
    require_custody_device(
        ensemble_package,
        preparation_contract["custody_device"],
        "ensemble package",
    )
    published_ensemble = verify_manifest(
        ensemble_package,
        key["ensemble_package_manifest"],
        "ensemble package",
    )
    if published_ensemble != ensemble_public:
        raise ReviewError("published ensemble study changed")
    raw_response = load_json(response_path, MAX_RESPONSE, "ensemble response")
    ensemble_response = checked_ensemble_response(raw_response, ensemble_public)
    if ensemble_response["listener_id"] != quality_response["listener_id"]:
        raise ReviewError("quality and ensemble listeners differ")
    response_data = json_bytes(raw_response)
    ensemble_contract = ensemble_contract_fields(
        preparation_contract,
        quality_contract,
        response_data,
    )
    destination = key_path.parent / "ensemble-commitment"
    if destination.exists() or destination.is_symlink():
        raise ReviewError("ensemble response is already committed")
    staged = Path(
        tempfile.mkdtemp(
            prefix=".ensemble-commitment.staging-",
            dir=key_path.parent,
        )
    )
    try:
        (staged / "response.json").write_bytes(response_data)
        (staged / "response.json").chmod(0o600)
        (staged / "listening-ensemble-contract.generated.json").write_bytes(
            json_bytes(ensemble_contract)
        )
        (staged / "listening-ensemble-contract.generated.json").chmod(0o600)
        (staged / "completed").write_text(
            ensemble_contract["ensemble_response_sha256"] + "\n"
        )
        (staged / "completed").chmod(0o600)
        if require_source_identity(args, protocol) != initial_source_identity:
            raise ReviewError("scorer or protocol changed during ensemble commitment")
        if destination.exists() or destination.is_symlink():
            raise ReviewError("ensemble commitment appeared during preparation")
        staged.rename(destination)
        print(json.dumps(ensemble_contract, indent=2, sort_keys=True))
    finally:
        if staged.exists():
            shutil.rmtree(staged)


def verify_ensemble_commitment(
    key_path: Path,
    tracked_path: Path,
    preparation_contract: dict[str, Any],
    quality_contract: dict[str, Any],
    ensemble_public: dict[str, Any],
    quality_response: dict[str, Any],
) -> tuple[dict[str, Any], str]:
    root = key_path.parent / "ensemble-commitment"
    tracked = load_json(tracked_path, 16 * 1024, "tracked ensemble contract")
    expected_fields = {
        "schema_version",
        "study_id",
        "preparation_id",
        "preparation_contract_sha256",
        "quality_contract_sha256",
        "ensemble_package_manifest_sha256",
        "ensemble_response_sha256",
    }
    if not isinstance(tracked, dict) or set(tracked) != expected_fields:
        raise ReviewError("tracked ensemble contract fields changed")
    response_data = bounded(
        root / "response.json",
        MAX_RESPONSE,
        "committed ensemble response",
    )
    expected = ensemble_contract_fields(
        preparation_contract,
        quality_contract,
        response_data,
    )
    if tracked != expected:
        raise ReviewError("tracked ensemble contract identity changed")
    if bounded(
        root / "listening-ensemble-contract.generated.json",
        16 * 1024,
        "generated ensemble contract",
    ) != json_bytes(tracked):
        raise ReviewError("generated and tracked ensemble contracts differ")
    if (
        bounded(root / "completed", 256, "ensemble completion marker")
        .decode()
        .strip()
        != tracked["ensemble_response_sha256"]
    ):
        raise ReviewError("ensemble completion identity mismatch")
    response = checked_ensemble_response(json.loads(response_data), ensemble_public)
    if response["listener_id"] != quality_response["listener_id"]:
        raise ReviewError("quality and ensemble listeners differ")
    return response, tracked["ensemble_response_sha256"]


def score(args: argparse.Namespace) -> None:
    package = checked_path(args.package, "quality package")
    ensemble_package = checked_path(args.ensemble_package, "ensemble package")
    key_path = checked_path(args.key, "private key")
    contract_path = checked_path(args.contract, "tracked contract")
    quality_contract_path = checked_path(
        args.quality_contract,
        "tracked quality contract",
    )
    ensemble_contract_path = checked_path(
        args.ensemble_contract,
        "tracked ensemble contract",
    )
    protocol = checked_path(args.protocol, "protocol")
    require_custody_boundary(package, key_path, ensemble_package)
    initial_source_identity = require_source_identity(args, protocol)
    quality_public, ensemble_public, key, preparation_contract = verify_preparation(
        package,
        key_path,
        contract_path,
        protocol,
        args,
        committed=True,
        ensemble_committed=True,
    )
    quality_response, quality_contract = verify_quality_commitment(
        key_path,
        quality_contract_path,
        preparation_contract,
        quality_public,
        key,
    )
    require_custody_device(
        ensemble_package,
        preparation_contract["custody_device"],
        "ensemble package",
    )
    published_ensemble = verify_manifest(
        ensemble_package,
        key["ensemble_package_manifest"],
        "ensemble package",
    )
    if published_ensemble != ensemble_public:
        raise ReviewError("published ensemble study changed")
    ensemble_response, ensemble_response_sha256 = verify_ensemble_commitment(
        key_path,
        ensemble_contract_path,
        preparation_contract,
        quality_contract,
        ensemble_public,
        quality_response,
    )
    mapping = {item["trial_id"]: item for item in key["quality_trials"]}
    cells: dict[int, dict[str, Any]] = {}
    stochastic_rows = []
    calibration_rows = []
    for trial_id, rating in quality_response["quality"].items():
        identity = mapping[trial_id]
        source = identity["source"]
        cells.setdefault(source, {"stochastic": [], "direct": None, "calibration": None})
        control = identity["control"]
        row = {**rating, "seed": None}
        if control == "macro-context":
            cells[source]["calibration"] = row
            calibration_rows.append(row)
        elif control == "direct-baseline-autoregressive":
            cells[source]["direct"] = row
        else:
            row["seed"] = int(control.removeprefix("prior-seed-"))
            cells[source]["stochastic"].append(row)
            stochastic_rows.append(row)
    if set(cells) != set(SOURCES) or any(
        cell["direct"] is None or cell["calibration"] is None
        or len(cell["stochastic"]) != len(SEEDS) for cell in cells.values()
    ):
        raise ReviewError("unblinded response coverage changed")

    if not calibration_passes(quality_response, key):
        raise ReviewError("positive calibration invalidates the review")
    checks = {
        "plausibility_coverage": sum(row["plausibility"] >= 3 for row in stochastic_rows) >= 18,
        "adherence_coverage": sum(row["adherence"] >= 3 for row in stochastic_rows) >= 18,
        "no_catastrophic_failure": all(row["severity"] < 4 for row in stochastic_rows),
        "bounded_major_failures": sum(row["severity"] >= 3 for row in stochastic_rows) <= 2,
    }
    cell_reports = []
    plausibility_wins = 0
    adherence_nonlosses = 0
    for source, cell in sorted(cells.items()):
        stochastic = cell["stochastic"]
        medians = {
            "plausibility": statistics.median(row["plausibility"] for row in stochastic),
            "adherence": statistics.median(row["adherence"] for row in stochastic),
            "severity": statistics.median(row["severity"] for row in stochastic),
        }
        direct = cell["direct"]
        plausibility_wins += medians["plausibility"] > direct["plausibility"]
        adherence_nonlosses += medians["adherence"] >= direct["adherence"]
        cell_reports.append(
            {
                "source": source,
                "block": BLOCK,
                "stochastic_medians": medians,
                "stochastic": sorted(stochastic, key=lambda row: row["seed"]),
                "direct": {
                    "plausibility": direct["plausibility"],
                    "adherence": direct["adherence"],
                    "severity": direct["severity"],
                    "notes": direct["notes"],
                },
                "calibration": {
                    "plausibility": cell["calibration"]["plausibility"],
                    "adherence": cell["calibration"]["adherence"],
                    "severity": cell["calibration"]["severity"],
                    "notes": cell["calibration"]["notes"],
                },
            }
        )
    checks["cell_absolute"] = all(
        item["stochastic_medians"]["plausibility"] >= 3
        and item["stochastic_medians"]["adherence"] >= 3
        and item["stochastic_medians"]["severity"] <= 1
        for item in cell_reports
    )
    checks["relative_plausibility"] = plausibility_wins >= 2
    checks["relative_adherence"] = adherence_nonlosses >= 2
    ensemble_mapping = {item["ensemble_id"]: item for item in key["ensembles"]}
    ensemble_reports = [
        {
            "source": ensemble_mapping[ensemble_id]["source"],
            "block": BLOCK,
            "diversity": rating["diversity"],
            "notes": rating["notes"],
        }
        for ensemble_id, rating in ensemble_response["ensembles"].items()
    ]
    checks["ensemble_diversity"] = all(item["diversity"] >= 3 for item in ensemble_reports)
    if require_source_identity(args, protocol) != initial_source_identity:
        raise ReviewError("scorer or protocol changed during scoring")
    result = {
        "schema_version": SCHEMA,
        "study_id": quality_public["study_id"],
        "preparation_id": quality_public["preparation_id"],
        "listener_id": quality_response["listener_id"],
        "ensemble_response_sha256": ensemble_response_sha256,
        "passes": all(checks.values()),
        "checks": checks,
        "cells": cell_reports,
        "ensembles": sorted(ensemble_reports, key=lambda item: item["source"]),
        "stochastic_samples": len(stochastic_rows),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


HTML = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; media-src 'self'; script-src 'unsafe-inline'; style-src 'unsafe-inline'">
<title>Stochastic continuation __PHASE__ review</title><style>
:root{color-scheme:light dark;font:16px/1.45 system-ui,sans-serif}body{margin:auto;max-width:72rem;padding:2rem}
section{border:1px solid #8888;border-radius:.5rem;margin:1rem 0;padding:1rem}.grid{display:grid;gap:1rem;grid-template-columns:repeat(auto-fit,minmax(14rem,1fr))}
audio{display:block;width:100%}label{display:block;margin:.5rem 0}textarea{box-sizing:border-box;width:100%}button,select,input,textarea{font:inherit}
</style></head><body><header><h1>Stochastic continuation __PHASE__ review</h1>
<p>Rate only the presented phase. Candidate identities and seed order are private. Ensemble audio is released only after quality ratings are committed.</p>
<label>Listener ID, optional <input id="listener" maxlength="64"></label></header>
<aside id="quality-guidance"><h2>Quality rating guide</h2>
<p>Playback starts at the continuation boundary. You may seek backward to hear the full prefix and judge the transition.</p>
<dl><dt>Plausibility</dt><dd>1 structurally implausible; 2 distracting artifact or mismatch; 3 plausible continuation; 4 convincing continuation; 5 natural continuation.</dd>
<dt>Carrier adherence</dt><dd>1 conflicts with the prefix; 2 clear discontinuity or drift; 3 compatible continuation; 4 strongly preserves the carrier; 5 seamless carrier continuation.</dd>
<dt>Failure severity</dt><dd>0 no failure; 1 minor defect; 2 noticeable but usable defect; 3 major failure; 4 catastrophic failure.</dd></dl></aside>
<aside id="ensemble-guidance"><h2>Ensemble rating guide</h2>
<p>Every clip is the suffix only. Judge whether the eight continuations provide distinct but compatible alternatives.</p>
<dl><dt>Diversity</dt><dd>1 effectively collapsed; 2 limited variation; 3 useful compatible variation; 4 broad compatible variation; 5 broad variation without obvious repetition.</dd></dl></aside>
<div id="quality-block"><h2>Quality</h2><main id="quality"></main></div>
<div id="ensemble-block"><h2>Ensemble diversity</h2><div id="ensembles"></div></div>
<button id="export">Validate and export response.json</button><script>"use strict";
const study=__STUDY_JSON__,phase=study.phase,quality=document.getElementById("quality");
for(const id of ["quality-block","quality-guidance"])document.getElementById(id).hidden=phase!=="quality";
for(const id of ["ensemble-block","ensemble-guidance"])document.getElementById(id).hidden=phase!=="ensemble";
function audio(path,start){const a=document.createElement("audio");a.controls=true;a.preload="none";a.src=path;
if(start){a.addEventListener("play",()=>{if(a.currentTime<start-.1)a.currentTime=start},{once:true})}return a}
function select(values,key,id){const s=document.createElement("select");s.dataset[key]=id;s.innerHTML='<option value="">Choose</option>'+values.map(v=>`<option>${v}</option>`).join("");return s}
for(const t of study.quality_trials||[]){const s=document.createElement("section"),h=document.createElement("h3");h.textContent=t.trial_id;s.append(h);
const g=document.createElement("div");g.className="grid";for(const [name,path] of [["Original",t.reference],["Anonymous candidate",t.candidate]]){const d=document.createElement("div"),b=document.createElement("strong");b.textContent=name;d.append(b,audio(path,t.suffix_start_seconds));g.append(d)}s.append(g);
for(const [name,key,values] of [["Plausibility","p",[1,2,3,4,5]],["Carrier adherence","a",[1,2,3,4,5]],["Failure severity","s",[0,1,2,3,4]]]){const l=document.createElement("label");l.textContent=name+" ";l.append(select(values,key,t.trial_id));s.append(l)}
const n=document.createElement("textarea");n.rows=2;n.maxLength=500;n.dataset.n=t.trial_id;s.append(n);quality.append(s)}
const ensembles=document.getElementById("ensembles");for(const e of study.ensembles||[]){const s=document.createElement("section"),h=document.createElement("h3");h.textContent=e.ensemble_id;s.append(h);const g=document.createElement("div");g.className="grid";
for(const [i,path] of e.clips.entries()){const d=document.createElement("div");d.append(`Clip ${i+1}`,audio(path,0));g.append(d)}s.append(g);const l=document.createElement("label");l.textContent="Diversity ";l.append(select([1,2,3,4,5],"d",e.ensemble_id));s.append(l);
const n=document.createElement("textarea");n.rows=2;n.maxLength=500;n.dataset.en=e.ensemble_id;s.append(n);ensembles.append(s)}
document.getElementById("export").onclick=()=>{const q=[];for(const t of study.quality_trials||[]){const get=k=>document.querySelector(`select[data-${k}="${t.trial_id}"]`);if(!get("p").value||!get("a").value||!get("s").value){alert(`Missing rating for ${t.trial_id}`);return}
q.push({trial_id:t.trial_id,plausibility:+get("p").value,adherence:+get("a").value,severity:+get("s").value,notes:document.querySelector(`textarea[data-n="${t.trial_id}"]`).value})}
const es=[];for(const e of study.ensembles||[]){const d=document.querySelector(`select[data-d="${e.ensemble_id}"]`);if(!d.value){alert(`Missing diversity for ${e.ensemble_id}`);return}es.push({ensemble_id:e.ensemble_id,diversity:+d.value,notes:document.querySelector(`textarea[data-en="${e.ensemble_id}"]`).value})}
const id=document.getElementById("listener").value.trim(),base={schema_version:1,study_id:study.study_id,preparation_id:study.preparation_id,listener_id:id||null},r=phase==="quality"?{...base,quality_trials:q}:{...base,ensembles:es};
const link=document.createElement("a");link.href=URL.createObjectURL(new Blob([JSON.stringify(r,null,2)+"\\n"],{type:"application/json"}));link.download="response.json";link.click();URL.revokeObjectURL(link.href)};
</script></body></html>"""


def parser() -> argparse.ArgumentParser:
    result = argparse.ArgumentParser()
    sub = result.add_subparsers(dest="mode", required=True)
    prepare_parser = sub.add_parser("prepare")
    prepare_parser.add_argument("--report", required=True)
    prepare_parser.add_argument("--protocol", required=True)
    prepare_parser.add_argument("--custody-root", required=True)
    prepare_parser.add_argument("--output", required=True)
    prepare_parser.add_argument("--key-output", required=True)
    prepare_parser.add_argument("--source-revision", required=True)
    commit_parser = sub.add_parser("commit-quality")
    commit_parser.add_argument("--package", required=True)
    commit_parser.add_argument("--key", required=True)
    commit_parser.add_argument("--contract", required=True)
    commit_parser.add_argument("--protocol", required=True)
    commit_parser.add_argument("--response", required=True)
    publish_parser = sub.add_parser("publish-ensembles")
    publish_parser.add_argument("--package", required=True)
    publish_parser.add_argument("--key", required=True)
    publish_parser.add_argument("--contract", required=True)
    publish_parser.add_argument("--quality-contract", required=True)
    publish_parser.add_argument("--protocol", required=True)
    publish_parser.add_argument("--output", required=True)
    ensemble_parser = sub.add_parser("commit-ensemble")
    ensemble_parser.add_argument("--package", required=True)
    ensemble_parser.add_argument("--ensemble-package", required=True)
    ensemble_parser.add_argument("--key", required=True)
    ensemble_parser.add_argument("--contract", required=True)
    ensemble_parser.add_argument("--quality-contract", required=True)
    ensemble_parser.add_argument("--protocol", required=True)
    ensemble_parser.add_argument("--response", required=True)
    score_parser = sub.add_parser("score")
    score_parser.add_argument("--package", required=True)
    score_parser.add_argument("--ensemble-package", required=True)
    score_parser.add_argument("--key", required=True)
    score_parser.add_argument("--contract", required=True)
    score_parser.add_argument("--quality-contract", required=True)
    score_parser.add_argument("--ensemble-contract", required=True)
    score_parser.add_argument("--protocol", required=True)
    for command in sub.choices.values():
        command.add_argument("--expected-scorer-sha256", required=True)
        command.add_argument("--expected-protocol-sha256", required=True)
    return result


if __name__ == "__main__":
    try:
        arguments = parser().parse_args()
        {
            "prepare": prepare,
            "commit-quality": commit_quality,
            "publish-ensembles": publish_ensembles,
            "commit-ensemble": commit_ensemble,
            "score": score,
        }[arguments.mode](arguments)
    except ReviewError as error:
        raise SystemExit(f"listening review error: {error}") from error
