#!/usr/bin/env python3
"""Prepare and score the local-versus-dense innovation listening review."""

from __future__ import annotations

import sys

if not (sys.flags.isolated and sys.flags.no_site and sys.flags.dont_write_bytecode):
    raise SystemExit("listening scorer requires isolated Python")

import argparse
import contextlib
import ctypes
import errno
import fcntl
import hashlib
import hmac
import importlib.util
import io
import json
import os
import shutil
import statistics
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from stat import S_ISREG
from typing import Any

CANONICAL_REPOSITORY = Path(os.environ.get("HELENA_ROOT") or Path(__file__).resolve().parents[2])
DEFINITION_RELATIVE = PurePosixPath(
    "experiments/"
    "synth12-haar-macro-prior-stochastic-physical-haar-energy-variogram-"
    "local-innovation-mlp256-cap64"
)
ENGINE_RELATIVE = PurePosixPath(
    "experiments/"
    "synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64/"
    "listening_review.py"
)
TEST_ENGINE_DIGEST_ENV = "HELENA_LISTENING_TEST_ENGINE_SHA256"
TEST_REPOSITORY_ENV = "HELENA_LISTENING_TEST_REPOSITORY"
ACL_TYPE_EXTENDED = 0x100
_LIBC = ctypes.CDLL("/usr/lib/libSystem.B.dylib", use_errno=True)
for _name, _arguments, _result in (
    ("acl_init", (ctypes.c_int,), ctypes.c_void_p),
    ("acl_get_fd_np", (ctypes.c_int, ctypes.c_int), ctypes.c_void_p),
    ("acl_set_fd_np", (ctypes.c_int, ctypes.c_void_p, ctypes.c_int), ctypes.c_int),
    ("acl_free", (ctypes.c_void_p,), ctypes.c_int),
):
    getattr(_LIBC, _name).argtypes, getattr(_LIBC, _name).restype = _arguments, _result


def repository_path() -> Path:
    injected = os.environ.get(TEST_REPOSITORY_ENV)
    if injected is None:
        return CANONICAL_REPOSITORY
    if __name__ == "__main__":
        raise RuntimeError("test repository injection is unavailable to the executable scorer")
    return Path(injected)


REPOSITORY = repository_path()


def read_source(path: Path, name: str, maximum: int) -> bytes:
    flags = os.O_RDONLY | getattr(os, "O_CLOEXEC", 0) | getattr(os, "O_NOFOLLOW", 0)
    try:
        descriptor = os.open(path, flags)
    except OSError as error:
        raise RuntimeError(f"could not open {name} source") from error
    try:
        metadata = os.fstat(descriptor)
        if (
            not S_ISREG(metadata.st_mode)
            or metadata.st_uid != os.geteuid()
            or metadata.st_nlink != 1
            or metadata.st_size > maximum
        ):
            raise RuntimeError(f"invalid {name} source")
        chunks = []
        remaining = maximum + 1
        while remaining:
            chunk = os.read(descriptor, min(remaining, 64 * 1024))
            if not chunk:
                break
            chunks.append(chunk)
            remaining -= len(chunk)
        source = b"".join(chunks)
        if len(source) > maximum:
            raise RuntimeError(f"oversized {name} source")
    finally:
        os.close(descriptor)
    return source


def execute_source_module(path: Path, name: str, source: bytes):
    spec = importlib.util.spec_from_loader(name, loader=None, origin=str(path))
    if spec is None:
        raise RuntimeError(f"could not define {name}")
    loaded = importlib.util.module_from_spec(spec)
    loaded.__file__ = str(path)
    sys.modules[name] = loaded
    try:
        code = compile(source, str(path), "exec", dont_inherit=True)
        exec(code, loaded.__dict__)
    except BaseException:
        sys.modules.pop(name, None)
        raise
    return loaded, source


def load_source_module(path: Path, name: str, maximum: int):
    source = read_source(path, name, maximum)
    return execute_source_module(path, name, source)


def clean_head_engine_source() -> bytes:
    try:
        completed = subprocess.run(
            (
                "/usr/bin/env",
                "-i",
                "PATH=/usr/bin:/bin",
                "GIT_NO_REPLACE_OBJECTS=1",
                "/usr/bin/git",
                "--no-replace-objects",
                "-C",
                str(REPOSITORY),
                "show",
                f"HEAD:{ENGINE_RELATIVE.as_posix()}",
            ),
            stdin=subprocess.DEVNULL,
            capture_output=True,
            check=True,
            timeout=10,
        )
    except (OSError, subprocess.SubprocessError) as error:
        raise RuntimeError("could not authenticate listening engine") from error
    return completed.stdout


def load_engine():
    path = REPOSITORY / Path(*ENGINE_RELATIVE.parts)
    source = read_source(path, "listening_review_engine", 512 * 1024)
    injected_digest = os.environ.get(TEST_ENGINE_DIGEST_ENV)
    if injected_digest is not None:
        if __name__ == "__main__":
            raise RuntimeError("test engine injection is unavailable to the executable scorer")
        if not hmac.compare_digest(hashlib.sha256(source).hexdigest(), injected_digest):
            raise RuntimeError("test engine digest mismatch")
    elif not hmac.compare_digest(source, clean_head_engine_source()):
        raise RuntimeError("listening engine does not match clean HEAD")
    return execute_source_module(path, "listening_review_engine", source)


engine, ENGINE_SOURCE = load_engine()
PRIVATE_KEY_MAX = 1024 * 1024
_engine_tempfile = engine.tempfile


def commitment_staging_directory(key_root: Path, phase: str) -> Path:
    parent = key_root.parent
    require_owned_directory(parent, "commitment staging parent")
    staged = Path(
        _engine_tempfile.mkdtemp(
            prefix=f".{key_root.name}.{phase}-commitment.staging-",
            dir=parent,
        )
    )
    staged.chmod(0o700)
    require_private_path(staged, 0o700, "commitment staging", directory=True, clear_acl=True)
    return staged


class EngineTempfileBoundary:
    def mkdtemp(self, suffix=None, prefix=None, dir=None):
        phases = {
            ".quality-commitment.staging-": "quality",
            ".ensemble-commitment.staging-": "ensemble",
        }
        phase = phases.get(prefix)
        if phase is not None:
            if suffix is not None or dir is None:
                raise engine.ReviewError("commitment staging request changed")
            return str(commitment_staging_directory(Path(dir), phase))
        return _engine_tempfile.mkdtemp(suffix=suffix, prefix=prefix, dir=dir)

    def __getattr__(self, name: str):
        return getattr(_engine_tempfile, name)


engine.tempfile = EngineTempfileBoundary()


_engine_checked_quality_response = engine.checked_quality_response
_engine_checked_ensemble_response = engine.checked_ensemble_response
_engine_verify_preparation = engine.verify_preparation


def required_listener_id(value: Any) -> str:
    if not isinstance(value, str) or not value or value != value.strip():
        raise engine.ReviewError("listener identity is required")
    return value


def checked_quality_response(response: Any, public: dict[str, Any]) -> dict[str, Any]:
    parsed = _engine_checked_quality_response(response, public)
    required_listener_id(parsed["listener_id"])
    return parsed


def checked_ensemble_response(response: Any, public: dict[str, Any]) -> dict[str, Any]:
    parsed = _engine_checked_ensemble_response(response, public)
    required_listener_id(parsed["listener_id"])
    return parsed


def require_same_listener(quality: dict[str, Any], ensemble: dict[str, Any]) -> str:
    quality_listener = required_listener_id(quality.get("listener_id"))
    ensemble_listener = required_listener_id(ensemble.get("listener_id"))
    if quality_listener != ensemble_listener:
        raise engine.ReviewError("quality and ensemble listeners differ")
    return quality_listener


def require_descriptor_acl(descriptor: int, kind: str, *, clear: bool = False) -> None:
    invalid = f"{kind} custody ACL is invalid"
    if clear:
        acl = _LIBC.acl_init(0)
        if not acl:
            raise engine.ReviewError(invalid)
        try:
            if _LIBC.acl_set_fd_np(descriptor, acl, ACL_TYPE_EXTENDED) != 0:
                raise engine.ReviewError(invalid)
        finally:
            _LIBC.acl_free(acl)
    ctypes.set_errno(0)
    acl = _LIBC.acl_get_fd_np(descriptor, ACL_TYPE_EXTENDED)
    if acl:
        _LIBC.acl_free(acl)
        raise engine.ReviewError(invalid)
    if ctypes.get_errno() != errno.ENOENT:
        raise engine.ReviewError(f"{kind} custody ACL could not be verified")


def require_private_path(
    path: Path, mode: int, kind: str, *, directory: bool, clear_acl: bool = False
) -> None:
    flags = (
        os.O_RDONLY
        | os.O_NONBLOCK
        | getattr(os, "O_CLOEXEC", 0)
        | getattr(os, "O_NOFOLLOW", 0)
        | (getattr(os, "O_DIRECTORY", 0) if directory else 0)
    )
    try:
        descriptor = os.open(path, flags)
    except OSError as error:
        raise engine.ReviewError(f"{kind} custody is invalid") from error
    try:
        metadata = os.fstat(descriptor)
        expected_kind = engine.stat.S_ISDIR if directory else engine.stat.S_ISREG
        if (
            not expected_kind(metadata.st_mode)
            or metadata.st_uid != os.geteuid()
            or metadata.st_mode & 0o7777 != mode
            or (not directory and metadata.st_nlink != 1)
        ):
            raise engine.ReviewError(f"{kind} custody is invalid")
        require_descriptor_acl(descriptor, kind, clear=clear_acl)
    finally:
        os.close(descriptor)


def require_private_tree(
    key_path: Path,
    key: dict[str, Any],
    *,
    committed: bool,
    ensemble_committed: bool,
) -> None:
    root = key_path.parent
    directories = {Path("."), Path("deferred-ensemble")}
    files = {
        Path("unblinding-key.json"),
        Path("listening-review-contract.generated.json"),
        Path("completed"),
    }
    manifest = key.get("ensemble_package_manifest")
    manifest_files = manifest.get("files") if isinstance(manifest, dict) else None
    if not isinstance(manifest_files, list):
        raise engine.ReviewError("private ensemble manifest is invalid")
    for item in manifest_files:
        if not isinstance(item, dict) or not isinstance(item.get("path"), str):
            raise engine.ReviewError("private ensemble manifest is invalid")
        manifest_path = PurePosixPath(item["path"])
        if (
            manifest_path.is_absolute()
            or not manifest_path.parts
            or any(part in {"", ".", ".."} for part in manifest_path.parts)
        ):
            raise engine.ReviewError("private ensemble manifest is invalid")
        relative = Path("deferred-ensemble", *manifest_path.parts)
        files.add(relative)
        directories.update(parent for parent in relative.parents if parent != Path("."))
    if committed:
        directories.add(Path("quality-commitment"))
        files.update(
            Path("quality-commitment") / name
            for name in (
                "response.json",
                "listening-quality-contract.generated.json",
                "completed",
            )
        )
    if ensemble_committed:
        directories.add(Path("ensemble-commitment"))
        files.update(
            Path("ensemble-commitment") / name
            for name in (
                "response.json",
                "listening-ensemble-contract.generated.json",
                "completed",
            )
        )
    for relative in sorted(directories, key=lambda value: (len(value.parts), value.as_posix())):
        require_private_path(
            root if relative == Path(".") else root / relative,
            0o700,
            "private directory",
            directory=True,
        )
    for relative in sorted(files, key=lambda value: value.as_posix()):
        require_private_path(root / relative, 0o600, "private file", directory=False)


def require_manifest_custody(root: Path, manifest: dict[str, Any], kind: str) -> None:
    directories = {root}
    for item in manifest["files"]:
        relative = Path(*PurePosixPath(item["path"]).parts)
        require_private_path(root / relative, 0o600, kind, directory=False)
        directories.update(root / parent for parent in relative.parents if parent != Path("."))
    for directory in sorted(directories, key=lambda value: len(value.parts)):
        require_private_path(directory, 0o700, kind, directory=True)


def load_private_key(key_path: Path) -> dict[str, Any]:
    require_private_path(key_path.parent, 0o700, "private directory", directory=True)
    flags = (
        os.O_RDONLY
        | os.O_NONBLOCK
        | getattr(os, "O_CLOEXEC", 0)
        | getattr(os, "O_NOFOLLOW", 0)
    )
    try:
        descriptor = os.open(key_path, flags)
    except OSError as error:
        raise engine.ReviewError("private key custody is invalid") from error
    try:
        metadata = os.fstat(descriptor)
        if (
            not S_ISREG(metadata.st_mode)
            or metadata.st_uid != os.geteuid()
            or metadata.st_mode & 0o7777 != 0o600
            or metadata.st_nlink != 1
        ):
            raise engine.ReviewError("private key custody is invalid")
        require_descriptor_acl(descriptor, "private key")
        chunks = []
        remaining = PRIVATE_KEY_MAX + 1
        while remaining:
            chunk = os.read(descriptor, min(remaining, 64 * 1024))
            if not chunk:
                break
            chunks.append(chunk)
            remaining -= len(chunk)
        data = b"".join(chunks)
        if len(data) > PRIVATE_KEY_MAX:
            raise engine.ReviewError("private key exceeds its size bound")
    finally:
        os.close(descriptor)
    value = engine.decode_json(data, "private key")
    if not isinstance(value, dict):
        raise engine.ReviewError("private key must be an object")
    return value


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
    key = load_private_key(key_path)
    require_private_tree(
        key_path,
        key,
        committed=committed,
        ensemble_committed=ensemble_committed,
    )
    result = _engine_verify_preparation(
        package,
        key_path,
        contract_path,
        protocol,
        args,
        committed=committed,
        ensemble_committed=ensemble_committed,
    )
    if result[2] != key:
        raise engine.ReviewError("private key changed during verification")
    current_revision = authenticated_source_revision(args, protocol)
    require_revision_ancestor(key.get("preparation_revision"), current_revision)
    return result


engine.checked_quality_response = checked_quality_response
engine.checked_ensemble_response = checked_ensemble_response
engine.verify_preparation = verify_preparation

_listener_export = (
    'const id=document.getElementById("listener").value.trim(),base={schema_version:1,'
    'study_id:study.study_id,preparation_id:study.preparation_id,listener_id:id||null},'
    'r=phase==="quality"?{...base,quality_trials:q}:{...base,ensembles:es};'
)
_required_listener_export = (
    'const id=document.getElementById("listener").value.trim();'
    'if(!id){alert("Listener ID is required");return}'
    'const base={schema_version:1,study_id:study.study_id,'
    'preparation_id:study.preparation_id,listener_id:id},'
    'r=phase==="quality"?{...base,quality_trials:q}:{...base,ensembles:es};'
)
if _listener_export not in engine.HTML:
    raise RuntimeError("listening engine export boundary changed")
engine.HTML = engine.HTML.replace("Listener ID, optional", "Listener ID, required").replace(
    _listener_export,
    _required_listener_export,
)

def git_output(*arguments: str, text: bool = True) -> str | bytes:
    try:
        completed = subprocess.run(
            (
                "/usr/bin/env",
                "-i",
                "PATH=/usr/bin:/bin",
                "GIT_NO_REPLACE_OBJECTS=1",
                "/usr/bin/git",
                "--no-replace-objects",
                "-C",
                str(REPOSITORY),
                *arguments,
            ),
            stdin=subprocess.DEVNULL,
            capture_output=True,
            check=True,
            text=text,
            timeout=10,
        )
    except (OSError, subprocess.SubprocessError) as error:
        raise engine.ReviewError("could not authenticate listening Git state") from error
    return completed.stdout.rstrip("\n") if text else completed.stdout


def git_value(*arguments: str) -> str:
    result = git_output(*arguments)
    assert isinstance(result, str)
    return result


def head_blob(relative: PurePosixPath) -> bytes:
    result = git_output("show", f"HEAD:{relative.as_posix()}", text=False)
    assert isinstance(result, bytes)
    return result


def bundle_digest(members: tuple[dict[str, str], ...]) -> str:
    return engine.digest(engine.json_bytes({"members": list(members)}))


def bundle_member(relative: PurePosixPath, path: Path, maximum: int, expected_mode: int) -> dict[str, str]:
    try:
        data, metadata = engine.bounded_file(path, maximum, "source bundle member")
    except OSError as error:
        raise engine.ReviewError(f"could not authenticate {relative.as_posix()}") from error
    if (
        not S_ISREG(metadata.st_mode)
        or metadata.st_uid != os.geteuid()
        or metadata.st_nlink != 1
        or metadata.st_mode & 0o7777 != expected_mode
    ):
        raise engine.ReviewError(f"source mode changed for {relative.as_posix()}")
    git_mode = "100755" if expected_mode & 0o111 else "100644"
    return {
        "path": relative.as_posix(),
        "git_mode": git_mode,
        "sha256": engine.digest(data),
    }


def tracked_bundle_member(relative: PurePosixPath, expected_mode: str) -> dict[str, str]:
    path = relative.as_posix()
    listing = git_value("ls-tree", "HEAD", "--", path)
    try:
        metadata, listed_path = listing.split("\t", 1)
        mode, kind, _object_id = metadata.split(" ", 2)
    except ValueError as error:
        raise engine.ReviewError(f"tracked source identity changed for {path}") from error
    if listed_path != path or mode != expected_mode or kind != "blob":
        raise engine.ReviewError(f"tracked source identity changed for {path}")
    return {
        "path": path,
        "git_mode": mode,
        "sha256": engine.digest(head_blob(relative)),
    }


def tracked_source_identity() -> tuple[str, str]:
    executable = (
        tracked_bundle_member(DEFINITION_RELATIVE / "listening_review.py", "100755"),
        tracked_bundle_member(ENGINE_RELATIVE, "100755"),
        tracked_bundle_member(DEFINITION_RELATIVE / "listening-review.command", "100755"),
    )
    protocol = (
        tracked_bundle_member(DEFINITION_RELATIVE / "LISTENING_REVIEW.adoc", "100644"),
    )
    return bundle_digest(executable), bundle_digest(protocol)


def require_revision_ancestor(preparation_revision: Any, current_revision: str) -> None:
    if (
        not isinstance(preparation_revision, str)
        or len(preparation_revision) != 40
        or any(character not in "0123456789abcdef" for character in preparation_revision)
    ):
        raise engine.ReviewError("preparation revision is invalid")
    try:
        git_value("merge-base", "--is-ancestor", preparation_revision, current_revision)
    except engine.ReviewError as error:
        raise engine.ReviewError("preparation revision is not in the clean HEAD lineage") from error


def authenticated_source_revision(args: argparse.Namespace, protocol: Path) -> str:
    scorer_sha, protocol_sha = source_identity(protocol)
    tracked_scorer_sha, tracked_protocol_sha = tracked_source_identity()
    if (
        scorer_sha != tracked_scorer_sha
        or protocol_sha != tracked_protocol_sha
    ):
        raise engine.ReviewError("scorer bundle does not match clean HEAD")
    source_revision = git_value("rev-parse", "HEAD")
    if (
        git_value("rev-parse", "--show-toplevel") != str(REPOSITORY)
        or git_value("status", "--porcelain=v1", "--untracked-files=normal")
    ):
        raise engine.ReviewError("scorer bundle does not match clean HEAD")
    args.expected_scorer_sha256 = scorer_sha
    args.expected_protocol_sha256 = protocol_sha
    args.authenticated_source_revision = source_revision
    return source_revision

LOCAL_REPORT_SHA256 = "19df4efabf51a4a58fa6d428ac49b75b5fd28553ed29f25950a51464c15e009c"
DENSE_REPORT_SHA256 = "76e870ee003c83853d60e980ab7e1ffc39e2131b4329f4a13337467db6686915"
OBJECTIVE = "physical_haar_energy_variogram_score_v1"
SEEDS = (101, 211, 307, 401, 503, 601, 701, 809)
SOURCES = (0, 1, 2)
BLOCK = 1
SHARED_CONTROLS = (
    "macro-context",
    "four-channel-identity",
    "direct-baseline-autoregressive",
)
ARCHITECTURES = ("local", "dense")
REPORT_CONTROLS = (
    "original",
    *SHARED_CONTROLS,
    *(f"prior-seed-{seed}" for seed in SEEDS),
)
QUALITY_CONTROLS = (
    *SHARED_CONTROLS,
    *(f"local-seed-{seed}" for seed in SEEDS),
    *(f"dense-seed-{seed}" for seed in SEEDS),
)
COMMON_REPORT_FIELDS = (
    "project",
    "source",
    "frame_split",
    "input_audio",
    "evaluation_population",
    "innovation_draw_policy",
    "sample_seeds",
    "excerpt_samples",
    "excerpt_tokens",
    "context_tokens",
    "target_tokens",
    "sample_rate",
    "channels",
    "selection_hop_samples",
    "synthesis_path",
)


@dataclass(frozen=True)
class Arm:
    name: str
    report_sha256: str
    topology: str
    learning_contract: str
    checkpoint_weights: str


LOCAL = Arm(
    "local",
    LOCAL_REPORT_SHA256,
    "stochastic_physical_haar_local_innovation_mlp256_cap64_v1",
    "stochastic_physical_haar_energy_variogram_local_innovation_mlp256_cap64",
    "sha256:5038b8f8a507fd036245129cf650374fd32215a1d1e0c8500f2ac821ca616f8a",
)
DENSE = Arm(
    "dense",
    DENSE_REPORT_SHA256,
    "stochastic_physical_haar_energy_mlp256_cap64_v1",
    "stochastic_physical_haar_energy_variogram_mlp256_cap64",
    "sha256:b9dc8ff2adf7cf4a65225fad0f3994da01fef254bfa4d5fc8d70628d9edbb652",
)


def study_id() -> str:
    return engine.digest(
        engine.json_bytes(
            {
                "dense_report_sha256": "sha256:" + DENSE_REPORT_SHA256,
                "local_report_sha256": "sha256:" + LOCAL_REPORT_SHA256,
            }
        )
    )


STUDY_ID = study_id()
engine.REPORT_SHA256 = STUDY_ID.removeprefix("sha256:")
engine.SOURCES = SOURCES
engine.BLOCK = BLOCK
engine.SEEDS = SEEDS


def require_canonical_path(path: Path, relative: PurePosixPath, kind: str) -> None:
    if path != REPOSITORY / Path(*relative.parts):
        raise engine.ReviewError(f"{kind} is outside its canonical repository path")


def source_identity(protocol: Path) -> tuple[str, str]:
    scorer_path = engine.checked_path(__file__, "scorer")
    engine_path = engine.checked_path(engine.__file__, "scorer engine")
    launcher_path = engine.checked_path(
        Path(__file__).with_name("listening-review.command"),
        "launcher",
    )
    protocol_path = engine.checked_path(protocol, "protocol")
    for path, relative, kind in (
        (scorer_path, DEFINITION_RELATIVE / "listening_review.py", "scorer"),
        (engine_path, ENGINE_RELATIVE, "scorer engine"),
        (launcher_path, DEFINITION_RELATIVE / "listening-review.command", "launcher"),
        (protocol_path, DEFINITION_RELATIVE / "LISTENING_REVIEW.adoc", "protocol"),
    ):
        require_canonical_path(path, relative, kind)
    executable = bundle_digest(
        (
            bundle_member(DEFINITION_RELATIVE / "listening_review.py", scorer_path, 512 * 1024, 0o755),
            bundle_member(ENGINE_RELATIVE, engine_path, 512 * 1024, 0o755),
            bundle_member(
                DEFINITION_RELATIVE / "listening-review.command",
                launcher_path,
                512 * 1024,
                0o755,
            ),
        )
    )
    protocol_identity = bundle_digest(
        (
            bundle_member(
                DEFINITION_RELATIVE / "LISTENING_REVIEW.adoc",
                protocol_path,
                256 * 1024,
                0o644,
            ),
        )
    )
    return executable, protocol_identity


def require_source_identity(
    args: argparse.Namespace,
    protocol: Path,
) -> tuple[str, str]:
    identity = source_identity(protocol)
    if identity != (args.expected_scorer_sha256, args.expected_protocol_sha256):
        raise engine.ReviewError("verified source snapshot identity changed")
    return identity


engine.source_identity = source_identity
engine.require_source_identity = require_source_identity


def load_report(path_value: str, arm: Arm) -> tuple[dict[str, Any], bytes, Path]:
    path = engine.checked_path(path_value, f"{arm.name} evaluation report")
    data = engine.bounded(path, engine.MAX_REPORT, f"{arm.name} evaluation report")
    if hashlib.sha256(data).hexdigest() != arm.report_sha256:
        raise engine.ReviewError(f"{arm.name} evaluation report digest mismatch")
    value = engine.decode_json(data, f"{arm.name} evaluation report")
    if not isinstance(value, dict):
        raise engine.ReviewError(f"{arm.name} evaluation report must be an object")
    return value, data, path


def expected_previews(report: dict[str, Any], arm: Arm) -> dict[int, dict[str, Any]]:
    if (
        report.get("topology", {}).get("topology") != arm.topology
        or report.get("training_learning_contract") != arm.learning_contract
        or report.get("objective") != OBJECTIVE
        or report.get("checkpoint_weights") != arm.checkpoint_weights
        or tuple(report.get("sample_seeds", ())) != SEEDS
        or report.get("excerpt_samples") != engine.EXCERPT_FRAMES
        or report.get("context_tokens") != 160
        or report.get("target_tokens") != 32
        or report.get("sample_rate") != engine.SAMPLE_RATE
        or report.get("channels") != engine.CHANNELS
        or report.get("evaluation_population") != "held_out"
    ):
        raise engine.ReviewError(f"{arm.name} evaluation report identity changed")

    selected: dict[int, dict[str, Any]] = {}
    previews = report.get("previews")
    if not isinstance(previews, list):
        raise engine.ReviewError(f"{arm.name} evaluation previews are missing")
    for preview in previews:
        if not isinstance(preview, dict):
            raise engine.ReviewError(f"{arm.name} evaluation preview is invalid")
        source = preview.get("source_index")
        if source not in SOURCES or preview.get("block_index") != BLOCK:
            continue
        if source in selected:
            raise engine.ReviewError(f"{arm.name} selected cell is duplicated")
        files = preview.get("files")
        if not isinstance(files, list):
            raise engine.ReviewError(f"{arm.name} preview file list is missing")
        by_control: dict[str, dict[str, Any]] = {}
        for item in files:
            if not isinstance(item, dict) or not isinstance(item.get("control"), str):
                raise engine.ReviewError(f"{arm.name} preview file is invalid")
            control = item["control"]
            if control in by_control:
                raise engine.ReviewError(f"{arm.name} preview control is duplicated")
            by_control[control] = item
        if not set(REPORT_CONTROLS).issubset(by_control):
            raise engine.ReviewError(f"{arm.name} selected preview controls changed")
        selected[source] = {**preview, "by_control": by_control}
    if set(selected) != set(SOURCES):
        raise engine.ReviewError(f"{arm.name} selected cell coverage changed")
    return selected


def require_matched_reports(
    local_report: dict[str, Any],
    dense_report: dict[str, Any],
    local: dict[int, dict[str, Any]],
    dense: dict[int, dict[str, Any]],
) -> None:
    if any(local_report.get(field) != dense_report.get(field) for field in COMMON_REPORT_FIELDS):
        raise engine.ReviewError("evaluation reports do not share the frozen study identity")
    if (
        local_report.get("physical_energy_score", {}).get("direct_baseline")
        != dense_report.get("physical_energy_score", {}).get("direct_baseline")
    ):
        raise engine.ReviewError("evaluation reports do not share the direct baseline")
    for source in SOURCES:
        left = local[source]
        right = dense[source]
        if any(left.get(field) != right.get(field) for field in ("source_index", "block_index", "start_frame", "end_frame")):
            raise engine.ReviewError("selected evaluation coordinates differ")
        for control in ("original", *SHARED_CONTROLS):
            if left["by_control"][control].get("sha256") != right["by_control"][control].get("sha256"):
                raise engine.ReviewError(f"shared {control} preview differs between reports")


def report_control(control: str) -> tuple[str, str]:
    for architecture in ARCHITECTURES:
        prefix = architecture + "-seed-"
        if control.startswith(prefix):
            return architecture, "prior-seed-" + control.removeprefix(prefix)
    return "shared", control


def require_empty_preparation_destinations(output: Path, key_output: Path, ensemble: Path) -> None:
    paths = (output, key_output, ensemble) + tuple(
        response_commitment_path(key_output, phase) for phase in ("quality", "ensemble")
    )
    if any(path_lexists(path) for path in paths):
        raise engine.ReviewError("listening package, key, or response commitment already exists")


def prepare(args: argparse.Namespace) -> None:
    protocol = engine.checked_path(args.protocol, "protocol")
    source_revision = authenticated_source_revision(args, protocol)
    scorer_sha, protocol_sha = require_source_identity(args, protocol)
    local_report, _, local_path = load_report(args.local_report, LOCAL)
    dense_report, _, dense_path = load_report(args.dense_report, DENSE)
    local = expected_previews(local_report, LOCAL)
    dense = expected_previews(dense_report, DENSE)
    require_matched_reports(local_report, dense_report, local, dense)

    custody = engine.checked_path(args.custody_root, "custody root")
    output = engine.checked_path(args.output, "participant package")
    key_output = engine.checked_path(args.key_output, "private key")
    if not custody.is_dir() or output.parent != custody:
        raise engine.ReviewError("participant package must be a direct child of custody root")
    if engine.same_device(local_path, custody) or engine.same_device(dense_path, custody):
        raise engine.ReviewError("participant custody must use another volume")
    custody_device = engine.device_of(custody)
    for source in SOURCES:
        for control in ("original", *SHARED_CONTROLS):
            engine.source_wav(dense[source]["by_control"][control], custody_device)
    if key_output == custody or custody in key_output.parents:
        raise engine.ReviewError("private key must remain outside participant custody")
    if key_output.parent.is_symlink() or not key_output.parent.is_dir():
        raise engine.ReviewError("private key parent is invalid")
    ensemble_output = custody / ENSEMBLE_PACKAGE_NAME
    require_empty_preparation_destinations(output, key_output, ensemble_output)

    staged = Path(tempfile.mkdtemp(prefix=f".{output.name}.staging-", dir=output.parent))
    staged_key = Path(tempfile.mkdtemp(prefix=f".{key_output.name}.staging-", dir=key_output.parent))
    staged.chmod(0o700)
    staged_key.chmod(0o700)
    require_private_path(staged_key, 0o700, "private staging", directory=True, clear_acl=True)
    published = [False, False]
    try:
        secret = os.urandom(32)
        preparation_id = engine.digest(hmac.new(secret, b"preparation", hashlib.sha256).digest())
        quality_identities: dict[str, engine.FileIdentity] = {}
        ensemble_identities: dict[str, engine.FileIdentity] = {}
        quality_key: list[dict[str, Any]] = []
        quality_public: list[dict[str, Any]] = []
        ensembles_key: list[dict[str, Any]] = []
        ensembles_public: list[dict[str, Any]] = []
        deferred = staged_key / "deferred-ensemble"
        deferred.mkdir(mode=0o700)
        require_private_path(deferred, 0o700, "private ensemble", directory=True, clear_acl=True)

        quality_coordinates = tuple(
            f"{source}:{control}" for source in SOURCES for control in QUALITY_CONTROLS
        )
        reference_paths = {
            source: "audio/reference-"
            + hmac.new(secret, f"reference\0{source}".encode(), hashlib.sha256).hexdigest()[:16]
            + ".wav"
            for source in SOURCES
        }
        if len(set(reference_paths.values())) != len(SOURCES):
            raise engine.ReviewError("anonymous reference identity collision")
        reference_key = []
        for source in SOURCES:
            original = engine.source_wav(local[source]["by_control"]["original"], custody_device)
            copied, _ = engine.anonymize(original, False)
            relative = reference_paths[source]
            engine.write_file(staged, relative, copied, quality_identities)
            reference_key.append(
                {
                    "path": relative,
                    "source": source,
                    "block": BLOCK,
                    "source_sha256": local[source]["by_control"]["original"]["sha256"],
                }
            )
        for index, coordinate in enumerate(engine.ordered(secret, "quality", quality_coordinates), start=1):
            source_text, control = coordinate.split(":", 1)
            source = int(source_text)
            architecture, source_control = report_control(control)
            previews = dense if architecture == "dense" else local
            data = engine.source_wav(previews[source]["by_control"][source_control], custody_device)
            copied, _ = engine.anonymize(data, False)
            relative = f"audio/candidate-{index:02}.wav"
            engine.write_file(staged, relative, copied, quality_identities)
            trial_id = f"quality-{index:02}"
            quality_public.append(
                {
                    "trial_id": trial_id,
                    "reference": reference_paths[source],
                    "candidate": relative,
                    "suffix_start_seconds": engine.CONTEXT_FRAMES / engine.SAMPLE_RATE,
                }
            )
            quality_key.append(
                {
                    "trial_id": trial_id,
                    "source": source,
                    "block": BLOCK,
                    "architecture": architecture,
                    "control": control,
                    "source_sha256": previews[source]["by_control"][source_control]["sha256"],
                }
            )

        ensemble_coordinates = tuple(
            f"{architecture}:{source}" for architecture in ARCHITECTURES for source in SOURCES
        )
        for index, coordinate in enumerate(engine.ordered(secret, "ensembles", ensemble_coordinates), start=1):
            architecture, source_text = coordinate.split(":", 1)
            source = int(source_text)
            previews = local if architecture == "local" else dense
            ensemble_id = f"ensemble-{index:02}"
            clips_public = []
            clips_key = []
            seed_controls = tuple(f"prior-seed-{seed}" for seed in SEEDS)
            for clip_index, control in enumerate(engine.ordered(secret, ensemble_id, seed_controls), start=1):
                data = engine.source_wav(previews[source]["by_control"][control], custody_device)
                copied, _ = engine.anonymize(data, True)
                relative = f"ensemble/{ensemble_id}-clip-{clip_index:02}.wav"
                engine.write_file(deferred, relative, copied, ensemble_identities)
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
                {
                    "ensemble_id": ensemble_id,
                    "architecture": architecture,
                    "source": source,
                    "block": BLOCK,
                    "clips": clips_key,
                }
            )

        quality_study = {
            "schema_version": engine.SCHEMA,
            "study_id": STUDY_ID,
            "preparation_id": preparation_id,
            "phase": "quality",
            "quality_trials": quality_public,
        }
        ensemble_study = {
            "schema_version": engine.SCHEMA,
            "study_id": STUDY_ID,
            "preparation_id": preparation_id,
            "phase": "ensemble",
            "ensembles": ensembles_public,
        }
        for root, study, identities in (
            (staged, quality_study, quality_identities),
            (deferred, ensemble_study, ensemble_identities),
        ):
            engine.write_file(root, "study.json", engine.json_bytes(study), identities)
            engine.write_file(root, "review.html", engine.review_html(study), identities)
            engine.write_file(root, "completed", (preparation_id + "\n").encode(), identities)
        for relative in ensemble_identities:
            (deferred / relative).chmod(0o600)
            for parent in (deferred / relative).parents:
                if parent == deferred.parent:
                    break
                parent.chmod(0o700)
        quality_manifest = engine.manifest(staged, quality_identities, STUDY_ID, preparation_id)
        ensemble_manifest = engine.manifest(deferred, ensemble_identities, STUDY_ID, preparation_id)
        key = {
            "schema_version": engine.SCHEMA,
            "study_id": STUDY_ID,
            "preparation_id": preparation_id,
            "preparation_revision": source_revision,
            "custody_device": custody_device,
            "local_report_sha256": "sha256:" + LOCAL_REPORT_SHA256,
            "dense_report_sha256": "sha256:" + DENSE_REPORT_SHA256,
            "references": reference_key,
            "quality_trials": quality_key,
            "ensembles": ensembles_key,
            "quality_package_manifest": quality_manifest,
            "ensemble_package_manifest": ensemble_manifest,
        }
        key_data = engine.json_bytes(key)
        key_sha = engine.digest(key_data)
        contract = {
            "schema_version": engine.SCHEMA,
            "study_id": STUDY_ID,
            "preparation_id": preparation_id,
            "preparation_revision": source_revision,
            "custody_device": custody_device,
            "quality_package_manifest_sha256": engine.digest(engine.json_bytes(quality_manifest)),
            "ensemble_package_manifest_sha256": engine.digest(engine.json_bytes(ensemble_manifest)),
            "key_sha256": key_sha,
            "scorer_sha256": scorer_sha,
            "protocol_sha256": protocol_sha,
        }
        (staged_key / "unblinding-key.json").write_bytes(key_data)
        (staged_key / "unblinding-key.json").chmod(0o600)
        (staged_key / "listening-review-contract.generated.json").write_bytes(engine.json_bytes(contract))
        (staged_key / "listening-review-contract.generated.json").chmod(0o600)
        (staged_key / "completed").write_text(key_sha + "\n")
        (staged_key / "completed").chmod(0o600)
        require_private_tree(
            staged_key / "unblinding-key.json",
            key,
            committed=False,
            ensemble_committed=False,
        )
        if require_source_identity(args, protocol) != (scorer_sha, protocol_sha):
            raise engine.ReviewError("scorer bundle or protocol changed during preparation")
        if output.exists() or key_output.exists():
            raise engine.ReviewError("review package or key appeared during preparation")
        publish_staged_tree(staged_key, key_output, "private key")
        published[1] = True
        publish_staged_tree(staged, output, "quality package")
        published[0] = True
        print(json.dumps(contract, indent=2, sort_keys=True))
    except BaseException as error:
        invalidation_error = None
        for root, was_published in ((output, published[0]), (key_output, published[1])):
            if was_published:
                try:
                    write_failure_marker(root, "preparation failed")
                except engine.ReviewError as marker_error:
                    invalidation_error = invalidation_error or marker_error
        if invalidation_error is not None:
            raise error from invalidation_error
        raise
    finally:
        if staged.exists():
            shutil.rmtree(staged)
        if staged_key.exists():
            shutil.rmtree(staged_key)


def response_commitment_path(key_root: Path, phase: str) -> Path:
    return key_root.parent / f".{key_root.name}.{phase}-response-commitment"


def fsync_file(path: Path, kind: str) -> None:
    flags = os.O_RDONLY | getattr(os, "O_CLOEXEC", 0) | getattr(os, "O_NOFOLLOW", 0)
    try:
        descriptor = os.open(path, flags)
    except OSError as error:
        raise engine.ReviewError(f"could not sync {kind}") from error
    try:
        os.fsync(descriptor)
    except OSError as error:
        raise engine.ReviewError(f"could not sync {kind}") from error
    finally:
        os.close(descriptor)


def fsync_directory(path: Path, kind: str) -> None:
    flags = (
        os.O_RDONLY
        | getattr(os, "O_CLOEXEC", 0)
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_DIRECTORY", 0)
    )
    try:
        descriptor = os.open(path, flags)
    except OSError as error:
        raise engine.ReviewError(f"could not sync {kind}") from error
    try:
        os.fsync(descriptor)
    except OSError as error:
        raise engine.ReviewError(f"could not sync {kind}") from error
    finally:
        os.close(descriptor)


def sync_tree(root: Path, kind: str) -> None:
    for directory, _, files in os.walk(root, topdown=False, followlinks=False):
        current = Path(directory)
        for name in sorted(files):
            fsync_file(current / name, kind)
        fsync_directory(current, kind)


def publish_staged_tree(staged: Path, destination: Path, kind: str) -> None:
    sync_tree(staged, f"staged {kind}")
    if path_lexists(destination):
        raise engine.ReviewError(f"{kind} appeared during publication")
    staged.rename(destination)
    try:
        fsync_directory(destination.parent, f"{kind} parent")
    except engine.ReviewError:
        write_failure_marker(destination, "publication durability failed")
        raise


def run_engine_publication(operation, args: argparse.Namespace, kind: str) -> None:
    engine_path = engine.Path
    class DurablePath(type(Path())):
        def rename(self, target):
            publish_staged_tree(Path(self), Path(target), kind)
            return DurablePath(target)

    engine.Path = DurablePath
    try:
        operation(args)
    finally:
        engine.Path = engine_path


def write_synced_file(path: Path, data: bytes, mode: int, kind: str) -> None:
    flags = (
        os.O_WRONLY
        | os.O_CREAT
        | os.O_EXCL
        | getattr(os, "O_CLOEXEC", 0)
        | getattr(os, "O_NOFOLLOW", 0)
    )
    try:
        descriptor = os.open(path, flags, mode)
    except OSError as error:
        raise engine.ReviewError(f"could not write {kind}") from error
    try:
        require_descriptor_acl(descriptor, kind, clear=True)
        offset = 0
        while offset < len(data):
            written = os.write(descriptor, data[offset:])
            if written == 0:
                raise engine.ReviewError(f"could not write {kind}")
            offset += written
        os.fsync(descriptor)
    except OSError as error:
        raise engine.ReviewError(f"could not write {kind}") from error
    finally:
        os.close(descriptor)


def committed_response(key_root: Path, phase: str, response_data: bytes) -> Path:
    destination = response_commitment_path(key_root, phase)
    if path_lexists(destination):
        require_private_path(destination, 0o700, "response commitment", directory=True)
        entries = {entry.name for entry in os.scandir(destination)}
        if entries != {"response.json", "completed"}:
            raise engine.ReviewError("response commitment tree changed")
        response_path = destination / "response.json"
        completed_path = destination / "completed"
        require_private_path(response_path, 0o600, "response commitment", directory=False)
        require_private_path(completed_path, 0o600, "response commitment", directory=False)
        existing = engine.bounded(response_path, engine.MAX_RESPONSE, "committed response")
        completed = engine.bounded(completed_path, 256, "response commitment marker")
        if existing != response_data or completed.decode(errors="replace").strip() != engine.digest(
            response_data
        ):
            raise engine.ReviewError("response differs from irreversible commitment")
        fsync_file(response_path, "committed response")
        fsync_file(completed_path, "response commitment marker")
        fsync_directory(destination, "response commitment")
        fsync_directory(key_root.parent, "response commitment parent")
        return destination

    parent = key_root.parent
    require_owned_directory(parent, "response commitment parent")
    staged = Path(
        tempfile.mkdtemp(
            prefix=f".{key_root.name}.{phase}-response.staging-",
            dir=parent,
        )
    )
    staged.chmod(0o700)
    require_private_path(staged, 0o700, "response commitment", directory=True, clear_acl=True)
    try:
        write_synced_file(staged / "response.json", response_data, 0o600, "committed response")
        write_synced_file(
            staged / "completed",
            (engine.digest(response_data) + "\n").encode(),
            0o600,
            "response commitment marker",
        )
        fsync_directory(staged, "staged response commitment")
        if path_lexists(destination):
            raise engine.ReviewError("response commitment appeared during publication")
        staged.rename(destination)
        fsync_directory(parent, "response commitment parent")
        return destination
    finally:
        if staged.exists():
            shutil.rmtree(staged)


def quality_contract_after_response_commit(
    key_root: Path,
    preparation_contract: dict[str, Any],
    response: dict[str, Any],
    response_data: bytes,
    key: dict[str, Any],
) -> dict[str, Any]:
    committed_response(key_root, "quality", response_data)
    return engine.quality_contract_fields(
        preparation_contract,
        response_data,
        engine.calibration_passes(response, key),
    )


def commit_engine_ensemble(
    args: argparse.Namespace, key_root: Path, response_path: Path, raw_response: Any, response_data: bytes
) -> None:
    committed_response(key_root, "ensemble", response_data)
    load_json = engine.load_json

    def load_committed_response(path: Path, maximum: int, kind: str):
        value = load_json(path, maximum, kind)
        if path == response_path and kind == "ensemble response":
            if engine.json_bytes(value) != response_data:
                raise engine.ReviewError("ensemble response changed after commitment")
            return raw_response
        return value

    engine.load_json = load_committed_response
    try:
        run_engine_publication(engine.commit_ensemble, args, "ensemble commitment")
    finally:
        engine.load_json = load_json


def commit_quality(args: argparse.Namespace) -> None:
    package = engine.checked_path(args.package, "quality package")
    key_path = engine.checked_path(args.key, "private key")
    contract_path = engine.checked_path(args.contract, "tracked contract")
    protocol = engine.checked_path(args.protocol, "protocol")
    response_path = engine.checked_path(args.response, "quality response")
    engine.require_custody_boundary(package, key_path)
    initial_source_identity = require_source_identity(args, protocol)
    public, _, key, preparation_contract = verify_preparation(
        package,
        key_path,
        contract_path,
        protocol,
        args,
        committed=False,
    )
    raw_response = engine.load_json(response_path, engine.MAX_RESPONSE, "response")
    response = checked_quality_response(raw_response, public)
    response_data = engine.json_bytes(raw_response)
    destination = key_path.parent / "quality-commitment"
    if destination.exists() or destination.is_symlink():
        raise engine.ReviewError("quality response is already committed")
    quality_contract = quality_contract_after_response_commit(
        key_path.parent,
        preparation_contract,
        response,
        response_data,
        key,
    )
    staged = commitment_staging_directory(key_path.parent, "quality")
    try:
        (staged / "response.json").write_bytes(response_data)
        (staged / "response.json").chmod(0o600)
        (staged / "listening-quality-contract.generated.json").write_bytes(
            engine.json_bytes(quality_contract)
        )
        (staged / "listening-quality-contract.generated.json").chmod(0o600)
        (staged / "completed").write_text(quality_contract["quality_response_sha256"] + "\n")
        (staged / "completed").chmod(0o600)
        if require_source_identity(args, protocol) != initial_source_identity:
            raise engine.ReviewError("scorer or protocol changed during quality commitment")
        publish_staged_tree(staged, destination, "quality commitment")
        print(json.dumps(quality_contract, indent=2, sort_keys=True))
    finally:
        if staged.exists():
            shutil.rmtree(staged)


def commit_ensemble(args: argparse.Namespace) -> None:
    package = engine.checked_path(args.package, "quality package")
    ensemble_package = engine.checked_path(args.ensemble_package, "ensemble package")
    key_path = engine.checked_path(args.key, "private key")
    contract_path = engine.checked_path(args.contract, "tracked contract")
    quality_contract_path = engine.checked_path(args.quality_contract, "tracked quality contract")
    protocol = engine.checked_path(args.protocol, "protocol")
    response_path = engine.checked_path(args.response, "ensemble response")
    engine.require_custody_boundary(package, key_path, ensemble_package)
    quality_public, ensemble_public, key, preparation_contract = verify_preparation(
        package, key_path, contract_path, protocol, args, committed=True
    )
    quality_response, quality_contract = engine.verify_quality_commitment(
        key_path, quality_contract_path, preparation_contract, quality_public, key
    )
    engine.require_custody_device(ensemble_package, preparation_contract["custody_device"], "ensemble package")
    if engine.verify_manifest(
        ensemble_package,
        key["ensemble_package_manifest"],
        "ensemble package",
    ) != ensemble_public:
        raise engine.ReviewError("published ensemble study changed")
    require_manifest_custody(ensemble_package, key["ensemble_package_manifest"], "ensemble package")
    raw_response = engine.load_json(response_path, engine.MAX_RESPONSE, "ensemble response")
    ensemble_response = checked_ensemble_response(raw_response, ensemble_public)
    require_same_listener(quality_response, ensemble_response)
    response_data = engine.json_bytes(raw_response)
    commit_engine_ensemble(args, key_path.parent, response_path, raw_response, response_data)


def publish_ensembles(args: argparse.Namespace) -> None:
    run_engine_publication(engine.publish_ensembles, args, "ensemble package")


def rated_row(rating: dict[str, Any], *, seed: int | None = None) -> dict[str, Any]:
    return {
        "plausibility": rating["plausibility"],
        "adherence": rating["adherence"],
        "severity": rating["severity"],
        "notes": rating["notes"],
        "seed": seed,
    }


def threshold_decision(
    local_rows: list[dict[str, Any]],
    cell_reports: list[dict[str, Any]],
    local_direct_plausibility_wins: int,
    local_direct_adherence_nonlosses: int,
    comparative_counts: dict[str, int],
    local_dense_cell_wins: dict[str, int],
    ensemble_by_coordinate: dict[tuple[str, int], int],
) -> dict[str, Any]:
    absolute_checks = {
        "plausibility_coverage": sum(row["plausibility"] >= 3 for row in local_rows) >= 18,
        "adherence_coverage": sum(row["adherence"] >= 3 for row in local_rows) >= 18,
        "no_catastrophic_failure": all(row["severity"] < 4 for row in local_rows),
        "bounded_major_failures": sum(row["severity"] >= 3 for row in local_rows) <= 2,
        "cell_absolute": all(
            report["medians"]["local"]["plausibility"] >= 3
            and report["medians"]["local"]["adherence"] >= 3
            and report["medians"]["local"]["severity"] <= 1
            for report in cell_reports
        ),
        "relative_direct_plausibility": local_direct_plausibility_wins >= 2,
        "relative_direct_adherence": local_direct_adherence_nonlosses >= 2,
        "local_ensemble_diversity": all(
            ensemble_by_coordinate[("local", source)] >= 3 for source in SOURCES
        ),
    }
    comparative_checks = {
        "joint_paired_quality": comparative_counts["joint"] >= 18,
        "joint_cell_medians": local_dense_cell_wins["joint"] >= 2,
        "ensemble_diversity": sum(
            ensemble_by_coordinate[("local", source)]
            > ensemble_by_coordinate[("dense", source)]
            for source in SOURCES
        )
        >= 2,
    }
    absolute_passes = all(absolute_checks.values())
    comparative_passes = all(comparative_checks.values())
    decision = (
        "listening_rejected"
        if not absolute_passes
        else "listening_accepted_architecture_superiority"
        if comparative_passes
        else "listening_accepted_architecture_inconclusive"
    )
    return {
        "decision": decision,
        "passes": absolute_passes,
        "architecture_superiority": comparative_passes,
        "absolute_checks": absolute_checks,
        "comparative_checks": comparative_checks,
    }


def score(args: argparse.Namespace) -> None:
    package = engine.checked_path(args.package, "quality package")
    ensemble_package = engine.checked_path(args.ensemble_package, "ensemble package")
    key_path = engine.checked_path(args.key, "private key")
    contract_path = engine.checked_path(args.contract, "tracked contract")
    quality_contract_path = engine.checked_path(args.quality_contract, "tracked quality contract")
    ensemble_contract_path = engine.checked_path(args.ensemble_contract, "tracked ensemble contract")
    protocol = engine.checked_path(args.protocol, "protocol")
    engine.require_custody_boundary(package, key_path, ensemble_package)
    initial_identity = require_source_identity(args, protocol)
    quality_public, ensemble_public, key, preparation_contract = engine.verify_preparation(
        package,
        key_path,
        contract_path,
        protocol,
        args,
        committed=True,
        ensemble_committed=True,
    )
    if key.get("local_report_sha256") != "sha256:" + LOCAL_REPORT_SHA256 or key.get("dense_report_sha256") != "sha256:" + DENSE_REPORT_SHA256:
        raise engine.ReviewError("reveal key report identity changed")
    quality_response, quality_contract = engine.verify_quality_commitment(
        key_path,
        quality_contract_path,
        preparation_contract,
        quality_public,
        key,
    )
    engine.require_custody_device(ensemble_package, preparation_contract["custody_device"], "ensemble package")
    if engine.verify_manifest(ensemble_package, key["ensemble_package_manifest"], "ensemble package") != ensemble_public:
        raise engine.ReviewError("published ensemble study changed")
    require_manifest_custody(ensemble_package, key["ensemble_package_manifest"], "ensemble package")
    ensemble_response, ensemble_response_sha256 = engine.verify_ensemble_commitment(
        key_path,
        ensemble_contract_path,
        preparation_contract,
        quality_contract,
        ensemble_public,
        quality_response,
    )
    published_response = engine.bounded(
        key_path.parent / "ensemble-commitment" / "response.json", engine.MAX_RESPONSE, "committed ensemble response"
    )
    committed_response(key_path.parent, "ensemble", published_response)
    require_same_listener(quality_response, ensemble_response)

    mapping = {item["trial_id"]: item for item in key["quality_trials"]}
    cells: dict[int, dict[str, Any]] = {
        source: {"local": [], "dense": [], "direct": None, "calibration": None, "identity": None}
        for source in SOURCES
    }
    for trial_id, rating in quality_response["quality"].items():
        identity = mapping[trial_id]
        cell = cells[identity["source"]]
        control = identity["control"]
        if control == "macro-context":
            cell["calibration"] = rated_row(rating)
        elif control == "four-channel-identity":
            cell["identity"] = rated_row(rating)
        elif control == "direct-baseline-autoregressive":
            cell["direct"] = rated_row(rating)
        else:
            architecture, seed_text = control.split("-seed-", 1)
            cell[architecture].append(rated_row(rating, seed=int(seed_text)))
    if any(
        cell["direct"] is None
        or cell["calibration"] is None
        or cell["identity"] is None
        or len(cell["local"]) != len(SEEDS)
        or len(cell["dense"]) != len(SEEDS)
        for cell in cells.values()
    ):
        raise engine.ReviewError("unblinded quality coverage changed")
    if not engine.calibration_passes(quality_response, key):
        raise engine.ReviewError("positive calibration invalidates the review")

    local_rows = [row for cell in cells.values() for row in cell["local"]]
    comparative_counts = {measure: 0 for measure in ("plausibility", "adherence", "severity", "joint")}
    cell_reports = []
    local_direct_plausibility_wins = 0
    local_direct_adherence_nonlosses = 0
    local_dense_cell_wins = {measure: 0 for measure in ("plausibility", "adherence", "severity", "joint")}
    for source, cell in cells.items():
        local_by_seed = {row["seed"]: row for row in cell["local"]}
        dense_by_seed = {row["seed"]: row for row in cell["dense"]}
        if set(local_by_seed) != set(SEEDS) or set(dense_by_seed) != set(SEEDS):
            raise engine.ReviewError("unblinded seed coverage changed")
        for seed in SEEDS:
            local_row = local_by_seed[seed]
            dense_row = dense_by_seed[seed]
            wins = {
                "plausibility": local_row["plausibility"] > dense_row["plausibility"],
                "adherence": local_row["adherence"] > dense_row["adherence"],
                "severity": local_row["severity"] < dense_row["severity"],
            }
            for measure, won in wins.items(): comparative_counts[measure] += won
            comparative_counts["joint"] += all(wins.values())
        medians = {
            architecture: {
                measure: statistics.median(row[measure] for row in cell[architecture])
                for measure in ("plausibility", "adherence", "severity")
            }
            for architecture in ARCHITECTURES
        }
        direct = cell["direct"]
        local_direct_plausibility_wins += medians["local"]["plausibility"] > direct["plausibility"]
        local_direct_adherence_nonlosses += medians["local"]["adherence"] >= direct["adherence"]
        cell_wins = {
            "plausibility": medians["local"]["plausibility"] > medians["dense"]["plausibility"],
            "adherence": medians["local"]["adherence"] > medians["dense"]["adherence"],
            "severity": medians["local"]["severity"] < medians["dense"]["severity"],
        }
        for measure, won in cell_wins.items(): local_dense_cell_wins[measure] += won
        local_dense_cell_wins["joint"] += all(cell_wins.values())
        cell_reports.append(
            {
                "source": source,
                "block": BLOCK,
                "medians": medians,
                "local": sorted(cell["local"], key=lambda row: row["seed"]),
                "dense": sorted(cell["dense"], key=lambda row: row["seed"]),
                "direct": cell["direct"],
                "calibration": cell["calibration"],
                "identity": cell["identity"],
            }
        )
    ensemble_mapping = {item["ensemble_id"]: item for item in key["ensembles"]}
    ensemble_reports = []
    ensemble_by_coordinate: dict[tuple[str, int], int] = {}
    for ensemble_id, rating in ensemble_response["ensembles"].items():
        identity = ensemble_mapping[ensemble_id]
        coordinate = (identity["architecture"], identity["source"])
        if coordinate in ensemble_by_coordinate:
            raise engine.ReviewError("unblinded ensemble coverage is duplicated")
        ensemble_by_coordinate[coordinate] = rating["diversity"]
        ensemble_reports.append(
            {
                "architecture": identity["architecture"],
                "source": identity["source"],
                "block": BLOCK,
                "diversity": rating["diversity"],
                "notes": rating["notes"],
            }
        )
    expected_ensembles = {(architecture, source) for architecture in ARCHITECTURES for source in SOURCES}
    if set(ensemble_by_coordinate) != expected_ensembles:
        raise engine.ReviewError("unblinded ensemble coverage changed")
    decision = threshold_decision(
        local_rows,
        cell_reports,
        local_direct_plausibility_wins,
        local_direct_adherence_nonlosses,
        comparative_counts,
        local_dense_cell_wins,
        ensemble_by_coordinate,
    )
    if require_source_identity(args, protocol) != initial_identity:
        raise engine.ReviewError("scorer bundle or protocol changed during scoring")
    result = {
        "schema_version": engine.SCHEMA,
        "study_id": STUDY_ID,
        "preparation_id": quality_public["preparation_id"],
        "listener_id": quality_response["listener_id"],
        "ensemble_response_sha256": ensemble_response_sha256,
        **decision,
        "comparative_pair_wins": comparative_counts,
        "comparative_cell_wins": local_dense_cell_wins,
        "cells": sorted(cell_reports, key=lambda item: item["source"]),
        "ensembles": sorted(ensemble_reports, key=lambda item: (item["source"], item["architecture"])),
        "local_samples": len(local_rows),
        "dense_samples": sum(len(cell["dense"]) for cell in cells.values()),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


LOCAL_EVIDENCE_NAME = DEFINITION_RELATIVE.name
DENSE_EVIDENCE_NAME = (
    "synth12-haar-macro-prior-stochastic-physical-haar-energy-variogram-mlp256-cap64"
)
KEY_NAME = f"{LOCAL_EVIDENCE_NAME}-listening-key-v2"
QUALITY_PACKAGE_NAME = "synth12-local-innovation-architecture-listening-quality-v2"
ENSEMBLE_PACKAGE_NAME = "synth12-local-innovation-architecture-listening-ensemble-v2"
LOCK_NAME = ".synth12-local-innovation-architecture-listening-v2.lock"
MUTATING_MODES = frozenset(
    {"prepare", "commit-quality", "publish-ensembles", "commit-ensemble"}
)
LOCKED_MODES = MUTATING_MODES | {"score"}


@dataclass(frozen=True)
class OperationPaths:
    run_root: Path
    key_root: Path
    quality_package: Path
    ensemble_package: Path


def absolute_lexical(path: str | Path) -> Path:
    value = Path(path)
    return value if value.is_absolute() else Path.cwd() / value


def operation_paths(args: argparse.Namespace) -> OperationPaths:
    key_root = absolute_lexical(
        args.key_output if args.mode == "prepare" else Path(args.key).parent
    )
    quality_package = absolute_lexical(
        args.output if args.mode == "prepare" else args.package
    )
    custody_root = absolute_lexical(
        args.custody_root if args.mode == "prepare" else quality_package.parent
    )
    run_root = key_root.parent
    ensemble_value = (
        args.output
        if args.mode == "publish-ensembles"
        else getattr(args, "ensemble_package", custody_root / ENSEMBLE_PACKAGE_NAME)
    )
    ensemble_package = absolute_lexical(ensemble_value)
    expected = OperationPaths(
        run_root=run_root,
        key_root=run_root / KEY_NAME,
        quality_package=custody_root / QUALITY_PACKAGE_NAME,
        ensemble_package=custody_root / ENSEMBLE_PACKAGE_NAME,
    )
    actual = OperationPaths(run_root, key_root, quality_package, ensemble_package)
    if actual != expected:
        raise engine.ReviewError("listening operation paths changed")
    if args.mode == "prepare":
        local_report = absolute_lexical(args.local_report)
        dense_report = absolute_lexical(args.dense_report)
        if (
            local_report != run_root / LOCAL_EVIDENCE_NAME / "evaluation-report.json"
            or dense_report != run_root / DENSE_EVIDENCE_NAME / "evaluation-report.json"
        ):
            raise engine.ReviewError("listening evidence paths changed")
    return actual


def require_tracked_input(path_value: str, relative: PurePosixPath, kind: str) -> None:
    path = engine.checked_path(path_value, kind)
    require_canonical_path(path, relative, kind)
    data = engine.bounded(path, 256 * 1024, kind)
    if data != head_blob(relative):
        raise engine.ReviewError(f"{kind} does not match clean HEAD")


def require_phase_contracts(args: argparse.Namespace) -> None:
    if args.mode != "prepare":
        require_tracked_input(
            args.contract,
            DEFINITION_RELATIVE / "listening-review-contract.json",
            "listening contract",
        )
    if args.mode in {"publish-ensembles", "commit-ensemble", "score"}:
        require_tracked_input(
            args.quality_contract,
            DEFINITION_RELATIVE / "listening-quality-contract.json",
            "quality contract",
        )
    if args.mode == "score":
        require_tracked_input(
            args.ensemble_contract,
            DEFINITION_RELATIVE / "listening-ensemble-contract.json",
            "ensemble contract",
        )


def require_isolated_runtime() -> None:
    if not (sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode):
        raise engine.ReviewError("listening scorer requires isolated Python")
    if os.environ.get("PATH") != "/usr/bin:/bin":
        raise engine.ReviewError("listening scorer PATH is not isolated")


@contextlib.contextmanager
def operation_lock(run_root: Path):
    path = run_root / LOCK_NAME
    flags = os.O_RDWR | os.O_CREAT | getattr(os, "O_CLOEXEC", 0) | getattr(os, "O_NOFOLLOW", 0)
    try:
        descriptor = os.open(path, flags, 0o600)
    except OSError as error:
        raise engine.ReviewError("could not open listening operation lock") from error
    try:
        metadata = os.fstat(descriptor)
        if (
            not S_ISREG(metadata.st_mode)
            or metadata.st_uid != os.geteuid()
            or metadata.st_mode & 0o777 != 0o600
        ):
            raise engine.ReviewError("listening operation lock custody changed")
        try:
            fcntl.flock(descriptor, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as error:
            raise engine.ReviewError("another listening operation owns the lock") from error
        yield
    finally:
        os.close(descriptor)


def require_owned_directory(path: Path, kind: str) -> None:
    flags = (
        os.O_RDONLY
        | getattr(os, "O_CLOEXEC", 0)
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_DIRECTORY", 0)
    )
    try:
        descriptor = os.open(path, flags)
    except OSError as error:
        raise engine.ReviewError(f"{kind} custody is invalid") from error
    try:
        metadata = os.fstat(descriptor)
        if metadata.st_uid != os.geteuid() or metadata.st_mode & 0o022:
            raise engine.ReviewError(f"{kind} custody is invalid")
        require_descriptor_acl(descriptor, kind)
    finally:
        os.close(descriptor)


def write_failure_marker(root: Path, reason: str) -> None:
    directory_flags = (
        os.O_RDONLY
        | getattr(os, "O_CLOEXEC", 0)
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_DIRECTORY", 0)
    )
    try:
        directory = os.open(root, directory_flags)
    except OSError as error:
        raise engine.ReviewError("published artifact could not be invalidated") from error
    try:
        directory_metadata = os.fstat(directory)
        if directory_metadata.st_uid != os.geteuid():
            raise engine.ReviewError("published artifact could not be invalidated")
        flags = (
            os.O_WRONLY
            | os.O_CREAT
            | os.O_EXCL
            | getattr(os, "O_CLOEXEC", 0)
            | getattr(os, "O_NOFOLLOW", 0)
        )
        try:
            marker = os.open("failed", flags, 0o600, dir_fd=directory)
        except OSError as error:
            raise engine.ReviewError("published artifact could not be invalidated") from error
        try:
            metadata = os.fstat(marker)
            if not S_ISREG(metadata.st_mode) or metadata.st_uid != os.geteuid():
                raise engine.ReviewError("published artifact could not be invalidated")
            payload = (reason + "\n").encode()
            offset = 0
            while offset < len(payload):
                written = os.write(marker, payload[offset:])
                if written == 0:
                    raise engine.ReviewError("published artifact could not be invalidated")
                offset += written
            os.fsync(marker)
        except OSError as error:
            raise engine.ReviewError("published artifact could not be invalidated") from error
        finally:
            os.close(marker)
        try:
            os.fsync(directory)
        except OSError as error:
            raise engine.ReviewError("published artifact could not be invalidated") from error
    finally:
        os.close(directory)


def invalidate_publication(mode: str, paths: OperationPaths) -> None:
    reason = "source identity changed after publication"
    roots = {
        "prepare": (paths.quality_package, paths.key_root),
        "commit-quality": (paths.key_root / "quality-commitment",),
        "publish-ensembles": (paths.ensemble_package,),
        "commit-ensemble": (paths.key_root / "ensemble-commitment",),
    }[mode]
    for root in roots:
        write_failure_marker(root, reason)


def path_lexists(path: Path) -> bool:
    try:
        os.lstat(path)
    except FileNotFoundError:
        return False
    except OSError as error:
        raise engine.ReviewError("could not inspect listening publication state") from error
    return True


def authenticate_partial_key(paths: OperationPaths, args: argparse.Namespace) -> None:
    key_path = paths.key_root / "unblinding-key.json"
    key = load_private_key(key_path)
    require_private_tree(
        key_path,
        key,
        committed=False,
        ensemble_committed=False,
    )
    contract_path = paths.key_root / "listening-review-contract.generated.json"
    contract_data = engine.bounded(contract_path, 16 * 1024, "generated listening contract")
    contract = engine.decode_json(contract_data, "generated listening contract")
    key_data = engine.bounded(key_path, PRIVATE_KEY_MAX, "private key")
    completed = engine.bounded(paths.key_root / "completed", 256, "key completion marker")
    expected_key_fields = {
        "schema_version",
        "study_id",
        "preparation_id",
        "preparation_revision",
        "custody_device",
        "local_report_sha256",
        "dense_report_sha256",
        "references",
        "quality_trials",
        "ensembles",
        "quality_package_manifest",
        "ensemble_package_manifest",
    }
    expected_contract_fields = {
        "schema_version",
        "study_id",
        "preparation_id",
        "preparation_revision",
        "custody_device",
        "quality_package_manifest_sha256",
        "ensemble_package_manifest_sha256",
        "key_sha256",
        "scorer_sha256",
        "protocol_sha256",
    }
    if (
        not isinstance(contract, dict)
        or set(key) != expected_key_fields
        or set(contract) != expected_contract_fields
        or key.get("schema_version") != engine.SCHEMA
        or contract.get("schema_version") != engine.SCHEMA
        or key.get("study_id") != STUDY_ID
        or key.get("local_report_sha256") != "sha256:" + LOCAL_REPORT_SHA256
        or key.get("dense_report_sha256") != "sha256:" + DENSE_REPORT_SHA256
        or contract.get("study_id") != STUDY_ID
        or contract.get("preparation_id") != key.get("preparation_id")
        or contract.get("preparation_revision") != key.get("preparation_revision")
        or contract.get("scorer_sha256") != args.expected_scorer_sha256
        or contract.get("protocol_sha256") != args.expected_protocol_sha256
        or contract.get("key_sha256") != engine.digest(key_data)
        or completed.decode(errors="replace").strip() != engine.digest(key_data)
        or contract.get("quality_package_manifest_sha256")
        != engine.digest(engine.json_bytes(key.get("quality_package_manifest")))
        or contract.get("ensemble_package_manifest_sha256")
        != engine.digest(engine.json_bytes(key.get("ensemble_package_manifest")))
    ):
        raise engine.ReviewError("interrupted private preparation is unauthenticated")
    require_revision_ancestor(
        key.get("preparation_revision"),
        args.authenticated_source_revision,
    )


def reject_partial_preparation(paths: OperationPaths, args: argparse.Namespace) -> None:
    quality_exists = path_lexists(paths.quality_package)
    key_exists = path_lexists(paths.key_root)
    if path_lexists(paths.ensemble_package):
        raise engine.ReviewError("ensemble package already exists before preparation")
    if quality_exists == key_exists:
        return
    if quality_exists:
        raise engine.ReviewError("interrupted public preparation is unauthenticated")
    authenticate_partial_key(paths, args)
    write_failure_marker(paths.key_root, "preparation publication was interrupted")
    raise engine.ReviewError("interrupted preparation is terminal")


def run_operation(args: argparse.Namespace) -> None:
    require_isolated_runtime()
    paths = operation_paths(args)
    protocol = engine.checked_path(args.protocol, "protocol")
    require_phase_contracts(args)
    source_revision = authenticated_source_revision(args, protocol)
    output = io.StringIO()
    lock = operation_lock(paths.run_root) if args.mode in LOCKED_MODES else contextlib.nullcontext()
    with lock, contextlib.redirect_stdout(output):
        require_owned_directory(paths.run_root, "run root")
        require_private_path(
            paths.quality_package.parent,
            0o700,
            "participant custody root",
            directory=True,
        )
        if args.mode == "prepare":
            reject_partial_preparation(paths, args)
        {
            "prepare": prepare,
            "commit-quality": commit_quality,
            "publish-ensembles": publish_ensembles,
            "commit-ensemble": commit_ensemble,
            "score": score,
        }[args.mode](args)
        try:
            if authenticated_source_revision(args, protocol) != source_revision:
                raise engine.ReviewError("clean source revision changed during execution")
            require_phase_contracts(args)
        except engine.ReviewError:
            if args.mode in MUTATING_MODES:
                invalidate_publication(args.mode, paths)
            raise
    rendered = output.getvalue()
    if len(rendered.encode()) > 1024 * 1024:
        raise engine.ReviewError("listening scorer output exceeded its bound")
    print(rendered, end="")


def parser() -> argparse.ArgumentParser:
    result = argparse.ArgumentParser()
    sub = result.add_subparsers(dest="mode", required=True)
    prepare_parser = sub.add_parser("prepare")
    prepare_parser.add_argument("--local-report", required=True)
    prepare_parser.add_argument("--dense-report", required=True)
    prepare_parser.add_argument("--protocol", required=True)
    prepare_parser.add_argument("--custody-root", required=True)
    prepare_parser.add_argument("--output", required=True)
    prepare_parser.add_argument("--key-output", required=True)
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
    return result


if __name__ == "__main__":
    try:
        arguments = parser().parse_args()
        run_operation(arguments)
    except engine.ReviewError as error:
        raise SystemExit(f"listening review error: {error}") from error
