#!/usr/bin/env python3
"""Regenerate and prove Helena's actual bounded frame-advance leaf."""

from __future__ import annotations

import argparse
from collections.abc import Callable, Iterable, Iterator
from contextlib import ExitStack, contextmanager, suppress
import errno
import hashlib
import json
import os
from pathlib import Path
import re
import selectors
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
from threading import current_thread, main_thread
import time
from typing import BinaryIO


ROOT = Path(__file__).resolve().parents[1]
LANE = ROOT / "proofs/frame_advance"
LEAN_BACKEND = "backends/lean"
LEAF = "crates/helena/src/time/advance.rs"
PROOF = "proofs/frame_advance/Proofs.lean"
VERIFIER = "proofs/verify_frame_advance.py"
INPUTS = (LEAF, PROOF, VERIFIER)
GENERATED = ("Types.lean", "Funs.lean")
PUBLISH_LOCK = ".publish.lock"
STREAM_CHUNK = 64 * 1024
STEP_OUTPUT_LIMIT = 16 * 1024 * 1024
TEXT_OUTPUT_LIMIT = 64 * 1024
GIT_OUTPUT_LIMIT = 128 * 1024 * 1024
GIT_METADATA_LIMIT = 1024 * 1024
GIT_TREE_ENTRIES_LIMIT = 16384
RECORD_LIMIT = 16 * 1024
SOURCE_FILE_LIMIT = 1024 * 1024
LLBC_LIMIT = 8 * 1024 * 1024
TRANSLATOR_LIMIT = 128 * 1024 * 1024
DIAGNOSTIC_LIMIT = 4000
DRAIN_TIMEOUT = 0.5
TRANSLATORS = (
    ("bin/aeneas", "aeneas_sha256"),
    ("charon/bin/charon", "charon_sha256"),
    ("charon/bin/charon-driver", "charon_driver_sha256"),
)
ALIASES = {
    **{Path("Source") / name: Path("../current/Source") / name for name in GENERATED},
    Path("extraction.json"): Path("current/extraction.json"),
}
ALLOWED_AXIOMS = "propext, Classical.choice, Quot.sound"
EXPECTED_THEOREMS = (
    "bounded_end_spec",
    "bounded_end_total",
    "success_iff",
    "refusal_iff",
    "returned_endpoint",
    "two_prefixes_exact",
)
PINS = {
    "aeneas_commit": "daa85d7e89400fa978be83fedbc7e475a83f0889",
    "charon_commit": "340b1af4df92608d0911fc2ba26eef3fd3a30ab4",
    "aeneas_sha256": "7aeaec510f3a5406c75e42433184e14b1c9932332fd93ab58e6263132be5970f",
    "charon_sha256": "01fcfbd1992682f9630481f1197f347c9807dc0793002b6a6506754962ff4803",
    "charon_driver_sha256": "e67ae13134fe4910773fad87282538addcb1bec62161fb32eb75a11beb0c832c",
    "rust_toolchain": "nightly-2026-06-01",
    "rust_commit": "14210df0e27ccd7d9e6a05b8085cbd438e4bbc65",
    "lean_toolchain": "leanprover/lean4:v4.31.0",
    "lean_commit": "68218e876d2a38b1985b8590fff244a83c321783",
}


class VerificationError(Exception):
    pass


class ToolFailure(VerificationError):
    def __init__(self, reason: str, tail: bytes, saved_log: Path | None):
        super().__init__(reason)
        self.tail = tail
        self.saved_log = saved_log

    def __str__(self) -> str:
        reason = super().__str__()
        return f"{reason}\n{os.fsdecode(self.tail)}" if self.tail else reason


class OutputFailure(Exception):
    pass


class TerminationRequested(KeyboardInterrupt):
    pass


@contextmanager
def open_directory(path: Path | str, *, dir_fd: int | None = None) -> Iterator[int]:
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=dir_fd)
    try:
        yield fd
    finally:
        os.close(fd)


@contextmanager
def open_regular_file(path: Path | str, limit: int, *, dir_fd: int | None = None) -> Iterator[BinaryIO]:
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=dir_fd)
    try:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode):
            raise VerificationError(f"{path} must be a regular file")
        if info.st_size > limit:
            raise VerificationError(f"{path} exceeds the {limit}-byte file limit")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            yield stream
    finally:
        os.close(fd)


def read_bounded(path: Path | str, limit: int, *, dir_fd: int | None = None) -> bytes:
    with open_regular_file(path, limit, dir_fd=dir_fd) as stream:
        contents = stream.read(limit + 1)
    if len(contents) > limit:
        raise VerificationError(f"{path} exceeds the {limit}-byte file limit")
    return contents


def digest(path: Path) -> str:
    return hashlib.sha256(read_bounded(path, SOURCE_FILE_LIMIT)).hexdigest()


def snapshot(root: Path = ROOT) -> dict[str, str]:
    return {name: digest(root / name) for name in INPUTS}


def freeze_inputs(root: Path, work: Path, verifier_sha256: str) -> dict[str, str]:
    contents = {name: read_bounded(root / name, SOURCE_FILE_LIMIT) for name in (LEAF, PROOF)}
    leaf = work / LEAF
    leaf.parent.mkdir(parents=True)
    leaf.write_bytes(contents[LEAF])
    (work / "Proofs.lean").write_bytes(contents[PROOF])
    return {VERIFIER: verifier_sha256} | {
        name: hashlib.sha256(content).hexdigest() for name, content in contents.items()
    }


def read_generated_files(source_fd: int) -> dict[str, bytes]:
    actual = set()
    with os.scandir(source_fd) as entries:
        for entry in entries:
            actual.add(entry.name)
            if entry.name not in GENERATED:
                break
    if actual != set(GENERATED):
        raise VerificationError(f"unexpected generated file set: {sorted(actual)}")
    contents = {name: read_bounded(name, SOURCE_FILE_LIMIT, dir_fd=source_fd) for name in GENERATED}
    for name, data in contents.items():
        source = data.decode()
        if re.search(r"(?m)^\s*(axiom|opaque|constant)\b", source) or "sorryAx" in source:
            raise VerificationError(f"unproved generated declaration in {name}")
    return contents


def read_generated(directory: Path) -> dict[str, bytes]:
    with open_directory(directory) as source_fd:
        return read_generated_files(source_fd)


def generated_hashes(contents: dict[str, bytes]) -> dict[str, str]:
    return {name: hashlib.sha256(data).hexdigest() for name, data in contents.items()}


def check_aliases(lane_fd: int) -> None:
    with open_directory("Source", dir_fd=lane_fd) as source_fd:
        for alias, target in ALIASES.items():
            directory = source_fd if alias.parent == Path("Source") else lane_fd
            if os.readlink(alias.name, dir_fd=directory) != str(target):
                raise VerificationError(f"invalid retained evidence alias: {alias}")


def read_evidence(generation: Path, *, dir_fd: int | None = None) -> tuple[bytes, dict[str, bytes]]:
    with (
        open_directory(generation.parent, dir_fd=dir_fd) as generations_fd,
        open_directory(generation.name, dir_fd=generations_fd) as generation_fd,
        open_directory("Source", dir_fd=generation_fd) as source_fd,
    ):
        record = read_bounded("extraction.json", RECORD_LIMIT, dir_fd=generation_fd)
        return record, read_generated_files(source_fd)


def unique_record_object(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result = {}
    for key, value in pairs:
        if key in result:
            raise VerificationError(f"duplicate JSON key {key!r} in extraction record")
        result[key] = value
    return result


def reject_record_constant(token: str) -> None:
    raise VerificationError(f"invalid JSON constant {token!r} in extraction record")


def read_retained(lane: Path) -> tuple[dict, dict[str, bytes]]:
    with open_directory(lane) as lane_fd:
        check_aliases(lane_fd)
        target = os.readlink("current", dir_fd=lane_fd)
        if not re.fullmatch(r"generations/[0-9a-f]{64}", target):
            raise VerificationError(f"invalid retained generation path: {target}")
        relative = Path(target)
        record, contents = read_evidence(relative, dir_fd=lane_fd)
    if hashlib.sha256(record).hexdigest() != relative.name:
        raise VerificationError("extraction record differs from its retained generation digest")
    try:
        parsed = json.loads(record.decode("utf-8"), object_pairs_hook=unique_record_object,
                            parse_constant=reject_record_constant)
        return parsed, contents
    except UnicodeDecodeError as error:
        raise VerificationError("extraction record must be UTF-8 JSON") from error
    except (ValueError, RecursionError) as error:
        raise VerificationError("invalid extraction record JSON") from error


def sync_directory(directory: Path) -> None:
    fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def write_evidence(path: Path, contents: bytes) -> None:
    with path.open("wb") as stream:
        stream.write(contents)
        stream.flush()
        os.fsync(stream.fileno())


def check_live_inputs(inputs: dict[str, str]) -> None:
    if snapshot(ROOT) != inputs:
        raise VerificationError("proof inputs changed during verification")


def acquire_publication_lock(fd: int) -> None:
    from fcntl import LOCK_EX, flock

    flock(fd, LOCK_EX)


def publish_generation(lane: Path, record: bytes, contents: dict[str, bytes], inputs: dict[str, str]) -> None:
    with open_directory(lane) as lane_fd:
        check_aliases(lane_fd)
    generations = lane / "generations"
    if generations.is_symlink():
        raise VerificationError(f"invalid retained generation directory: {generations}")
    generations.mkdir(exist_ok=True)
    generation = generations / hashlib.sha256(record).hexdigest()
    with tempfile.TemporaryDirectory(prefix=".publish-", dir=lane) as directory:
        staging = Path(directory)
        candidate = staging / "generation"
        source = candidate / "Source"
        source.mkdir(parents=True)
        for name in GENERATED:
            write_evidence(source / name, contents[name])
        write_evidence(candidate / "extraction.json", record)
        sync_directory(source)
        sync_directory(candidate)
        try:
            candidate.rename(generation)
        except OSError as error:
            if error.errno not in (errno.EEXIST, errno.ENOTEMPTY):
                raise
            if read_evidence(generation) != (record, contents):
                raise VerificationError(f"retained generation differs from verified evidence: {generation}") from error
        sync_directory(generations)
        link = staging / "current"
        link.symlink_to(generation.relative_to(lane), target_is_directory=True)
        sync_directory(staging)
        lock_flags = os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW | os.O_NONBLOCK
        fd = os.open(lane / PUBLISH_LOCK, lock_flags, 0o600)
        try:
            if not stat.S_ISREG(os.fstat(fd).st_mode):
                raise VerificationError("publication lock must be a regular file")
            acquire_publication_lock(fd)
            check_live_inputs(inputs)
            os.replace(link, lane / "current")
        finally:
            os.close(fd)
        sync_directory(lane)


def axiom_guard(theorem: str) -> str:
    declaration = f"Helena.FrameAdvance.{theorem}"
    return (
        f"/-- info: '{declaration}' depends on axioms: [{ALLOWED_AXIOMS}] -/\n"
        f"#guard_msgs in\n#print axioms {declaration}"
    )


def check_axiom_guards(source: str) -> None:
    """Lint the inline guards before the independent Lean check."""
    theorems = re.findall(r"(?m)^theorem (\w+)\b", source)
    guarded = re.findall(
        r"(?m)^#guard_msgs in\s*\n#print axioms Helena\.FrameAdvance\.(\w+)\s*$", source
    )
    if not theorems or sorted(theorems) != sorted(guarded) or len(set(theorems)) != len(theorems):
        raise VerificationError("every theorem must have exactly one exact axiom guard")
    for theorem in theorems:
        if source.count(axiom_guard(theorem)) != 1:
            raise VerificationError(f"axiom guard for {theorem} differs from the allowed footprint")
    if re.search(r"(?m)^\s*(axiom|opaque|constant)\b", source) or "sorryAx" in source:
        raise VerificationError("unproved declaration in the owned proof")


def check_record(record: dict, inputs: dict[str, str], generated: dict[str, str] | None = None) -> None:
    if not isinstance(record, dict) or set(record) != {"schema", "inputs", "pins", "generated"}:
        raise VerificationError("invalid extraction record schema")
    schema = record["schema"]
    if type(schema) is not int or schema != 1:
        raise VerificationError("extraction record schema must be the integer 1")
    if record["pins"] != PINS:
        raise VerificationError("recorded tool pins differ from the verifier")
    if record["inputs"] != inputs:
        raise VerificationError("source or proof changed; regenerate and recheck before adoption")
    if not isinstance(record["generated"], dict) or set(record["generated"]) != set(GENERATED):
        raise VerificationError("invalid recorded generated file set")
    if generated is not None and record["generated"] != generated:
        raise VerificationError("generated Lean drifted from the extraction record")


def kill_process_group(process: subprocess.Popen) -> None:
    with suppress(ProcessLookupError):
        os.killpg(process.pid, signal.SIGKILL)


@contextmanager
def defer_tool_interrupts() -> Iterator[list[Callable[[], None]]]:
    pending = []
    if current_thread() is not main_thread():
        yield pending
        return
    signals = (signal.SIGINT, signal.SIGTERM)
    originals = {number: signal.getsignal(number) for number in signals}

    def defer(signum, frame):
        if not pending:
            handler = originals[signum]
            pending.append(lambda: handler(signum, frame))

    # Defer Python exceptions in the parent without masking signals in the new child.
    with ExitStack() as restore:
        for number, handler in originals.items():
            if callable(handler):
                restore.callback(signal.signal, number, handler)
                signal.signal(number, defer)
        yield pending


def leader_exited(process: subprocess.Popen) -> bool:
    return os.waitid(os.P_PID, process.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT) is not None


class OutputBudget:
    def __init__(self, limit: int, kind: str):
        self.limit = limit
        self.remaining = limit
        self.kind = kind


def spool_ready_output(selector: selectors.BaseSelector, timeout: float) -> None:
    for key, _ in selector.select(timeout):
        spool, budget = key.data
        try:
            block = os.read(key.fd, min(STREAM_CHUNK, budget.remaining + 1))
        except BlockingIOError:
            continue
        if not block:
            selector.unregister(key.fd)
        elif len(block) > budget.remaining:
            # Read one excess byte to distinguish reaching the exact cap from overflow.
            spool.write(block[:budget.remaining])
            budget.remaining = 0
            selector.unregister(key.fd)
            raise OutputFailure(f"exceeded the {budget.limit}-byte {budget.kind} output limit")
        else:
            spool.write(block)
            budget.remaining -= len(block)


def wait_for_leader(process: subprocess.Popen, selector: selectors.BaseSelector, deadline: float,
                    timeout: float, pending: list[Callable[[], None]]) -> bool:
    while not pending:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise subprocess.TimeoutExpired(process.args, timeout)
        if leader_exited(process):
            return True
        spool_ready_output(selector, min(0.05, remaining))
    return False


def drain_tool_output(selector: selectors.BaseSelector) -> None:
    # The group is already stopped. A pipe can still be held open outside that group.
    deadline = time.monotonic() + DRAIN_TIMEOUT
    while selector.get_map():
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise OutputFailure("did not close its output pipes after group exit")
        spool_ready_output(selector, remaining)


def stop_and_reap(process: subprocess.Popen) -> Exception | None:
    cleanup_failure = None
    try:
        if process.returncode is None:
            # Keep the leader PID reserved while signaling the group, even on normal exit.
            leader_exited(process)
            try:
                kill_process_group(process)
            except PermissionError:
                # Darwin reports EPERM for a zombie-only group. Live same-user workers
                # receive the signal successfully even while the exited leader remains.
                if sys.platform != "darwin" or not leader_exited(process):
                    raise
    except OSError as cleanup:
        cleanup_failure = cleanup
    try:
        process.wait(timeout=5)
    except (subprocess.TimeoutExpired, OSError) as cleanup:
        cleanup_failure = cleanup_failure or cleanup
    return cleanup_failure


def stream_tail(stream: BinaryIO, limit: int) -> bytes:
    size = stream.seek(0, os.SEEK_END)
    stream.seek(max(0, size - limit))
    return stream.read(limit)


def diagnostic_tail(stdout: BinaryIO | None, stderr: BinaryIO) -> bytes:
    tail = b""
    with suppress(OSError):
        tail = stream_tail(stderr, DIAGNOSTIC_LIMIT)
    if stdout is not None:
        with suppress(OSError):
            return stream_tail(stdout, DIAGNOSTIC_LIMIT - len(tail)) + tail
    return tail


def write_tool_log(path: Path, stdout: BinaryIO | None, stderr: BinaryIO) -> None:
    with path.open("wb") as log:
        for stream in (stdout, stderr) if stdout is not None else (stderr,):
            stream.seek(0)
            shutil.copyfileobj(stream, log, STREAM_CHUNK)


def probe_spool(failure_log: Path | None) -> BinaryIO:
    if failure_log is not None:
        with suppress(OSError):
            return tempfile.TemporaryFile(dir=failure_log.parent)
    return tempfile.TemporaryFile()


def save_failure_log(path: Path | None, stdout: BinaryIO | None, stderr: BinaryIO) -> Path | None:
    if path is not None:
        with suppress(OSError):
            write_tool_log(path, stdout, stderr)
            return path
    return None


def invoke(
    command: list[str], cwd: Path, env: dict[str, str], stdout: BinaryIO, stderr: BinaryIO, *,
    timeout: float, output_limit: int, output_kind: str, stdin: BinaryIO | None = None,
    failure_log: Path | None = None, binary_output: bool = False,
) -> int:
    if signal.getsignal(signal.SIGCHLD) == signal.SIG_IGN:
        raise VerificationError("proof verifier requires ownership of unreaped children")
    stdout_budget = OutputBudget(output_limit, output_kind)
    stderr_budget = OutputBudget(TEXT_OUTPUT_LIMIT, "Git diagnostic") if binary_output else stdout_budget
    diagnostic_stdout = None if binary_output else stdout
    deadline = time.monotonic() + timeout
    process = None
    observed_exit = False
    failure = None
    cleanup_failure = None
    saved_log = None
    with defer_tool_interrupts() as pending, selectors.DefaultSelector() as selector:
        try:
            process = subprocess.Popen(
                command, cwd=cwd, env=env, stdin=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                bufsize=0, start_new_session=True,
            )
            for pipe, spool, budget in (
                (process.stdout, stdout, stdout_budget), (process.stderr, stderr, stderr_budget),
            ):
                os.set_blocking(pipe.fileno(), False)
                selector.register(pipe, selectors.EVENT_READ, (spool, budget))
            observed_exit = wait_for_leader(process, selector, deadline, timeout, pending)
        except (subprocess.TimeoutExpired, KeyboardInterrupt, OSError, OutputFailure) as error:
            if process is None:
                if isinstance(error, OSError) and failure_log is not None:
                    with suppress(OSError):
                        failure_log.write_bytes(os.fsencode(f"{command[0]} failed to launch: {error}\n"))
                raise
            failure = error
        finally:
            if process is not None:
                try:
                    cleanup_failure = stop_and_reap(process)
                    drain_tool_output(selector)
                except (OSError, OutputFailure) as error:
                    if failure is None and not pending:
                        failure = error
                finally:
                    for pipe in (process.stdout, process.stderr):
                        with suppress(OSError):
                            pipe.close()
                if failure is not None or pending or cleanup_failure is not None:
                    saved_log = save_failure_log(failure_log, diagnostic_stdout, stderr)

    if cleanup_failure is None:
        if isinstance(failure, KeyboardInterrupt):
            raise failure
        if pending:
            pending[0]()
            raise ToolFailure(f"{command[0]} interrupted", diagnostic_tail(diagnostic_stdout, stderr), saved_log)
    messages = []
    if observed_exit and process.returncode and (failure is not None or cleanup_failure is not None):
        messages.append(f"{command[0]} failed with exit status {process.returncode}")
    if isinstance(failure, subprocess.TimeoutExpired):
        messages.append(f"{command[0]} timed out after {timeout} seconds")
    elif isinstance(failure, OutputFailure):
        messages.append(f"{command[0]} {failure}")
    elif isinstance(failure, OSError):
        messages.append(f"Could not capture {command[0]} output ({failure})")
    if cleanup_failure is not None:
        messages.append(f"Could not stop {command[0]} ({cleanup_failure})")
    if messages:
        raise ToolFailure(". ".join(messages), diagnostic_tail(diagnostic_stdout, stderr), saved_log) from failure
    return process.returncode


def capture(command: list[str], cwd: Path, env: dict[str, str], failure_log: Path | None = None) -> str:
    with probe_spool(failure_log) as stdout, probe_spool(failure_log) as stderr:
        status = invoke(command, cwd, env, stdout, stderr, timeout=120, failure_log=failure_log,
                        output_limit=TEXT_OUTPUT_LIMIT, output_kind="text")
        if status:
            raise ToolFailure(f"{command[0]} failed with exit status {status}", diagnostic_tail(stdout, stderr),
                              save_failure_log(failure_log, stdout, stderr))
        stdout.seek(0)
        data = stdout.read(TEXT_OUTPUT_LIMIT)
        return data.decode().replace("\r\n", "\n").replace("\r", "\n").strip()


def contains_unproved_axiom(stdout: BinaryIO, stderr: BinaryIO) -> bool:
    needle = b"sorryAx"
    carry = b""
    for stream in (stdout, stderr):
        stream.seek(0)
        while block := stream.read(STREAM_CHUNK):
            data = carry + block
            if needle in data:
                return True
            carry = data[-(len(needle) - 1):]
    return False


def run(command: list[str], cwd: Path, env: dict[str, str], log: Path, *, timeout: float = 600) -> None:
    with tempfile.TemporaryFile(dir=cwd) as stdout, tempfile.TemporaryFile(dir=cwd) as stderr:
        status = invoke(command, cwd, env, stdout, stderr, timeout=timeout, failure_log=log,
                        output_limit=STEP_OUTPUT_LIMIT, output_kind="compiler")
        if status:
            message = f"{command[0]} failed with exit status {status}"
        elif contains_unproved_axiom(stdout, stderr):
            message = f"verification failed because {command[0]} reported sorryAx"
        else:
            write_tool_log(log, stdout, stderr)
            return
        raise ToolFailure(message, diagnostic_tail(stdout, stderr), save_failure_log(log, stdout, stderr))


def compile_lean(module: str, lean: str, cwd: Path, work: Path, env: dict[str, str]) -> None:
    run([lean, "-DwarningAsError=true", "--root=" + str(work), "-o",
         str(work / (module + ".olean")), str(work / (module + ".lean"))],
        cwd, env, work / (module.replace("/", "-") + ".log"))


def check_compiled_axioms(lean: str, cwd: Path, work: Path, env: dict[str, str]) -> None:
    guards = "\n\n".join(axiom_guard(theorem) for theorem in EXPECTED_THEOREMS)
    (work / "ProofAxioms.lean").write_text(f"import Proofs\n\n{guards}\n")
    compile_lean("ProofAxioms", lean, cwd, work, env)


def check_revision(directory: Path, expected: str, env: dict[str, str], failure_log: Path) -> None:
    if capture(["git", "--no-replace-objects", "rev-parse", "--verify", "HEAD"], directory, env, failure_log) != expected:
        raise VerificationError(f"off-pin source checkout: {directory}")


@contextmanager
def git_batch(source: Path, oids: Iterable[bytes], env: dict[str, str],
              failure_log: Path) -> Iterator[BinaryIO]:
    with (
        probe_spool(failure_log) as queries,
        probe_spool(failure_log) as stdout,
        probe_spool(failure_log) as stderr,
    ):
        for oid in oids:
            queries.write(oid + b"\n")
        queries.seek(0)
        status = invoke(["git", "--no-replace-objects", "cat-file", "--batch"], source, env, stdout, stderr,
                        timeout=120, stdin=queries, failure_log=failure_log, binary_output=True,
                        output_limit=GIT_OUTPUT_LIMIT, output_kind="Git object")
        if status:
            saved_log = save_failure_log(failure_log, None, stderr)
            raise ToolFailure(f"git cat-file failed with exit status {status} in {source}",
                              diagnostic_tail(None, stderr), saved_log)
        stdout.seek(0)
        yield stdout
        if stdout.read(1):
            raise VerificationError(f"trailing data in Git object batch from {source}")


def git_object_chunks(objects: BinaryIO, oid: bytes, kind: bytes, limit: int) -> Iterator[bytes]:
    label = f"Git {kind.decode()} {oid.decode()}"
    header = objects.readline(256)
    prefix = oid + b" " + kind + b" "
    size_text = header[len(prefix):-1]
    if not header.startswith(prefix) or not header.endswith(b"\n") or not re.fullmatch(rb"0|[1-9][0-9]*", size_text):
        raise VerificationError(f"invalid {label} batch header")
    remaining = int(size_text)
    if remaining > limit:
        raise VerificationError(f"{label} exceeds the {limit}-byte object limit")
    checksum = hashlib.sha1(kind + b" " + size_text + b"\0")
    while remaining:
        block = objects.read(min(STREAM_CHUNK, remaining))
        if not block:
            raise VerificationError(f"incomplete {label} payload")
        checksum.update(block)
        remaining -= len(block)
        yield block
    if objects.read(1) != b"\n":
        raise VerificationError(f"invalid {label} batch terminator")
    if checksum.hexdigest().encode() != oid:
        raise VerificationError(f"{label} digest does not match its object ID")


def git_tree_entries(data: bytes, oid: bytes) -> Iterator[tuple[bytes, bytes, bytes]]:
    start = 0
    names = set()
    while start < len(data):
        space = data.find(b" ", start, start + 7)
        end = data.find(b"\0", space + 1, space + 257)
        mode = data[start:space]
        name = data[space + 1:end]
        if (space < 0 or end < 0 or end + 21 > len(data)
                or mode not in (b"40000", b"100644", b"100755", b"120000", b"160000")
                or name in (b"", b".", b"..") or b"/" in name or name in names):
            raise VerificationError(f"invalid entry in Git tree {oid.decode()}")
        names.add(name)
        yield mode, name, data[end + 1:end + 21].hex().encode()
        start = end + 21


def pinned_tree(source: Path, revision: str, subtree: Path, env: dict[str, str], failure_log: Path) -> bytes:
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise VerificationError(f"invalid SHA-1 Git commit pin: {revision}")
    oid = revision.encode()
    with git_batch(source, [oid], env, failure_log) as objects:
        commit = b"".join(git_object_chunks(objects, oid, b"commit", GIT_METADATA_LIMIT))
    match = re.match(rb"tree ([0-9a-f]{40})\n", commit)
    if match is None or b"\n\n" not in commit:
        raise VerificationError(f"invalid tree reference in Git commit {revision}")
    oid = match[1]
    for part in subtree.parts:
        with git_batch(source, [oid], env, failure_log) as objects:
            data = b"".join(git_object_chunks(objects, oid, b"tree", GIT_METADATA_LIMIT))
        selected = None
        for mode, name, child in git_tree_entries(data, oid):
            if name == os.fsencode(part) and mode == b"40000":
                selected = child
        if selected is None:
            raise VerificationError(f"missing directory {part} in pinned Git tree {oid.decode()}")
        oid = selected
    return oid


def materialize_tree(source: Path, revision: str, dest: Path, env: dict[str, str], failure_log: Path, *,
                     subtree: Path = Path()) -> None:
    """Materialize only the bytes authenticated by the pinned Git commit."""
    root_tree = pinned_tree(source, revision, subtree, env, failure_log)
    dest.mkdir(parents=True)
    frontier = [(root_tree, dest)]
    files = []
    entries_left = GIT_TREE_ENTRIES_LIMIT
    while frontier:
        children = []
        with git_batch(source, (oid for oid, _ in frontier), env, failure_log) as objects:
            for oid, parent in frontier:
                data = b"".join(git_object_chunks(objects, oid, b"tree", GIT_METADATA_LIMIT))
                for mode, name, child in git_tree_entries(data, oid):
                    entries_left -= 1
                    if entries_left < 0:
                        raise VerificationError(f"pinned {source} tree exceeds {GIT_TREE_ENTRIES_LIMIT} entries")
                    path = parent / os.fsdecode(name)
                    if name.lower() in (b".git", b".lake"):
                        raise VerificationError(f"unexpected path in pinned {source} tree: {path}")
                    if mode in (b"40000", b"160000"):
                        path.mkdir()
                        # Lake dependencies are supplied separately from the committed manifest.
                        if mode == b"40000":
                            children.append((child, path))
                    else:
                        files.append((mode, child, path))
        frontier = children

    links = []
    with git_batch(source, (oid for _, oid, _ in files), env, failure_log) as objects:
        for mode, oid, path in files:
            if mode == b"120000":
                target = b"".join(git_object_chunks(objects, oid, b"blob", TEXT_OUTPUT_LIMIT))
                path.symlink_to(os.fsdecode(target))
                links.append(path)
            else:
                with path.open("xb") as output:
                    for block in git_object_chunks(objects, oid, b"blob", GIT_OUTPUT_LIMIT):
                        output.write(block)
                if mode == b"100755":
                    path.chmod(path.stat().st_mode | 0o111)
    for link in links:
        if not link.resolve().is_relative_to(dest.resolve()):
            raise VerificationError(f"symlink leaves its pinned source tree: {link}")


def materialize_library(root: Path, work: Path, env: dict[str, str]) -> tuple[Path, Path, dict[Path, str]]:
    library = work / "AeneasLean"
    failure_log = work / "tool-failure.log"
    materialize_tree(root, PINS["aeneas_commit"], library, env, failure_log, subtree=Path(LEAN_BACKEND))
    if read_bounded(library / "lean-toolchain", TEXT_OUTPUT_LIMIT).decode().strip() != PINS["lean_toolchain"]:
        raise VerificationError("Aeneas Lean toolchain differs from the pin")
    manifest = json.loads(read_bounded(library / "lake-manifest.json", TEXT_OUTPUT_LIMIT))
    dependencies = {}
    local_packages = []
    for package in manifest["packages"]:
        relative = Path(manifest["packagesDir"]) / package["name"]
        checkout = root / LEAN_BACKEND / relative
        revision = package["rev"]
        check_revision(checkout, revision, env, failure_log)
        materialize_tree(checkout, revision, library / relative, env, failure_log)
        dependencies[checkout] = revision
        local_packages.append(package | {"type": "path", "dir": str(relative / (package["subDir"] or ""))})
    # Use the pinned manifest's package identities with local, committed sources.
    overrides = work / "lake-local-packages.json"
    overrides.write_text(json.dumps({"version": manifest["version"], "packages": local_packages}))
    return library, overrides, dependencies


def freeze_translators(root: Path, work: Path) -> tuple[Path, Path]:
    binaries = work / "translators"
    binaries.mkdir()
    for relative, pin in TRANSLATORS:
        original = root / relative
        copied = binaries / original.name
        checksum = hashlib.sha256()
        remaining = TRANSLATOR_LIMIT
        with open_regular_file(original, remaining) as executable, copied.open("xb") as output:
            while block := executable.read(min(STREAM_CHUNK, remaining + 1)):
                if len(block) > remaining:
                    raise VerificationError(f"{original} exceeds the {TRANSLATOR_LIMIT}-byte file limit")
                output.write(block)
                checksum.update(block)
                remaining -= len(block)
        if checksum.hexdigest() != PINS[pin]:
            raise VerificationError(f"off-pin translator binary: {original}")
        copied.chmod(0o500)
    # The launcher resolves charon-driver relative to its own executable.
    return binaries / "aeneas", binaries / "charon"


def check_toolchains(root: Path, charon: Path, work: Path, env: dict[str, str], failure_log: Path) -> None:
    check_revision(root, PINS["aeneas_commit"], env, failure_log)
    check_revision(root / "charon", PINS["charon_commit"], env, failure_log)
    if capture([str(charon), "toolchain-version"], work, env, failure_log) != PINS["rust_toolchain"]:
        raise VerificationError("Charon Rust compiler differs from the pin")
    rust_version = capture(["rustup", "run", PINS["rust_toolchain"], "rustc", "-vV"], work, env, failure_log)
    if f"commit-hash: {PINS['rust_commit']}\n" not in rust_version + "\n":
        raise VerificationError("Rust compiler executable differs from the pin")


def verification_env() -> dict[str, str]:
    prefixes = ("CHARON_", "GIT_", "LAKE_", "LEAN_")
    env = {name: value for name, value in os.environ.items() if not name.startswith(prefixes)}
    for name in ("LEAN", "RUSTC_BOOTSTRAP", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"):
        env.pop(name, None)
    env["ELAN_TOOLCHAIN"] = PINS["lean_toolchain"]
    env["RUSTUP_TOOLCHAIN"] = PINS["rust_toolchain"]
    env["GIT_NO_LAZY_FETCH"] = "1"
    env["GIT_ALLOW_PROTOCOL"] = ""
    return env


def verify(root: Path, work: Path, mode: str, verifier_sha256: str) -> dict:
    env = verification_env()
    failure_log = work / "tool-failure.log"
    inputs = freeze_inputs(ROOT, work, verifier_sha256)
    check_axiom_guards(read_bounded(work / "Proofs.lean", SOURCE_FILE_LIMIT).decode())
    if mode == "check":
        record, retained = read_retained(LANE)
        check_record(record, inputs, generated_hashes(retained))
    aeneas, charon = freeze_translators(root, work)
    check_toolchains(root, charon, work, env, failure_log)
    library, overrides, dependencies = materialize_library(root, work, env)
    run([str(charon), "rustc", "--preset=aeneas", "--error-on-warnings", "--abort-on-error",
         "--dest-file", str(work / "advance.llbc"), "--", "--edition", "2024",
         "--crate-type", "lib", "--crate-name", "helena_frame_advance", "-A", "dead_code", LEAF],
        work, env, work / "charon.log")
    if json.loads(read_bounded(work / "advance.llbc", LLBC_LIMIT))["has_errors"]:
        raise VerificationError("Charon emitted an incomplete graph")
    run([str(aeneas), "-backend", "lean", "-split-files", "-sequential", "-checks",
         "-warnings-as-errors", "-abort-on-error", "-no-progress-bar", "-namespace",
         "HelenaFrameAdvanceSource", "-subdir", "Source", "-dest", str(work), str(work / "advance.llbc")],
        work, env, work / "aeneas.log")
    contents = read_generated(work / "Source")
    generated = generated_hashes(contents)
    if mode == "check":
        check_record(record, inputs, generated)
        for name in GENERATED:
            if contents[name] != retained[name]:
                raise VerificationError(f"fresh generated output differs: {name}")
    lean = capture(["elan", "which", "lean"], library, env, failure_log)
    version = capture([lean, "--version"], library, env, failure_log)
    if not version.startswith("Lean (version 4.31.0,") or PINS["lean_commit"] not in version:
        raise VerificationError("Lean executable differs from the pin")
    lake = [str(Path(lean).with_name("lake")), "--no-cache", f"--packages={overrides}"]
    lake_env = env | {
        "LAKE_ARTIFACT_CACHE": "false",
        "LAKE_CACHE_DIR": "",
        "LAKE_CONFIG": str(work / "lake-config.toml"),
        "GIT_CEILING_DIRECTORIES": str(work),
    }
    run([*lake, "build", "Aeneas"], library, lake_env, work / "library.log", timeout=1800)
    env["LEAN_PATH"] = str(work) + os.pathsep + capture(
        [*lake, "env", "printenv", "LEAN_PATH"], library, lake_env, failure_log
    )
    for module in ("Source/Types", "Source/Funs", "Proofs"):
        compile_lean(module, lean, library, work, env)
    check_compiled_axioms(lean, library, work, env)
    check_toolchains(root, charon, work, env, failure_log)
    for checkout, revision in dependencies.items():
        check_revision(checkout, revision, env, failure_log)
    check_live_inputs(inputs)
    result = {"schema": 1, "inputs": inputs, "pins": PINS, "generated": generated}
    record_bytes = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    (work / "extraction.json").write_bytes(record_bytes)
    if mode == "generate":
        publish_generation(LANE, record_bytes, contents, inputs)
    return result


def main(verifier_sha256: str) -> int:
    if os.name != "posix":
        print("frame advance: proof verifier requires a POSIX host", file=sys.stderr)
        return 1
    waitid_symbols = ("waitid", "P_PID", "WEXITED", "WNOHANG", "WNOWAIT")
    if not all(hasattr(os, name) for name in waitid_symbols):
        print("frame advance: proof verifier requires non-reaping waitid", file=sys.stderr)
        return 1
    signal.signal(signal.SIGCHLD, signal.SIG_DFL)
    signal.signal(signal.SIGTERM, request_termination)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", choices=("check", "generate"), default="check")
    parser.add_argument("--aeneas-root", default=os.environ.get("AENEAS_ROOT"))
    parser.add_argument("--output", type=Path, help="retain input copies, LLBC, Lean, logs and checked artifacts in a new directory")
    args = parser.parse_args()
    try:
        if not args.aeneas_root:
            raise VerificationError("set AENEAS_ROOT or pass --aeneas-root; see proofs/frame_advance/README.adoc")
        root = Path(args.aeneas_root).resolve()
        if args.output:
            work = args.output.resolve()
            work.mkdir(mode=0o700, parents=True, exist_ok=False)
            verify(root, work, args.mode, verifier_sha256)
        else:
            with tempfile.TemporaryDirectory(prefix=".work-", dir=LANE) as directory:
                verify(root, Path(directory), args.mode, verifier_sha256)
        print(f"frame advance: {args.mode} passed (fresh checked extraction and six guarded theorems)")
        return 0
    except ToolFailure as error:
        print(f"frame advance: {error}", file=sys.stderr)
        if args.output and error.saved_log is not None:
            print(f"Full log at {error.saved_log}", file=sys.stderr)
        elif not args.output:
            print("Use --output to retain tool logs.", file=sys.stderr)
        return 1
    except (VerificationError, OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        print(f"frame advance: {error}", file=sys.stderr)
        return 1
    except KeyboardInterrupt as error:
        print("frame advance: interrupted", file=sys.stderr)
        return 128 + (signal.SIGTERM if isinstance(error, TerminationRequested) else signal.SIGINT)


def request_termination(_signum, _frame) -> None:
    raise TerminationRequested


def run_verifier(path: Path) -> int:
    # Bind the digest to the same bytes Python compiles, even if the checkout is edited.
    if os.name != "posix":
        return main("")
    try:
        source = read_bounded(path, SOURCE_FILE_LIMIT)
    except (OSError, VerificationError) as error:
        print(f"frame advance: {error}", file=sys.stderr)
        return 1
    namespace = {"__file__": str(path), "__name__": "_verify_frame_advance_snapshot"}
    exec(compile(source, str(path), "exec", dont_inherit=True), namespace)
    return namespace["main"](hashlib.sha256(source).hexdigest())


if __name__ == "__main__":
    raise SystemExit(run_verifier(Path(__file__).resolve()))
