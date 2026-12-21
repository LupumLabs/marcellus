"""Deterministic, strictly disjoint JSONL RLVR dataset exporters with SHA-256 manifests.

Guarantees:
- Zero canonical `task_id_hex` overlap across `train`, `validation`, and `test`.
- Single atomic generation publication: `export_train_val_test_splits` stages
  all three splits in an isolated generation directory, verifies disjointness,
  and publishes via a single atomic `manifest.json` replacement so failed or
  concurrent exports never corrupt an existing dataset.
- Lossless u64 seeds: unsigned 64-bit `seed` values are serialized as canonical
  base-10 decimal strings so Arrow/Parquet/JSON dataset loaders never fail or
  round them.
- Zero solution leakage: exported RL prompts and `ground_truth` fields contain
  only canonical task coordinates (`domain`, `split`, `difficulty`, `index`,
  `seed`, `task_id_hex`), never reference proofs or witnesses.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Collection, Iterable, Sequence
import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile
from typing import Any, Literal
import uuid

from navier.rlvr.adapters import build_chat_messages, task_coords_dict
from navier.rlvr.codec import EnvironmentDomain, render_task_prompt
from navier.rlvr.curriculum import (
    ALL_DIFFICULTIES,
    ALL_DOMAINS,
    CurriculumSampler,
    DatasetSplit,
    Difficulty,
    TaskSpec,
)

DatasetRecordFormat = Literal["trl", "verl"]

MAX_EXPORT_RECORDS: int = 262_144
_VALID_RECORD_FORMATS: frozenset[str] = frozenset(("trl", "verl"))


def _atomic_write_chunks(target: Path, chunks: Iterable[bytes]) -> str:
    """Atomically stream `chunks` to `target` and return the hex SHA-256 digest."""
    target.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".navier_ds_", suffix=".tmp", dir=str(target.parent))
    tmp_path = Path(tmp_name)
    hasher = hashlib.sha256()
    committed = False
    try:
        with os.fdopen(fd, "wb") as fh:
            for chunk in chunks:
                hasher.update(chunk)
                fh.write(chunk)
        os.replace(tmp_path, target)
        committed = True
    finally:
        if not committed:
            tmp_path.unlink(missing_ok=True)
    return hasher.hexdigest()


def _validate_sequence_arg(
    name: str, values: Sequence[str], valid: Collection[str]
) -> tuple[str, ...]:
    if isinstance(values, (str, bytes)) or not isinstance(values, Sequence):
        raise TypeError(f"{name} must be a non-string Sequence")
    if not values:
        raise ValueError(f"{name} must be non-empty")
    items = tuple(values)
    for item in items:
        if item not in valid:
            raise ValueError(f"invalid entry {item!r} in {name}")
    if len(set(items)) != len(items):
        raise ValueError(f"{name} must not contain duplicates")
    return items


def _build_record(
    spec: TaskSpec,
    *,
    record_format: DatasetRecordFormat,
    interactive: bool,
    allow_probe: bool,
    system_prompt: str | None,
) -> dict[str, Any]:
    coords = task_coords_dict(spec)
    messages = build_chat_messages(
        spec,
        system_prompt=system_prompt,
        interactive=interactive,
        allow_probe=allow_probe,
    )
    if record_format == "verl":
        # Standard verl RLHF/GRPO record layout: conversational `prompt` plus
        # `reward_model.ground_truth` and `extra_info`.
        return {
            "data_source": f"navier/{spec.domain}",
            "prompt": messages,
            "ability": "formal_verification",
            "reward_model": {
                "style": "rule",
                "ground_truth": coords,
            },
            "extra_info": coords,
        }
    return {
        "data_source": f"navier/{spec.domain}",
        "prompt": render_task_prompt(
            spec.domain, spec.task, interactive=interactive, allow_probe=allow_probe
        ),
        "messages": messages,
        "domain": spec.domain,
        "split": spec.split,
        "difficulty": spec.difficulty,
        "index": spec.index,
        "seed": str(spec.seed),
        "task_id_hex": spec.task_id_hex,
        "ground_truth": coords,
    }


def export_rlvr_dataset_jsonl(
    path: str | Path,
    split: DatasetSplit,
    count: int,
    *,
    domains: Sequence[EnvironmentDomain] = ALL_DOMAINS,
    difficulties: Sequence[Difficulty] = ALL_DIFFICULTIES,
    start_index: int = 0,
    deduplicate: bool = True,
    exclude_task_ids: Collection[str] = (),
    interactive: bool = False,
    allow_probe: bool = True,
    system_prompt: str | None = None,
    record_format: DatasetRecordFormat = "trl",
    max_records: int = MAX_EXPORT_RECORDS,
) -> dict[str, Any]:
    """Export `count` deterministic, zero-leakage RLVR prompts to a UTF-8 JSONL file.

    Supports two record layouts via `record_format`:
    - `"trl"` (default): flat TRL `GRPOTrainer` columns (`prompt`, `messages`,
      `domain`, `split`, `difficulty`, `index`, `seed` as decimal string,
      `task_id_hex`, `ground_truth`).
    - `"verl"`: standard `verl` layout with conversational `prompt`,
      `data_source`, `ability`, `reward_model: {"style": "rule", "ground_truth": ...}`,
      and `extra_info`.
    """
    if type(max_records) is not int or max_records < 1:
        raise ValueError("max_records must be a positive exact int")
    if type(count) is not int or not (0 <= count <= max_records):
        raise ValueError(f"count must be an exact int in 0..={max_records}")
    if type(deduplicate) is not bool:
        raise TypeError("deduplicate must be a bool")
    if type(interactive) is not bool:
        raise TypeError("interactive must be a bool")
    if type(allow_probe) is not bool:
        raise TypeError("allow_probe must be a bool")
    if system_prompt is not None and type(system_prompt) is not str:
        raise TypeError("system_prompt must be a str or None")
    if record_format not in _VALID_RECORD_FORMATS:
        raise ValueError(f"invalid record_format {record_format!r}; expected 'trl' or 'verl'")
    if isinstance(exclude_task_ids, (str, bytes)):
        raise TypeError(
            "exclude_task_ids must be a collection of task_id_hex strings, not a bare str"
        )

    norm_domains = _validate_sequence_arg("domains", domains, ALL_DOMAINS)
    norm_difficulties = _validate_sequence_arg("difficulties", difficulties, ALL_DIFFICULTIES)

    sampler = CurriculumSampler(
        split,
        domains=norm_domains,  # type: ignore[arg-type]
        difficulties=norm_difficulties,  # type: ignore[arg-type]
        start_index=start_index,
        deduplicate=deduplicate,
        exclude_task_ids=exclude_task_ids,
    )

    domain_counts: Counter[str] = Counter()
    difficulty_counts: Counter[str] = Counter()
    exported_ids: set[str] = set()
    written = 0

    def _record_chunks() -> Iterable[bytes]:
        nonlocal written
        for _ in range(count):
            spec = sampler.next_task()
            domain_counts[spec.domain] += 1
            difficulty_counts[spec.difficulty] += 1
            exported_ids.add(spec.task_id_hex)
            written += 1
            rec = _build_record(
                spec,
                record_format=record_format,
                interactive=interactive,
                allow_probe=allow_probe,
                system_prompt=system_prompt,
            )
            yield (json.dumps(rec, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")

    target = Path(path)
    digest = _atomic_write_chunks(target, _record_chunks())
    return {
        "path": str(target),
        "split": split,
        "format": record_format,
        "count": written,
        "sha256": digest,
        "domain_counts": dict(sorted(domain_counts.items())),
        "difficulty_counts": dict(sorted(difficulty_counts.items())),
        "task_ids": frozenset(exported_ids),
    }


def export_train_val_test_splits(
    output_dir: str | Path,
    *,
    train_count: int,
    val_count: int,
    test_count: int,
    domains: Sequence[EnvironmentDomain] = ALL_DOMAINS,
    difficulties: Sequence[Difficulty] = ALL_DIFFICULTIES,
    interactive: bool = False,
    allow_probe: bool = True,
    system_prompt: str | None = None,
    record_format: DatasetRecordFormat = "trl",
    max_records: int = MAX_EXPORT_RECORDS,
) -> dict[str, Any]:
    """Atomically stage and publish strictly disjoint `test`, `validation`, and
    `train` JSONL splits plus a SHA-256 `manifest.json`.

    Samples held-out `test` first, then `validation` excluding `test`, then
    `train` excluding `test | validation`. All three split files are staged in
    an isolated generation directory (`generations/<gen_id>/`), verified for
    disjointness, and published via a single atomic `manifest.json` replacement.
    Any error or interruption leaves an existing published dataset untouched.
    """
    if type(max_records) is not int or max_records < 1:
        raise ValueError("max_records must be a positive exact int")
    for label, cnt in (
        ("train_count", train_count),
        ("val_count", val_count),
        ("test_count", test_count),
    ):
        if type(cnt) is not int or not (0 <= cnt <= max_records):
            raise ValueError(f"{label} must be an exact int in 0..={max_records}")
    if type(interactive) is not bool:
        raise TypeError("interactive must be a bool")
    if type(allow_probe) is not bool:
        raise TypeError("allow_probe must be a bool")
    if system_prompt is not None and type(system_prompt) is not str:
        raise TypeError("system_prompt must be a str or None")
    if record_format not in _VALID_RECORD_FORMATS:
        raise ValueError(f"invalid record_format {record_format!r}; expected 'trl' or 'verl'")
    norm_domains = _validate_sequence_arg("domains", domains, ALL_DOMAINS)
    norm_difficulties = _validate_sequence_arg("difficulties", difficulties, ALL_DIFFICULTIES)

    out_dir = Path(output_dir)
    gens_root = out_dir / "generations"
    gens_root.mkdir(parents=True, exist_ok=True)

    gen_id = f"gen-{uuid.uuid4().hex[:16]}"
    staging_dir = Path(tempfile.mkdtemp(prefix=f".staging_{gen_id}_", dir=str(gens_root)))
    final_gen_dir = gens_root / gen_id
    published_gen = False
    manifest_attempt_started = False

    try:
        test_meta = export_rlvr_dataset_jsonl(
            staging_dir / "test.jsonl",
            "test",
            test_count,
            domains=norm_domains,  # type: ignore[arg-type]
            difficulties=norm_difficulties,  # type: ignore[arg-type]
            interactive=interactive,
            allow_probe=allow_probe,
            system_prompt=system_prompt,
            record_format=record_format,
            max_records=max_records,
        )
        val_meta = export_rlvr_dataset_jsonl(
            staging_dir / "validation.jsonl",
            "validation",
            val_count,
            domains=norm_domains,  # type: ignore[arg-type]
            difficulties=norm_difficulties,  # type: ignore[arg-type]
            exclude_task_ids=test_meta["task_ids"],
            interactive=interactive,
            allow_probe=allow_probe,
            system_prompt=system_prompt,
            record_format=record_format,
            max_records=max_records,
        )
        train_meta = export_rlvr_dataset_jsonl(
            staging_dir / "train.jsonl",
            "train",
            train_count,
            domains=norm_domains,  # type: ignore[arg-type]
            difficulties=norm_difficulties,  # type: ignore[arg-type]
            exclude_task_ids=test_meta["task_ids"] | val_meta["task_ids"],
            interactive=interactive,
            allow_probe=allow_probe,
            system_prompt=system_prompt,
            record_format=record_format,
            max_records=max_records,
        )

        # Belt-and-suspenders disjointness invariant check (not stripped by `python -O`).
        if not (
            test_meta["task_ids"].isdisjoint(val_meta["task_ids"])
            and test_meta["task_ids"].isdisjoint(train_meta["task_ids"])
            and val_meta["task_ids"].isdisjoint(train_meta["task_ids"])
        ):
            raise RuntimeError("split disjointness invariant violated")

        def _public_split(meta: dict[str, Any], filename: str) -> dict[str, Any]:
            pub = {k: v for k, v in meta.items() if k != "task_ids"}
            pub["path"] = str(final_gen_dir / filename)
            pub["relative_path"] = f"generations/{gen_id}/{filename}"
            return pub

        manifest: dict[str, Any] = {
            "schema": "navier.rlvr.dataset_manifest.v1",
            "generation": gen_id,
            "format": record_format,
            "domains": list(norm_domains),
            "difficulties": list(norm_difficulties),
            "interactive": interactive,
            "allow_probe": allow_probe,
            "splits": {
                "train": _public_split(train_meta, "train.jsonl"),
                "validation": _public_split(val_meta, "validation.jsonl"),
                "test": _public_split(test_meta, "test.jsonl"),
            },
        }
        manifest_bytes = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8")

        os.rename(staging_dir, final_gen_dir)
        published_gen = True

        # Once manifest publication starts, never delete `final_gen_dir` in `finally`:
        # an asynchronous BaseException (e.g. KeyboardInterrupt) right after `os.replace`
        # must never leave the newly published manifest pointing at a deleted generation.
        manifest_path = out_dir / "manifest.json"
        manifest_attempt_started = True
        manifest_sha = _atomic_write_chunks(manifest_path, (manifest_bytes,))
        manifest["manifest_path"] = str(manifest_path)
        manifest["manifest_sha256"] = manifest_sha
        return manifest
    finally:
        if not published_gen:
            shutil.rmtree(staging_dir, ignore_errors=True)
        elif not manifest_attempt_started:
            shutil.rmtree(final_gen_dir, ignore_errors=True)
