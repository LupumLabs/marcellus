"""Multi-domain RLVR benchmark evaluation harness, exact `pass@k`, and audited reports."""

from __future__ import annotations

from collections import Counter
from collections.abc import Collection, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import tempfile
from typing import Any

from navier import ActionGapGrader, BarrierWidthGrader, BinaryVerdictGrader, WorkBudget
from navier.rlvr.adapters import (
    _reconcile_partial_coords,
    _validate_coords_fields,
    _verify_spec_against_claims,
)
from navier.rlvr.audit import (
    MAX_AUDIT_LINE_BYTES,
    MAX_AUDIT_RECORDS,
    MAX_AUDIT_TURNS,
    audit_jsonl_file,
    write_trajectories_jsonl,
)
from navier.rlvr.codec import ActionParseError, EnvironmentDomain, _parse_int_bounded
from navier.rlvr.curriculum import (
    ALL_DIFFICULTIES,
    ALL_DOMAINS,
    CurriculumSampler,
    DatasetSplit,
    Difficulty,
    TaskSpec,
    generate_task_spec,
)
from navier.rlvr.rollout import EpisodeTrajectory, PolicyFn, run_interactive_episode

_MAX_DATASET_PHYSICAL_LINES: int = MAX_AUDIT_RECORDS * 2
_COORD_KEYS: tuple[str, ...] = ("domain", "split", "difficulty", "index", "task_id_hex", "seed")


def pass_at_k(n: int, c: int, k: int) -> float:
    """Exact unbiased `pass@k` estimator `1 - comb(n - c, k) / comb(n, k)` (Chen et al.).

    Uses exact integer combinatorics and `Fraction` division before the final
    IEEE-754 cast so large `n` never overflows or suffers cancellation drift.
    """
    for name, val in (("n", n), ("c", c), ("k", k)):
        if type(val) is not int:
            raise TypeError(f"{name} must be an exact int")
    if n < 1:
        raise ValueError("n must be >= 1")
    if not (0 <= c <= n):
        raise ValueError("c must satisfy 0 <= c <= n")
    if not (1 <= k <= n):
        raise ValueError("k must satisfy 1 <= k <= n")
    if n - c < k:
        return 1.0
    if c == 0:
        return 0.0
    fail_prob = Fraction(math.comb(n - c, k), math.comb(n, k))
    return float(Fraction(1) - fail_prob)


@dataclass(frozen=True)
class EvalBucketMetrics:
    """Aggregated evaluation statistics for a slice (domain, difficulty, or overall)."""

    episodes: int
    settled_count: int
    settled_rate: float
    bracket_rate: float
    mean_reward: float
    mean_turns: float
    parse_error_rate: float
    refusal_counts: dict[str, int]

    def to_dict(self) -> dict[str, Any]:
        return {
            "episodes": self.episodes,
            "settled_count": self.settled_count,
            "settled_rate": self.settled_rate,
            "bracket_rate": self.bracket_rate,
            "mean_reward": self.mean_reward,
            "mean_turns": self.mean_turns,
            "parse_error_rate": self.parse_error_rate,
            "refusal_counts": dict(self.refusal_counts),
        }


def _aggregate_trajectories(trajs: Sequence[EpisodeTrajectory]) -> EvalBucketMetrics:
    n = len(trajs)
    if n == 0:
        return EvalBucketMetrics(0, 0, 0.0, 0.0, 0.0, 0.0, 0.0, {})
    settled = sum(1 for t in trajs if t.settled)
    brackets = sum(1 for t in trajs if t.has_bracket)
    mean_reward = math.fsum(t.reward for t in trajs) / float(n)
    total_turns = sum(len(t.turns) for t in trajs)
    parse_errs = sum(1 for t in trajs for turn in t.turns if turn.parse_error is not None)
    refusals: Counter[str] = Counter()
    for t in trajs:
        for turn in t.turns:
            if turn.refusal_kind is not None:
                refusals[turn.refusal_kind] += 1
    return EvalBucketMetrics(
        episodes=n,
        settled_count=settled,
        settled_rate=settled / float(n),
        bracket_rate=brackets / float(n),
        mean_reward=mean_reward,
        mean_turns=total_turns / float(n),
        parse_error_rate=(parse_errs / float(total_turns)) if total_turns > 0 else 0.0,
        refusal_counts=dict(sorted(refusals.items())),
    )


@dataclass(frozen=True)
class EvalSuiteReport:
    """Complete multi-domain RLVR evaluation report with optional zero-trust audit verification."""

    split: DatasetSplit
    domains: tuple[EnvironmentDomain, ...]
    difficulties: tuple[Difficulty, ...]
    tasks_per_slot: int | None
    overall: EvalBucketMetrics
    by_domain: dict[str, EvalBucketMetrics]
    by_difficulty: dict[str, EvalBucketMetrics]
    ledger_path: str | None
    audit_passed: int | None
    audit_failed: int | None
    trajectories: tuple[EpisodeTrajectory, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "split": self.split,
            "domains": list(self.domains),
            "difficulties": list(self.difficulties),
            "tasks_per_slot": self.tasks_per_slot,
            "overall": self.overall.to_dict(),
            "by_domain": {k: v.to_dict() for k, v in self.by_domain.items()},
            "by_difficulty": {k: v.to_dict() for k, v in self.by_difficulty.items()},
            "ledger_path": self.ledger_path,
            "audit_passed": self.audit_passed,
            "audit_failed": self.audit_failed,
        }

    def to_markdown(self) -> str:
        """Render a compact Markdown summary table across all evaluated domains."""
        lines = [
            f"### Navier RLVR Evaluation ({self.split})",
            "",
            "| Domain | Episodes | Settled | Bracket/Cert | Mean Reward | Mean Turns | Parse Err |",
            "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
        ]
        for dom in self.domains:
            m = self.by_domain.get(dom)
            if m is None:
                continue
            lines.append(
                f"| `{dom}` | {m.episodes} | {m.settled_rate:.1%} | {m.bracket_rate:.1%} "
                f"| {m.mean_reward:.4f} | {m.mean_turns:.2f} | {m.parse_error_rate:.1%} |"
            )
        o = self.overall
        lines.append(
            f"| **Overall** | **{o.episodes}** | **{o.settled_rate:.1%}** | **{o.bracket_rate:.1%}** "
            f"| **{o.mean_reward:.4f}** | **{o.mean_turns:.2f}** | **{o.parse_error_rate:.1%}** |"
        )
        if self.audit_passed is not None and self.audit_failed is not None:
            lines.append("")
            lines.append(
                f"Zero-trust ledger audit: {self.audit_passed} passed, {self.audit_failed} failed"
            )
        return "\n".join(lines)


def _resolve_reconciled_record(record: Any, line_no: int) -> TaskSpec:
    """Strictly validate and reconcile EVERY coordinate container in a JSONL dataset row.

    Rejects malformed `ground_truth`, `reward_model.ground_truth`, or `extra_info`
    containers without silently falling back to flat coordinates, reconciles every
    supplied representation, merges optional `seed` claims before regeneration,
    and verifies canonical `task_id_hex` and `seed`.
    """
    if not isinstance(record, Mapping):
        raise ValueError(f"dataset line {line_no}: expected JSON object")

    mapping_sources: list[tuple[str, Mapping[str, Any]]] = []
    if "ground_truth" in record:
        gt = record["ground_truth"]
        if not isinstance(gt, Mapping):
            raise ValueError(f"dataset line {line_no}: ground_truth must be a mapping")
        mapping_sources.append(("ground_truth", gt))
    if "reward_model" in record:
        rm = record["reward_model"]
        if not isinstance(rm, Mapping):
            raise ValueError(f"dataset line {line_no}: reward_model must be a mapping")
        if "ground_truth" in rm:
            rm_gt = rm["ground_truth"]
            if not isinstance(rm_gt, Mapping):
                raise ValueError(
                    f"dataset line {line_no}: reward_model.ground_truth must be a mapping"
                )
            mapping_sources.append(("reward_model.ground_truth", rm_gt))

    canonical: tuple[str, str, str, int, str, int | None] | None = None
    for src_name, src_map in mapping_sources:
        try:
            parsed = _validate_coords_fields(src_map)
        except ValueError as exc:
            raise ValueError(f"dataset line {line_no} ({src_name}): {exc}") from exc
        if canonical is None:
            canonical = parsed
        else:
            if canonical[:5] != parsed[:5]:
                raise ValueError(
                    f"dataset line {line_no}: conflicting task coordinates in '{src_name}'"
                )
            if canonical[5] is not None and parsed[5] is not None and canonical[5] != parsed[5]:
                raise ValueError(f"dataset line {line_no}: conflicting seed in '{src_name}'")
            if canonical[5] is None and parsed[5] is not None:
                canonical = (*canonical[:5], parsed[5])

    has_flat = any(k in record for k in _COORD_KEYS)
    if canonical is None:
        try:
            canonical = _validate_coords_fields(record)
        except ValueError as exc:
            raise ValueError(f"dataset line {line_no}: {exc}") from exc
    elif has_flat:
        try:
            canonical = _reconcile_partial_coords(canonical, record, "top-level")
        except ValueError as exc:
            raise ValueError(f"dataset line {line_no}: {exc}") from exc

    if "extra_info" in record and record["extra_info"] is not None:
        extra = record["extra_info"]
        if not isinstance(extra, Mapping):
            raise ValueError(f"dataset line {line_no}: extra_info must be a mapping")
        try:
            canonical = _reconcile_partial_coords(canonical, extra, "extra_info")
        except ValueError as exc:
            raise ValueError(f"dataset line {line_no}: {exc}") from exc

    dom, spl, diff, idx, claimed_tid, claimed_seed = canonical
    spec = generate_task_spec(dom, spl, diff, idx)  # type: ignore[arg-type]
    _verify_spec_against_claims(spec, claimed_tid, claimed_seed)
    return spec


def _load_dataset_specs(
    dataset_path: Path,
    *,
    split: DatasetSplit,
    allowed_domains: frozenset[str],
    allowed_difficulties: frozenset[str],
    excluded_ids: frozenset[str],
    max_records: int,
) -> list[TaskSpec]:
    specs: list[TaskSpec] = []
    seen_ids: set[str] = set()
    line_no = 0
    with dataset_path.open("rb") as fh:
        while True:
            raw_line = fh.readline(MAX_AUDIT_LINE_BYTES + 1)
            if not raw_line:
                break
            line_no += 1
            if line_no > _MAX_DATASET_PHYSICAL_LINES:
                raise ValueError(
                    f"dataset_path exceeds maximum physical line cap ({_MAX_DATASET_PHYSICAL_LINES})"
                )
            if len(raw_line) > MAX_AUDIT_LINE_BYTES:
                raise ValueError(
                    f"dataset line {line_no} exceeds {MAX_AUDIT_LINE_BYTES} byte cap"
                )
            if not raw_line.strip():
                continue
            if len(specs) >= max_records:
                raise ValueError(f"dataset_path exceeds maximum episode cap ({max_records})")
            try:
                text = raw_line.decode("utf-8")
                obj = json.loads(
                    text,
                    parse_int=_parse_int_bounded,
                    parse_constant=lambda _c: (_ for _ in ()).throw(
                        ValueError("NaN/Infinity forbidden in dataset")
                    ),
                )
            except (UnicodeDecodeError, json.JSONDecodeError, ActionParseError, RecursionError) as exc:
                raise ValueError(f"dataset line {line_no}: invalid JSON: {exc}") from exc

            spec = _resolve_reconciled_record(obj, line_no)
            if spec.split != split:
                raise ValueError(
                    f"dataset line {line_no}: split {spec.split!r} does not match expected {split!r}"
                )
            if spec.domain not in allowed_domains:
                raise ValueError(
                    f"dataset line {line_no}: domain {spec.domain!r} not in allowed domains"
                )
            if spec.difficulty not in allowed_difficulties:
                raise ValueError(
                    f"dataset line {line_no}: difficulty {spec.difficulty!r} not in allowed difficulties"
                )
            if spec.task_id_hex in excluded_ids:
                raise ValueError(
                    f"dataset line {line_no}: held-out contamination detected for task_id_hex {spec.task_id_hex}"
                )
            if spec.task_id_hex in seen_ids:
                raise ValueError(
                    f"dataset line {line_no}: duplicate task_id_hex {spec.task_id_hex}"
                )
            seen_ids.add(spec.task_id_hex)
            specs.append(spec)
    if not specs:
        raise ValueError("dataset_path contains no tasks")
    return specs


def _audit_bound_ledger(
    ledger_file: Path,
    trajs: Sequence[EpisodeTrajectory],
    *,
    grader: BinaryVerdictGrader | None,
    action_grader: ActionGapGrader | None,
    barrier_grader: BarrierWidthGrader | None,
    expected_budget: WorkBudget | None,
    expected_allow_probe: bool,
    strict_parse_errors: bool,
) -> tuple[int, int]:
    """Audit `ledger_file` and bind every audited record 1-to-1 to `trajs`."""
    results = audit_jsonl_file(
        ledger_file,
        grader=grader,
        action_grader=action_grader,
        barrier_grader=barrier_grader,
        expected_budget=expected_budget,
        expected_allow_probe=expected_allow_probe,
        strict_parse_errors=strict_parse_errors,
    )
    if len(results) != len(trajs):
        matched = 0
        for traj, res in zip(trajs, results):
            if (
                res.ok
                and res.task_id_hex == traj.task_id_hex
                and res.verified_reward == traj.reward
                and res.verified_status == traj.final_status
            ):
                matched += 1
        failed = max(len(trajs), len(results)) - matched
        return (matched, failed)

    passed = 0
    failed = 0
    for traj, res in zip(trajs, results, strict=True):
        bound_ok = (
            res.ok
            and res.task_id_hex == traj.task_id_hex
            and res.verified_reward == traj.reward
            and res.verified_status == traj.final_status
        )
        if bound_ok:
            passed += 1
        else:
            failed += 1
    return (passed, failed)


def evaluate_policy_suite(
    policy_fn: PolicyFn,
    *,
    split: DatasetSplit = "test",
    domains: Sequence[EnvironmentDomain] = ALL_DOMAINS,
    difficulties: Sequence[Difficulty] = ALL_DIFFICULTIES,
    tasks_per_slot: int = 2,
    dataset_path: str | Path | None = None,
    exclude_task_ids: Collection[str] = (),
    max_turns: int = 4,
    budget: WorkBudget | None = None,
    grader: BinaryVerdictGrader | None = None,
    action_grader: ActionGapGrader | None = None,
    barrier_grader: BarrierWidthGrader | None = None,
    allow_probe: bool = True,
    ledger_path: str | Path | None = None,
    audit_ledger: bool = True,
    strict_parse_errors: bool = True,
) -> EvalSuiteReport:
    """Run an interactive multi-turn evaluation suite across `(domains x difficulties)`
    or directly over an exported held-out JSONL `dataset_path`.

    When sampling fresh tasks (`dataset_path is None`), shares a single
    [`CurriculumSampler`] across difficulties (matching `export_rlvr_dataset_jsonl`)
    and enforces `exclude_task_ids` to prevent train/validation contamination.
    When `ledger_path` is provided, writes and audits a private snapshot bound
    1-to-1 to the evaluated trajectories before atomically publishing the ledger.
    """
    if type(tasks_per_slot) is not int or tasks_per_slot < 1:
        raise ValueError("tasks_per_slot must be a positive exact int")
    if type(max_turns) is not int or not (1 <= max_turns <= MAX_AUDIT_TURNS):
        raise ValueError(f"max_turns must be an exact int in 1..={MAX_AUDIT_TURNS}")
    if type(allow_probe) is not bool:
        raise TypeError("allow_probe must be a bool")
    if type(audit_ledger) is not bool:
        raise TypeError("audit_ledger must be a bool")
    if type(strict_parse_errors) is not bool:
        raise TypeError("strict_parse_errors must be a bool")
    if split not in ("train", "validation", "test"):
        raise ValueError(f"invalid split {split!r}")
    if isinstance(domains, (str, bytes)) or not isinstance(domains, Sequence):
        raise TypeError("domains must be a non-string Sequence")
    if isinstance(difficulties, (str, bytes)) or not isinstance(difficulties, Sequence):
        raise TypeError("difficulties must be a non-string Sequence")
    if isinstance(exclude_task_ids, (str, bytes)):
        raise TypeError(
            "exclude_task_ids must be a collection of task_id_hex strings, not a bare str"
        )
    if not domains:
        raise ValueError("domains must be non-empty")
    if not difficulties:
        raise ValueError("difficulties must be non-empty")
    norm_domains = tuple(domains)
    norm_difficulties = tuple(difficulties)
    if len(set(norm_domains)) != len(norm_domains):
        raise ValueError("domains must not contain duplicates")
    if len(set(norm_difficulties)) != len(norm_difficulties):
        raise ValueError("difficulties must not contain duplicates")
    for dom in norm_domains:
        if dom not in ALL_DOMAINS:
            raise ValueError(f"invalid domain {dom!r}")
    for diff in norm_difficulties:
        if diff not in ALL_DIFFICULTIES:
            raise ValueError(f"invalid difficulty {diff!r}")

    excluded_set = frozenset(exclude_task_ids)

    specs: list[TaskSpec]
    effective_tasks_per_slot: int | None
    if dataset_path is not None:
        specs = _load_dataset_specs(
            Path(dataset_path),
            split=split,
            allowed_domains=frozenset(norm_domains),
            allowed_difficulties=frozenset(norm_difficulties),
            excluded_ids=excluded_set,
            max_records=MAX_AUDIT_RECORDS,
        )
        effective_tasks_per_slot = None
    else:
        total_requested = len(norm_domains) * len(norm_difficulties) * tasks_per_slot
        if total_requested > MAX_AUDIT_RECORDS:
            raise ValueError(
                f"requested {total_requested} episodes exceeds MAX_AUDIT_RECORDS ({MAX_AUDIT_RECORDS})"
            )
        sampler = CurriculumSampler(
            split,
            domains=norm_domains,
            difficulties=norm_difficulties,
            deduplicate=True,
            exclude_task_ids=excluded_set,
        )
        specs = sampler.sample_batch(total_requested)
        slot_counts = Counter((s.domain, s.difficulty) for s in specs)
        shortfalls = [
            f"{d}/{df}={slot_counts[(d, df)]}"
            for d in norm_domains
            for df in norm_difficulties
            if slot_counts[(d, df)] != tasks_per_slot
        ]
        if shortfalls:
            raise RuntimeError(
                f"could not satisfy tasks_per_slot={tasks_per_slot} across all slots "
                f"(mismatched quotas: {', '.join(shortfalls)})"
            )
        effective_tasks_per_slot = tasks_per_slot

    trajs: list[EpisodeTrajectory] = []
    for spec in specs:
        traj = run_interactive_episode(
            spec,
            policy_fn,
            max_turns=max_turns,
            budget=budget,
            grader=grader,
            action_grader=action_grader,
            barrier_grader=barrier_grader,
            allow_probe=allow_probe,
        )
        trajs.append(traj)

    saved_path: str | None = None
    audit_passed: int | None = None
    audit_failed: int | None = None
    if ledger_path is not None:
        target = Path(ledger_path)
        target.parent.mkdir(parents=True, exist_ok=True)
        fd, tmp_name = tempfile.mkstemp(
            prefix=".navier_eval_ledger_", suffix=".tmp", dir=str(target.parent)
        )
        os.close(fd)
        tmp_path = Path(tmp_name)
        committed = False
        try:
            write_trajectories_jsonl(tmp_path, trajs)
            if audit_ledger:
                audit_passed, audit_failed = _audit_bound_ledger(
                    tmp_path,
                    trajs,
                    grader=grader,
                    action_grader=action_grader,
                    barrier_grader=barrier_grader,
                    expected_budget=budget,
                    expected_allow_probe=allow_probe,
                    strict_parse_errors=strict_parse_errors,
                )
            os.replace(tmp_path, target)
            committed = True
            saved_path = str(target)
        finally:
            if not committed:
                tmp_path.unlink(missing_ok=True)

    by_domain = {
        dom: _aggregate_trajectories([t for t in trajs if t.domain == dom]) for dom in norm_domains
    }
    by_difficulty = {
        diff: _aggregate_trajectories([t for t in trajs if t.difficulty == diff])
        for diff in norm_difficulties
    }
    return EvalSuiteReport(
        split=split,
        domains=norm_domains,
        difficulties=norm_difficulties,
        tasks_per_slot=effective_tasks_per_slot,
        overall=_aggregate_trajectories(trajs),
        by_domain=by_domain,
        by_difficulty=by_difficulty,
        ledger_path=saved_path,
        audit_passed=audit_passed,
        audit_failed=audit_failed,
        trajectories=tuple(trajs),
    )
