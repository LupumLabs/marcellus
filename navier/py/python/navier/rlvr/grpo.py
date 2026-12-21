"""GIL-free parallel GRPO / RLOO / Dr. GRPO group rollout scoring over Navier verifiers."""

from __future__ import annotations

from collections import Counter
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Any, Literal

from navier import (
    ActionGapGrader,
    BarrierWidthGrader,
    BinaryVerdictGrader,
    FilmTask,
    WorkBudget,
    WorkUsage,
    evaluate_action_batch,
    evaluate_barrier_batch,
    evaluate_film_batch,
    verify_observation_batch,
    verify_residue_sign_batch,
    verify_unit_sign_batch,
)
from navier.rlvr.codec import ActionParseError, EnvironmentDomain, parse_action
from navier.rlvr.curriculum import TaskSpec

AdvantageMode = Literal["grpo", "rloo", "dr_grpo"]
_VALID_MODES: frozenset[str] = frozenset(("grpo", "rloo", "dr_grpo"))
_U64_MAX: int = (1 << 64) - 1

# Conservative native batch payload ceiling (< 32 MiB Rust cumulative decode cap).
_CHUNK_BYTE_TARGET: int = 16 * 1024 * 1024

# Mirrors `DEFAULT_*_BUDGET` constants in `navier-env`.
_DEFAULT_BUDGETS: dict[EnvironmentDomain, WorkBudget] = {
    "unit_sign": WorkBudget(250_000, 16_384, 16),
    "action": WorkBudget(2_000_000_000, 100_000, 16),
    "film": WorkBudget(20_000, 100_000, 64),
    "residue_sign": WorkBudget(500_000, 10_000, 32),
    "observation": WorkBudget(1_000_000, 10_000, 32),
    "barrier": WorkBudget(4_000_000, 4_096, 8),
}


@dataclass(frozen=True)
class CandidateResult:
    """Verified outcome, exact reward, and group advantage for one candidate completion."""

    reward: float
    advantage: float
    settled: bool
    has_bracket: bool
    work_penalty: float
    outcome: str
    parse_error: str | None
    refusal_kind: str | None
    usage: WorkUsage | None
    raw_result: dict[str, Any] | None


@dataclass(frozen=True)
class GroupScoreResult:
    """Aggregated group metrics and per-candidate advantages for one prompt task."""

    task_id_hex: str
    domain: EnvironmentDomain
    candidates: tuple[CandidateResult, ...]
    mean_reward: float
    std_reward: float
    pass_rate: float
    parse_error_rate: float
    refusal_counts: dict[str, int]


def normalized_work_ratio(usage: WorkUsage, budget: WorkBudget) -> float:
    """Mean normalized resource utilization in `[0.0, 1.0]`, matching `navier-env`."""
    total = 0.0
    dims = 0
    for used, cap in (
        (usage.read_words, budget.max_read_words),
        (usage.rounds, budget.max_rounds),
        (usage.actions, budget.max_actions),
    ):
        if 0 < cap < _U64_MAX:
            total += float(min(used, cap)) / float(cap)
            dims += 1
    if dims == 0:
        return 0.0
    return min(1.0, max(0.0, total / float(dims)))


def grade_binary_outcome(
    settled: bool,
    usage: WorkUsage,
    budget: WorkBudget,
    grader: BinaryVerdictGrader,
) -> tuple[float, float]:
    """Compute `(reward, work_penalty)` matching Rust `BinaryVerdictGrader::grade`."""
    if not settled:
        return (0.0, 0.0)
    work_ratio = normalized_work_ratio(usage, budget)
    work_penalty = grader.settled_reward * grader.efficiency_fraction * work_ratio
    reward = max(grader.settled_reward - work_penalty, 0.5 * grader.settled_reward)
    return (reward, work_penalty)


def compute_group_advantages(
    rewards: Sequence[float],
    mode: AdvantageMode = "grpo",
) -> tuple[list[float], float, float]:
    """Compute `(advantages, mean, std)` using exact rational centering and scaled std.

    Guarantees permutation invariance, exact zero advantages for constant groups
    (including non-binary-exact floats like `[0.1, 0.1, 0.1]`), exact antisymmetry
    on adjacent floats, and immunity to intermediate overflow on near-max finite floats.
    """
    if mode not in _VALID_MODES:
        raise ValueError(f"invalid advantage_mode {mode!r}")
    n = len(rewards)
    if n == 0:
        return ([], 0.0, 0.0)
    vals = [float(r) for r in rewards]
    if not all(math.isfinite(r) for r in vals):
        raise ValueError("all rewards must be finite")

    first = vals[0]
    if all(r == first for r in vals):
        return ([0.0] * n, first, 0.0)

    fracs = [Fraction(r) for r in vals]
    mean_f = sum(fracs, Fraction(0)) / n
    diffs_f = [f - mean_f for f in fracs]
    scale_f = max(abs(d) for d in diffs_f)
    if scale_f == 0:
        return ([0.0] * n, float(mean_f), 0.0)

    scaled_diffs = [float(d / scale_f) for d in diffs_f]
    scaled_std = math.sqrt(math.fsum(x * x for x in scaled_diffs) / float(n))
    mean_out = float(mean_f)
    std_out = float(scale_f * Fraction(scaled_std))

    if mode == "grpo":
        if scaled_std == 0.0:
            return ([0.0] * n, mean_out, 0.0)
        return ([x / scaled_std for x in scaled_diffs], mean_out, std_out)
    if mode == "dr_grpo":
        return ([float(d) for d in diffs_f], mean_out, std_out)
    # RLOO: r_i - (sum(r) - r_i)/(n - 1) == (n / (n - 1)) * (r_i - mean), exact before final cast.
    if n <= 1:
        return ([0.0] * n, mean_out, std_out)
    factor = Fraction(n, n - 1)
    return ([float(d * factor) for d in diffs_f], mean_out, std_out)


_BucketEntry = tuple[int, int, TaskSpec, Any, WorkBudget]


def _estimate_native_bytes(domain: EnvironmentDomain, spec: TaskSpec, parsed: Any) -> int:
    # `task_id_hex` has 2 hex chars per canonical byte; native batches charge up to 6x raw bytes.
    id_charge = (len(spec.task_id_hex) // 2) * 6 + 256
    if domain == "observation":
        payload_bytes = (
            len(parsed["primal"])
            + len(parsed["dual"])
            + len(parsed["prefix"])
            + len(parsed["trajectories"])
            + len(parsed["heights"])
            + len(parsed["entry_weights"])
            + len(parsed["block_weights"])
        ) * 16 + 512
        return id_charge + payload_bytes
    if domain == "residue_sign":
        return id_charge + len(parsed["schedule"]) * 16 + 256
    if domain == "unit_sign":
        extra = len(parsed.get("terms", ())) * 560 + len(parsed.get("leaves", ())) * 16
        return id_charge + extra + 1024
    if domain == "film":
        return id_charge + len(parsed) * 2 + 128
    if domain == "barrier":
        step_bytes = 256
        for step in parsed:
            if step["kind"] == "submit_pair":
                for key in ("upper_deficit", "lower_deficit"):
                    prop = step[key]
                    n_patches = sum(len(s["patches"]) for s in prop["slabs"])
                    step_bytes += 256 + len(prop["mesh"]) * 16 + len(prop["slabs"]) * 64 + n_patches * 512
        return id_charge + step_bytes
    # Conservative estimate for action step sequences.
    step_bytes = 256
    for step in parsed:
        kind = step["kind"]
        if kind == "dual":
            for p in step["certificate"]["pieces"]:
                step_bytes += 1024 + len(p["tests"]) * 256 + len(p["vertex_evidence"]) * 1024
        elif kind == "primal":
            for p in step["witness"]["pieces"]:
                step_bytes += (
                    1024
                    + len(p["term_upper"]) * 256
                    + (
                        len(p["hull_evidence"])
                        + len(p["mass_pos_evidence"])
                        + len(p["upper_evidence"])
                    )
                    * 1024
                )
    return id_charge + step_bytes


def _iter_chunks(
    domain: EnvironmentDomain,
    bucket: list[_BucketEntry],
    *,
    max_items: int,
    max_weight: int | None = None,
    weight_fn: Callable[[_BucketEntry], int] | None = None,
) -> list[list[_BucketEntry]]:
    chunks: list[list[_BucketEntry]] = []
    cur: list[_BucketEntry] = []
    cur_weight = 0
    cur_bytes = 0
    for entry in bucket:
        w = weight_fn(entry) if weight_fn is not None else 1
        b = _estimate_native_bytes(domain, entry[2], entry[3])
        if cur and (
            len(cur) >= max_items
            or (max_weight is not None and cur_weight + w > max_weight)
            or cur_bytes + b > _CHUNK_BYTE_TARGET
        ):
            chunks.append(cur)
            cur = []
            cur_weight = 0
            cur_bytes = 0
        cur.append(entry)
        cur_weight += w
        cur_bytes += b
    if cur:
        chunks.append(cur)
    return chunks


def _is_native_decode_cap_error(exc: ValueError) -> bool:
    msg = str(exc)
    return "decoded memory cap" in msg or "rational normalization work cap" in msg


def _dispatch_with_cap_isolation(
    chunk: list[_BucketEntry],
    call_fn: Callable[[list[_BucketEntry]], list[dict[str, Any]]],
) -> list[tuple[_BucketEntry, dict[str, Any] | None, str | None]]:
    """Run a native batch call, splitting only on native decode/GCD cap ValueErrors
    so an individually oversized candidate never discards sibling results.
    """
    try:
        results = call_fn(chunk)
        return [(entry, res, None) for entry, res in zip(chunk, results, strict=True)]
    except ValueError as exc:
        if not _is_native_decode_cap_error(exc):
            raise
        if len(chunk) == 1:
            return [(chunk[0], None, "decode_cap")]
        mid = len(chunk) // 2
        left = _dispatch_with_cap_isolation(chunk[:mid], call_fn)
        right = _dispatch_with_cap_isolation(chunk[mid:], call_fn)
        return left + right


def _make_error_slot(code: str) -> dict[str, Any]:
    return {
        "reward": 0.0,
        "settled": False,
        "has_bracket": False,
        "work_penalty": 0.0,
        "outcome": "parse_error",
        "parse_error": code,
        "refusal_kind": f"parse:{code}",
        "usage": None,
        "raw_result": None,
    }


def score_group_rollouts(
    groups: Sequence[tuple[TaskSpec, Sequence[str | Mapping[str, Any] | list[Any]]]],
    *,
    grader: BinaryVerdictGrader | None = None,
    action_grader: ActionGapGrader | None = None,
    barrier_grader: BarrierWidthGrader | None = None,
    budget: WorkBudget | None = None,
    advantage_mode: AdvantageMode = "grpo",
    max_workers: int | None = None,
) -> list[GroupScoreResult]:
    """Parse, verify in parallel off-GIL across Rust worker pools, grade, and compute
    group-relative advantages for a minibatch of `(TaskSpec, candidates)` groups.

    Contract notes:
    - For `film`, candidate `wind_drifts` must have exact length `task.horizon_ticks`
      with every drift inside `task.wind_bounds` (matching `render_task_prompt`);
      overlong, underlong, or out-of-bounds sequences fail validation cleanly with
      `reward = 0.0`.
    - For `action`, `CandidateResult.settled` reflects native `status == "settled"`,
      while `CandidateResult.has_bracket` and `CandidateResult.reward` expose partial
      certified-bracket progress on `running` or `truncated` episodes without
      inflating `pass_rate`.
    """
    if advantage_mode not in _VALID_MODES:
        raise ValueError(f"invalid advantage_mode {advantage_mode!r}")

    bin_grader = grader if grader is not None else BinaryVerdictGrader()
    act_grader = action_grader if action_grader is not None else ActionGapGrader()
    bar_grader = barrier_grader if barrier_grader is not None else BarrierWidthGrader()

    # Stage 1: Parse and validate all candidate completions; partition valid ones by domain.
    slots: list[list[dict[str, Any]]] = []
    buckets: dict[EnvironmentDomain, list[_BucketEntry]] = {
        "unit_sign": [],
        "action": [],
        "film": [],
        "residue_sign": [],
        "observation": [],
        "barrier": [],
    }

    for g_idx, (spec, candidates) in enumerate(groups):
        group_slots: list[dict[str, Any]] = []
        eff_budget = budget if budget is not None else _DEFAULT_BUDGETS[spec.domain]
        for c_idx, raw_cand in enumerate(candidates):
            try:
                parsed = parse_action(spec.domain, raw_cand)
            except ActionParseError as exc:
                group_slots.append(_make_error_slot(exc.code))
                continue

            if spec.domain == "film":
                film_task = spec.task
                if not isinstance(film_task, FilmTask):
                    raise TypeError("TaskSpec with domain='film' must hold a FilmTask")
                if len(parsed) != film_task.horizon_ticks:
                    group_slots.append(_make_error_slot("film_horizon_mismatch"))
                    continue
                min_w, max_w = film_task.wind_bounds
                if any(d < min_w or d > max_w for d in parsed):
                    group_slots.append(_make_error_slot("film_wind_out_of_bounds"))
                    continue

            group_slots.append({"pending": True})
            buckets[spec.domain].append((g_idx, c_idx, spec, parsed, eff_budget))
        slots.append(group_slots)

    # Stage 2: Dispatch byte-bounded, cap-isolated GIL-free Rust batch verifications.
    for chunk in _iter_chunks("unit_sign", buckets["unit_sign"], max_items=1024):
        for (g_idx, c_idx, _, _, b), res, err_code in _dispatch_with_cap_isolation(
            chunk,
            lambda c: verify_unit_sign_batch(
                [(s.task, a, bd) for _, _, s, a, bd in c], max_workers=max_workers
            ),
        ):
            if res is None:
                slots[g_idx][c_idx] = _make_error_slot(err_code or "decode_cap")
                continue
            outcome = res["outcome"]
            settled = outcome in ("certified", "refuted")
            usage: WorkUsage = res["total_usage"]
            reward, penalty = grade_binary_outcome(settled, usage, b, bin_grader)
            ref = res.get("refusal")
            slots[g_idx][c_idx] = {
                "reward": reward,
                "settled": settled,
                "has_bracket": False,
                "work_penalty": penalty,
                "outcome": outcome,
                "parse_error": None,
                "refusal_kind": ref.get("kind") if isinstance(ref, dict) else None,
                "usage": usage,
                "raw_result": res,
            }

    for chunk in _iter_chunks(
        "action",
        buckets["action"],
        max_items=256,
        max_weight=1024,
        weight_fn=lambda e: max(1, len(e[3])),
    ):
        for (g_idx, c_idx, _, _, _), res, err_code in _dispatch_with_cap_isolation(
            chunk,
            lambda c: evaluate_action_batch(
                [(s.task, st, bd) for _, _, s, st, bd in c],
                grader=act_grader,
                max_workers=max_workers,
            ),
        ):
            if res is None:
                slots[g_idx][c_idx] = _make_error_slot(err_code or "decode_cap")
                continue
            grade_d = res["grade"]
            settled = res["status"] == "settled"
            has_bracket = bool(grade_d["has_bracket"])
            ref = res.get("last_refusal")
            slots[g_idx][c_idx] = {
                "reward": float(grade_d["reward"]),
                "settled": settled,
                "has_bracket": has_bracket,
                "work_penalty": float(grade_d["work_penalty"]),
                "outcome": res["status"],
                "parse_error": None,
                "refusal_kind": ref.get("kind") if isinstance(ref, dict) else None,
                "usage": res["total_usage"],
                "raw_result": res,
            }

    for chunk in _iter_chunks(
        "film",
        buckets["film"],
        max_items=2048,
        max_weight=32_768,
        weight_fn=lambda e: max(1, len(e[3])),
    ):
        for (g_idx, c_idx, _, _, b), res, err_code in _dispatch_with_cap_isolation(
            chunk,
            lambda c: evaluate_film_batch(
                [(s.task, dr, bd) for _, _, s, dr, bd in c], max_workers=max_workers
            ),
        ):
            if res is None:
                slots[g_idx][c_idx] = _make_error_slot(err_code or "decode_cap")
                continue
            certified = bool(res["certified"])
            usage = res["total_usage"]
            reward, penalty = grade_binary_outcome(certified, usage, b, bin_grader)
            slots[g_idx][c_idx] = {
                "reward": reward,
                "settled": certified,
                "has_bracket": False,
                "work_penalty": penalty,
                "outcome": "certified" if certified else res["status"],
                "parse_error": None,
                "refusal_kind": None if certified else f"film:{res['status']}",
                "usage": usage,
                "raw_result": res,
            }

    for chunk in _iter_chunks("residue_sign", buckets["residue_sign"], max_items=256):
        for (g_idx, c_idx, _, _, b), res, err_code in _dispatch_with_cap_isolation(
            chunk,
            lambda c: verify_residue_sign_batch(
                [(s.task, a, bd) for _, _, s, a, bd in c], max_workers=max_workers
            ),
        ):
            if res is None:
                slots[g_idx][c_idx] = _make_error_slot(err_code or "decode_cap")
                continue
            outcome = res["outcome"]
            settled = outcome == "certified"
            usage = res["total_usage"]
            reward, penalty = grade_binary_outcome(settled, usage, b, bin_grader)
            ref = res.get("refusal")
            slots[g_idx][c_idx] = {
                "reward": reward,
                "settled": settled,
                "has_bracket": False,
                "work_penalty": penalty,
                "outcome": outcome,
                "parse_error": None,
                "refusal_kind": ref.get("kind") if isinstance(ref, dict) else None,
                "usage": usage,
                "raw_result": res,
            }

    for chunk in _iter_chunks("observation", buckets["observation"], max_items=64):
        for (g_idx, c_idx, _, _, b), res, err_code in _dispatch_with_cap_isolation(
            chunk,
            lambda c: verify_observation_batch(
                [(s.task, w, bd) for _, _, s, w, bd in c], max_workers=max_workers
            ),
        ):
            if res is None:
                slots[g_idx][c_idx] = _make_error_slot(err_code or "decode_cap")
                continue
            outcome = res["outcome"]
            settled = outcome == "certified"
            usage = res["total_usage"]
            reward, penalty = grade_binary_outcome(settled, usage, b, bin_grader)
            ref = res.get("refusal")
            slots[g_idx][c_idx] = {
                "reward": reward,
                "settled": settled,
                "has_bracket": False,
                "work_penalty": penalty,
                "outcome": outcome,
                "parse_error": None,
                "refusal_kind": ref.get("kind") if isinstance(ref, dict) else None,
                "usage": usage,
                "raw_result": res,
            }

    for chunk in _iter_chunks(
        "barrier",
        buckets["barrier"],
        max_items=128,
        max_weight=512,
        weight_fn=lambda e: max(1, len(e[3])),
    ):
        for (g_idx, c_idx, _, _, _), res, err_code in _dispatch_with_cap_isolation(
            chunk,
            lambda c: evaluate_barrier_batch(
                [(s.task, st, bd) for _, _, s, st, bd in c],
                grader=bar_grader,
                max_workers=max_workers,
            ),
        ):
            if res is None:
                slots[g_idx][c_idx] = _make_error_slot(err_code or "decode_cap")
                continue
            settled = res["status"] == "settled"
            certified = bool(res["certified"])
            ref = res.get("last_refusal")
            slots[g_idx][c_idx] = {
                "reward": float(res["reward"]),
                "settled": settled,
                "has_bracket": certified,
                "work_penalty": float(res["work_penalty"]),
                "outcome": res["status"],
                "parse_error": None,
                "refusal_kind": ref.get("kind") if isinstance(ref, dict) else None,
                "usage": res["total_usage"],
                "raw_result": res,
            }

    # Stage 3: Compute group-relative advantages and aggregate telemetry.
    out: list[GroupScoreResult] = []
    for (spec, _), group_slots in zip(groups, slots, strict=True):
        rewards = [float(s["reward"]) for s in group_slots]
        advantages, mean_r, std_r = compute_group_advantages(rewards, mode=advantage_mode)
        cands: list[CandidateResult] = []
        refusals: Counter[str] = Counter()
        n_settled = 0
        n_parse_err = 0
        for s, adv in zip(group_slots, advantages, strict=True):
            if s["settled"]:
                n_settled += 1
            if s["parse_error"] is not None:
                n_parse_err += 1
            if s["refusal_kind"] is not None:
                refusals[str(s["refusal_kind"])] += 1
            cands.append(
                CandidateResult(
                    reward=float(s["reward"]),
                    advantage=adv,
                    settled=bool(s["settled"]),
                    has_bracket=bool(s["has_bracket"]),
                    work_penalty=float(s["work_penalty"]),
                    outcome=str(s["outcome"]),
                    parse_error=s["parse_error"],
                    refusal_kind=s["refusal_kind"],
                    usage=s["usage"],
                    raw_result=s["raw_result"],
                )
            )
        denom = float(len(cands)) if cands else 1.0
        out.append(
            GroupScoreResult(
                task_id_hex=spec.task_id_hex,
                domain=spec.domain,
                candidates=tuple(cands),
                mean_reward=mean_r,
                std_reward=std_r,
                pass_rate=n_settled / denom if cands else 0.0,
                parse_error_rate=n_parse_err / denom if cands else 0.0,
                refusal_counts=dict(refusals),
            )
        )
    return out
