"""Multi-turn interactive RLVR rollout engine across all Navier environments.

Supports iterative proof repair, metered probing (`probe_leaves` in `unit_sign`,
`probe` in `film`), multi-step bracket refinement (`action`), structured parse
error recovery, and canonical `EpisodeTrajectory` recording for zero-trust audit.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
import json
import math
import sys
from typing import Any

from navier import (
    ActionEnv,
    ActionGapGrader,
    ActionTask,
    BarrierEnv,
    BarrierTask,
    BarrierWidthGrader,
    BinaryVerdictGrader,
    FilmEnv,
    FilmTask,
    ObservationEnv,
    ObservationTask,
    ResidueSignEnv,
    ResidueSignTask,
    UnitSignEnv,
    UnitSignTask,
    WorkBudget,
)
from navier.rlvr.codec import (
    MAX_INT_DIGITS,
    ActionParseError,
    EnvironmentDomain,
    format_step_feedback,
    parse_action,
    parse_exact_json,
    render_task_prompt,
)
from navier.rlvr.curriculum import DatasetSplit, Difficulty, TaskSpec
from navier.rlvr.grpo import _DEFAULT_BUDGETS

AnyEnv = UnitSignEnv | ActionEnv | FilmEnv | ResidueSignEnv | ObservationEnv | BarrierEnv

# Policy receives `(initial_prompt, history_of_turn_feedbacks)` and returns a raw
# completion string or structured action dict/list.
PolicyFn = Callable[[str, tuple[str, ...]], str | Mapping[str, Any] | list[Any]]

MAX_ROLLOUT_TURNS: int = 1024
_MAX_ERROR_RAW_BYTES: int = 4096
_MAX_ERROR_RAW_NODES: int = 256
_MAX_ERROR_RAW_DEPTH: int = 16

KNOWN_PARSE_ERROR_CODES: frozenset[str] = frozenset(
    {
        "decode_cap",
        "empty",
        "float_forbidden",
        "int_too_large",
        "invalid_constant",
        "invalid_field",
        "invalid_json",
        "invalid_rational",
        "invalid_schema",
        "invalid_type",
        "invalid_utf8",
        "max_depth",
        "missing_field",
        "no_json_block",
        "out_of_range",
        "oversized",
        "oversized_field",
        "oversized_payload",
        "unknown_domain",
    }
)


@dataclass(frozen=True)
class TurnRecord:
    """Immutable audit record of one interactive turn."""

    turn: int
    raw_action: Any
    raw_action_retained: bool
    parse_error: str | None
    outcome: str
    status: str
    refusal_kind: str | None
    feedback: str
    step_usage: dict[str, int] | None

    def to_dict(self) -> dict[str, Any]:
        return {
            "turn": self.turn,
            "raw_action": self.raw_action,
            "raw_action_retained": self.raw_action_retained,
            "parse_error": self.parse_error,
            "outcome": self.outcome,
            "status": self.status,
            "refusal_kind": self.refusal_kind,
            "feedback": self.feedback,
            "step_usage": dict(self.step_usage) if self.step_usage is not None else None,
        }


@dataclass(frozen=True)
class EpisodeTrajectory:
    """Complete, JSONL-serializable record of one interactive RLVR episode."""

    domain: EnvironmentDomain
    split: DatasetSplit
    difficulty: Difficulty
    index: int
    seed: int
    task_id_hex: str
    budget: dict[str, int]
    allow_probe: bool
    turns: tuple[TurnRecord, ...]
    final_status: str
    settled: bool
    has_bracket: bool
    reward: float
    work_penalty: float
    total_usage: dict[str, int]
    counters: dict[str, int]

    def to_dict(self) -> dict[str, Any]:
        return {
            "domain": self.domain,
            "split": self.split,
            "difficulty": self.difficulty,
            "index": self.index,
            "seed": self.seed,
            "task_id_hex": self.task_id_hex,
            "budget": dict(self.budget),
            "allow_probe": self.allow_probe,
            "turns": [t.to_dict() for t in self.turns],
            "final_status": self.final_status,
            "settled": self.settled,
            "has_bracket": self.has_bracket,
            "reward": self.reward,
            "work_penalty": self.work_penalty,
            "total_usage": dict(self.total_usage),
            "counters": dict(self.counters),
        }


def _effective_max_int_digits() -> int:
    getter = getattr(sys, "get_int_max_str_digits", None)
    if callable(getter):
        sys_limit = getter()
        if type(sys_limit) is int and sys_limit > 0:
            return min(MAX_INT_DIGITS, sys_limit)
    return MAX_INT_DIGITS


def _check_json_int(n: int, field: str) -> None:
    limit = _effective_max_int_digits()
    bits = abs(n).bit_length()
    if bits > (limit * 3322) // 1000 + 2:
        raise ActionParseError(
            "int_too_large", f"{field} exceeds {limit}-digit JSON ledger limit"
        )
    if bits >= (limit * 3321) // 1000 - 2:
        try:
            if len(str(abs(n))) > limit:
                raise ActionParseError(
                    "int_too_large", f"{field} exceeds {limit}-digit JSON ledger limit"
                )
        except ValueError as exc:
            raise ActionParseError(
                "int_too_large", f"{field} exceeds {limit}-digit JSON ledger limit"
            ) from exc


def _json_safe_action(value: Any, field: str = "action") -> Any:
    """Convert normalized Python action structures (Fractions/tuples) to canonical JSON-safe types,
    enforcing JSON decimal-digit representability before execution.
    """
    if value is None or type(value) in (bool, str):
        return value
    if type(value) is int:
        _check_json_int(value, field)
        return value
    if type(value) is Fraction:
        _check_json_int(value.numerator, f"{field}.numerator")
        _check_json_int(value.denominator, f"{field}.denominator")
        return (
            value.numerator
            if value.denominator == 1
            else f"{value.numerator}/{value.denominator}"
        )
    if isinstance(value, (list, tuple)):
        return [_json_safe_action(v, f"{field}[{i}]") for i, v in enumerate(value)]
    if isinstance(value, Mapping):
        return {str(k): _json_safe_action(v, f"{field}.{k}") for k, v in value.items()}
    raise ActionParseError("invalid_schema", f"{field} contains non-serializable value")


def _canonical_recorded_action(domain: EnvironmentDomain, parsed: Any) -> Any:
    """Encode a normalized action into its compact, exact-replayable JSON-safe ledger form."""
    if domain == "film":
        if isinstance(parsed, Mapping):
            if parsed.get("kind") == "sequence":
                return {"wind_drifts": list(parsed["wind_drifts"])}
            return _json_safe_action(parsed, "film_action")
        return {"wind_drifts": list(parsed)}
    return _json_safe_action(parsed, f"{domain}_action")


class _ErrorRetainBudget:
    __slots__ = ("bytes_left", "nodes_left")

    def __init__(self) -> None:
        self.bytes_left = _MAX_ERROR_RAW_BYTES
        self.nodes_left = _MAX_ERROR_RAW_NODES

    def charge(self, nbytes: int) -> bool:
        self.nodes_left -= 1
        self.bytes_left -= nbytes
        return self.nodes_left >= 0 and self.bytes_left >= 0


def _clone_json_native_bounded(val: Any, depth: int, budget: _ErrorRetainBudget) -> tuple[Any, bool]:
    """Copy a strictly JSON-native structure without type coercion under tight byte/node/depth caps."""
    if depth > _MAX_ERROR_RAW_DEPTH:
        return None, False
    t = type(val)
    if val is None or t is bool:
        return val, budget.charge(5)
    if t is int:
        try:
            _check_json_int(val, "raw_action")
        except ActionParseError:
            return None, False
        approx_digits = (abs(val).bit_length() * 302) // 1000 + 2
        return val, budget.charge(approx_digits)
    if t is float:
        if not math.isfinite(val):
            return None, False
        return val, budget.charge(24)
    if t is str:
        # UTF-8 is >= 1 byte/char, so reject oversized strings before encoding.
        if len(val) > budget.bytes_left:
            return None, False
        try:
            enc_len = len(val.encode("utf-8"))
        except UnicodeEncodeError:
            return None, False
        return val, budget.charge(enc_len + 2)
    if t is list:
        if not budget.charge(2 + len(val)):
            return None, False
        out_list: list[Any] = []
        for item in val:
            cloned, ok = _clone_json_native_bounded(item, depth + 1, budget)
            if not ok:
                return None, False
            out_list.append(cloned)
        return out_list, True
    if t is dict:
        if not budget.charge(2 + len(val) * 2):
            return None, False
        out_dict: dict[str, Any] = {}
        for k, v in val.items():
            if type(k) is not str:
                return None, False
            if len(k) > budget.bytes_left:
                return None, False
            try:
                k_len = len(k.encode("utf-8"))
            except UnicodeEncodeError:
                return None, False
            if not budget.charge(k_len + 3):
                return None, False
            cloned_v, ok = _clone_json_native_bounded(v, depth + 1, budget)
            if not ok:
                return None, False
            out_dict[k] = cloned_v
        return out_dict, True
    # Refuse to coerce non-JSON types (Fraction, tuple, custom objects) so parsing semantics never change.
    return None, False


def _retain_error_raw_action(raw: Any) -> tuple[Any, bool]:
    """Retain a rejected policy input only when it is a permitted, strictly JSON-native
    policy value (`str | dict | list`) that fits within bounded byte/node/depth limits
    without type coercion; otherwise return `(None, False)`.
    """
    if type(raw) not in (str, dict, list):
        return None, False
    budget = _ErrorRetainBudget()
    cloned, ok = _clone_json_native_bounded(raw, 0, budget)
    if not ok:
        return None, False
    try:
        dumped = json.dumps(cloned, sort_keys=True, allow_nan=False).encode("utf-8")
    except (TypeError, ValueError, RecursionError, OverflowError, UnicodeEncodeError):
        return None, False
    if len(dumped) <= _MAX_ERROR_RAW_BYTES:
        return cloned, True
    return None, False


def _budget_to_dict(b: WorkBudget) -> dict[str, int]:
    return {
        "max_read_words": b.max_read_words,
        "max_rounds": b.max_rounds,
        "max_actions": b.max_actions,
    }


def _usage_to_dict(u: Any) -> dict[str, int]:
    return {
        "read_words": u.read_words,
        "rounds": u.rounds,
        "actions": u.actions,
    }


def _counters_to_dict(c: Any) -> dict[str, int]:
    return {
        "attempted": c.attempted,
        "committed": c.committed,
        "cancelled": c.cancelled,
        "refused": c.refused,
    }


def make_env(
    spec: TaskSpec,
    *,
    budget: WorkBudget | None = None,
    allow_probe: bool = True,
) -> AnyEnv:
    """Construct a fresh native interactive environment matching `spec.domain`."""
    eff_budget = budget if budget is not None else _DEFAULT_BUDGETS[spec.domain]
    if spec.domain == "unit_sign" and isinstance(spec.task, UnitSignTask):
        return UnitSignEnv(spec.task, budget=eff_budget, allow_leaf_probe=allow_probe)
    if spec.domain == "action" and isinstance(spec.task, ActionTask):
        return ActionEnv(spec.task, budget=eff_budget)
    if spec.domain == "film" and isinstance(spec.task, FilmTask):
        return FilmEnv(spec.task, budget=eff_budget, allow_probe=allow_probe)
    if spec.domain == "residue_sign" and isinstance(spec.task, ResidueSignTask):
        return ResidueSignEnv(spec.task, budget=eff_budget)
    if spec.domain == "observation" and isinstance(spec.task, ObservationTask):
        return ObservationEnv(spec.task, budget=eff_budget)
    if spec.domain == "barrier" and isinstance(spec.task, BarrierTask):
        return BarrierEnv(spec.task, budget=eff_budget, allow_startup_probe=allow_probe)
    raise TypeError(f"TaskSpec domain {spec.domain!r} disagrees with task type {type(spec.task).__name__}")


def _parse_interactive_film_action(raw: str | Mapping[str, Any] | list[Any]) -> dict[str, Any]:
    """Parse either an interactive single-tick `step`/`probe` dict or a `wind_drifts` sequence."""
    data = parse_exact_json(raw) if isinstance(raw, str) else raw
    if isinstance(data, Mapping) and "kind" in data:
        kind = data["kind"]
        if type(kind) is not str or kind not in ("step", "probe"):
            raise ActionParseError("invalid_field", "film interactive kind must be 'step' or 'probe'")
        if "wind_drift" not in data:
            raise ActionParseError("missing_field", "film interactive action missing 'wind_drift'")
        drift = data["wind_drift"]
        if type(drift) is not int or not (-32768 <= drift <= 32767):
            raise ActionParseError("out_of_range", "wind_drift must be an exact i16 int")
        return {"kind": kind, "wind_drift": drift}
    drifts = parse_action("film", data)
    return {"kind": "sequence", "wind_drifts": drifts}


def apply_parsed_action(
    domain: EnvironmentDomain,
    env: AnyEnv,
    parsed: Any,
) -> dict[str, Any]:
    """Apply one normalized action to a live interactive native environment.

    Accepts the exact normalized return shape of `parse_action(domain, ...)` for
    all five domains, plus interactive `film` `{'kind': 'step'|'probe', 'wind_drift': int}` dicts.
    """
    if domain == "unit_sign" and isinstance(env, UnitSignEnv):
        kind = parsed["kind"]
        if kind == "subdivision":
            return env.submit_subdivision(
                scale=parsed["scale"],
                left_order=parsed["left_order"],
                right_order=parsed["right_order"],
                root=parsed["root"],
                factor=parsed["factor"],
                leaves=parsed["leaves"],
            )
        if kind == "weighted":
            return env.submit_weighted(
                scale=parsed["scale"],
                left_order=parsed["left_order"],
                right_order=parsed["right_order"],
                root=parsed["root"],
                offset=parsed["offset"],
                terms=parsed["terms"],
            )
        if kind == "point_refutation":
            return env.submit_point_refutation(parsed["numerator"], parsed["denominator"])
        if kind == "bracket_refutation":
            return env.submit_bracket_refutation(
                scale=parsed["scale"],
                divisor=parsed["divisor"],
                cofactor=parsed["cofactor"],
                low=parsed["low"],
                high=parsed["high"],
            )
        return env.probe_leaves(
            parsed["factor"],
            max_depth=parsed["max_depth"],
            max_leaves=parsed["max_leaves"],
        )

    if domain == "action" and isinstance(env, ActionEnv):
        last: dict[str, Any] = {
            "outcome": "inconclusive",
            "status": env.status,
            "refusal": None,
            "step_usage": env.usage,
            "remaining": env.remaining,
        }
        for step in parsed:
            if env.status != "running":
                break
            kind = step["kind"]
            if kind == "dual":
                last = env.submit_dual(step["certificate"])
            elif kind == "primal":
                last = env.submit_primal(step["witness"])
            else:
                last = env.finish()
        return last

    if domain == "film" and isinstance(env, FilmEnv):
        if isinstance(parsed, Mapping):
            kind = parsed["kind"]
            if kind == "probe":
                return env.probe(parsed["wind_drift"])
            if kind == "step":
                return env.step(parsed["wind_drift"])
            drifts: Sequence[int] = parsed["wind_drifts"]
        elif isinstance(parsed, (list, tuple)):
            drifts = parsed
        else:
            raise TypeError("film parsed action must be a wind_drifts sequence or interactive dict")
        last = {
            "outcome": "inconclusive",
            "status": env.status,
            "refusal": None,
            "step_usage": env.usage,
            "remaining": env.remaining,
        }
        for d in drifts:
            if env.status != "running":
                break
            last = env.step(d)
        return last

    if domain == "residue_sign" and isinstance(env, ResidueSignEnv):
        return env.submit_schedule(
            claimed_sign=parsed["claimed_sign"],
            scale=parsed["scale"],
            schedule=parsed["schedule"],
        )

    if domain == "observation" and isinstance(env, ObservationEnv):
        return env.submit_certificate(**parsed)

    if domain == "barrier" and isinstance(env, BarrierEnv):
        last = {
            "outcome": "inconclusive",
            "status": env.status,
            "refusal": None,
            "step_usage": env.usage,
            "remaining": env.remaining,
        }
        for step in parsed:
            if env.status != "running":
                break
            if step["kind"] == "submit_pair":
                last = env.submit_pair(step["upper_deficit"], step["lower_deficit"])
            elif step["kind"] == "propose_startup":
                last = env.propose_startup(step["smoothing"], step["durations"])
            else:
                last = env.finish()
        return last

    raise TypeError(f"domain {domain!r} does not match environment {type(env).__name__}")


def run_interactive_episode(
    spec: TaskSpec,
    policy_fn: PolicyFn,
    *,
    max_turns: int = 8,
    budget: WorkBudget | None = None,
    grader: BinaryVerdictGrader | None = None,
    action_grader: ActionGapGrader | None = None,
    barrier_grader: BarrierWidthGrader | None = None,
    allow_probe: bool = True,
) -> EpisodeTrajectory:
    """Run a multi-turn interactive episode, feeding structured verification feedback
    back to `policy_fn` on every turn and returning an auditable [`EpisodeTrajectory`].
    """
    if type(max_turns) is not int or not (1 <= max_turns <= MAX_ROLLOUT_TURNS):
        raise ValueError(f"max_turns must be an exact int in 1..={MAX_ROLLOUT_TURNS}")

    eff_budget = budget if budget is not None else _DEFAULT_BUDGETS[spec.domain]
    env = make_env(spec, budget=eff_budget, allow_probe=allow_probe)
    prompt = render_task_prompt(spec.domain, spec.task, interactive=True, allow_probe=allow_probe)
    feedback_history: list[str] = []
    turns: list[TurnRecord] = []

    for turn_idx in range(max_turns):
        if env.status != "running":
            break
        raw_action = policy_fn(prompt, tuple(feedback_history))
        try:
            if spec.domain == "film":
                parsed: Any = _parse_interactive_film_action(raw_action)
            else:
                parsed = parse_action(spec.domain, raw_action)
            recorded_action = _canonical_recorded_action(spec.domain, parsed)
        except ActionParseError as exc:
            fb = f"[{spec.domain}] outcome=parse_error code={exc.code} message={exc}"
            feedback_history.append(fb)
            retained_raw, is_retained = _retain_error_raw_action(raw_action)
            turns.append(
                TurnRecord(
                    turn=turn_idx,
                    raw_action=retained_raw,
                    raw_action_retained=is_retained,
                    parse_error=exc.code,
                    outcome="parse_error",
                    status=env.status,
                    refusal_kind=f"parse:{exc.code}",
                    feedback=fb,
                    step_usage=None,
                )
            )
            continue

        usage_before = env.usage
        try:
            step_out = apply_parsed_action(spec.domain, env, parsed)
        except (ValueError, OverflowError) as exc:
            # Isolate native decode/GCD cap refusals cleanly without aborting the episode.
            msg = str(exc)
            if "decoded memory cap" in msg or "rational normalization work cap" in msg:
                fb = f"[{spec.domain}] outcome=parse_error code=decode_cap message={msg}"
                feedback_history.append(fb)
                retained_raw, is_retained = _retain_error_raw_action(recorded_action)
                turns.append(
                    TurnRecord(
                        turn=turn_idx,
                        raw_action=retained_raw,
                        raw_action_retained=is_retained,
                        parse_error="decode_cap",
                        outcome="parse_error",
                        status=env.status,
                        refusal_kind="parse:decode_cap",
                        feedback=fb,
                        step_usage=None,
                    )
                )
                continue
            raise

        usage_after = env.usage
        delta_usage = {
            "read_words": usage_after.read_words - usage_before.read_words,
            "rounds": usage_after.rounds - usage_before.rounds,
            "actions": usage_after.actions - usage_before.actions,
        }
        fb = format_step_feedback(spec.domain, step_out)
        feedback_history.append(fb)
        ref = step_out.get("refusal")

        turns.append(
            TurnRecord(
                turn=turn_idx,
                raw_action=recorded_action,
                raw_action_retained=True,
                parse_error=None,
                outcome=str(step_out.get("outcome", "unknown")),
                status=env.status,
                refusal_kind=ref.get("kind") if isinstance(ref, dict) else None,
                feedback=fb,
                step_usage=delta_usage,
            )
        )

    if isinstance(env, ActionEnv):
        grade_out = env.grade(action_grader if action_grader is not None else ActionGapGrader())
        settled = env.status == "settled"
        has_bracket = bool(grade_out["has_bracket"])
    elif isinstance(env, BarrierEnv):
        grade_out = env.grade(barrier_grader if barrier_grader is not None else BarrierWidthGrader())
        settled = env.status == "settled"
        has_bracket = bool(grade_out["certified"])
    else:
        grade_out = env.grade(grader if grader is not None else BinaryVerdictGrader())
        settled = bool(grade_out["settled"])
        has_bracket = False

    return EpisodeTrajectory(
        domain=spec.domain,
        split=spec.split,
        difficulty=spec.difficulty,
        index=spec.index,
        seed=spec.seed,
        task_id_hex=spec.task_id_hex,
        budget=_budget_to_dict(eff_budget),
        allow_probe=allow_probe,
        turns=tuple(turns),
        final_status=env.status,
        settled=settled,
        has_bracket=has_bracket,
        reward=float(grade_out["reward"]),
        work_penalty=float(grade_out["work_penalty"]),
        total_usage=_usage_to_dict(env.usage),
        counters=_counters_to_dict(env.counters),
    )
