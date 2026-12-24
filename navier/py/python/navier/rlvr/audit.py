"""Zero-trust trajectory replay auditor and bounded JSONL ledger I/O for Navier RLVR.

Independently regenerates each task from `(domain, split, difficulty, index)`,
verifies canonical `task_id_hex` equality, replays and checks every recorded
policy turn (including reparsing parse-error turns and verifying every turn's
outcome, status, refusal, feedback, and usage delta) against a fresh native
Rust environment under the logged `WorkBudget`, and verifies exact agreement
on terminal status, settlement, work usage, owner counters, and graded reward.

A record cannot choose its own budget: the logged one must be the domain default,
or the `expected_budget` the auditor names.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
import json
import math
import os
from pathlib import Path
import tempfile
from typing import Any

from navier import (
    ActionEnv,
    ActionGapGrader,
    BarrierEnv,
    BarrierWidthGrader,
    BinaryVerdictGrader,
    WorkBudget,
)
from navier.rlvr.codec import (
    ActionParseError,
    _parse_int_bounded,
    format_step_feedback,
    parse_action,
)
from navier.rlvr.curriculum import generate_task_spec
from navier.rlvr.grpo import _DEFAULT_BUDGETS
from navier.rlvr.rollout import (
    KNOWN_PARSE_ERROR_CODES,
    MAX_ROLLOUT_TURNS,
    EpisodeTrajectory,
    _budget_to_dict,
    _canonical_recorded_action,
    _counters_to_dict,
    _parse_interactive_film_action,
    _usage_to_dict,
    apply_parsed_action,
    make_env,
)

MAX_AUDIT_LINE_BYTES: int = 2 * 1024 * 1024
MAX_AUDIT_RECORDS: int = 65_536
MAX_AUDIT_TURNS: int = MAX_ROLLOUT_TURNS

_MAX_TASK_ID_HEX_LEN: int = 65_536
_MAX_RESULT_ID_LEN: int = 256
_MAX_RESULT_STATUS_LEN: int = 32
_MAX_RESULT_REASON_LEN: int = 256


@dataclass(frozen=True)
class AuditResult:
    """Outcome of independently replaying one recorded [`EpisodeTrajectory`]."""

    ok: bool
    task_id_hex: str
    claimed_reward: float
    verified_reward: float
    claimed_status: str
    verified_status: str
    mismatch_reason: str | None


def _clip_str(val: Any, max_len: int) -> str:
    if type(val) is not str:
        return ""
    if len(val) <= max_len:
        return val
    return val[: max_len - 3] + "..."


def _fail(
    claimed_tid: str,
    claimed_reward: float,
    verified_reward: float,
    claimed_status: str,
    verified_status: str,
    reason: str,
) -> AuditResult:
    return AuditResult(
        ok=False,
        task_id_hex=_clip_str(claimed_tid, _MAX_RESULT_ID_LEN),
        claimed_reward=claimed_reward,
        verified_reward=verified_reward,
        claimed_status=_clip_str(claimed_status, _MAX_RESULT_STATUS_LEN),
        verified_status=_clip_str(verified_status, _MAX_RESULT_STATUS_LEN),
        mismatch_reason=_clip_str(reason, _MAX_RESULT_REASON_LEN),
    )


def _parse_finite_float(val: Any) -> float | None:
    if type(val) not in (int, float):
        return None
    try:
        out = float(val)
    except OverflowError:
        return None
    return out if math.isfinite(out) else None


def _extract_budget(obj: Mapping[str, Any]) -> WorkBudget:
    if not isinstance(obj, Mapping):
        raise ValueError("trajectory budget must be a mapping")
    vals = []
    for k in ("max_read_words", "max_rounds", "max_actions"):
        v = obj.get(k)
        if type(v) is not int or v < 0:
            raise ValueError(f"trajectory budget.{k} must be a nonnegative exact int")
        vals.append(v)
    return WorkBudget(vals[0], vals[1], vals[2])


def _exact_int_dict_eq(claimed: Any, expected: dict[str, int]) -> bool:
    if not isinstance(claimed, Mapping) or set(claimed.keys()) != set(expected.keys()):
        return False
    return all(type(claimed[k]) is int and claimed[k] == v for k, v in expected.items())


def audit_trajectory(
    trajectory: EpisodeTrajectory | Mapping[str, Any],
    *,
    grader: BinaryVerdictGrader | None = None,
    action_grader: ActionGapGrader | None = None,
    barrier_grader: BarrierWidthGrader | None = None,
    expected_budget: WorkBudget | None = None,
    expected_allow_probe: bool | None = None,
    strict_parse_errors: bool = True,
) -> AuditResult:
    """Independently regenerate the task and replay every turn from scratch to
    verify that claimed rewards, status, turn history, and work usage were not spoofed.

    When `strict_parse_errors=True` (the default), every parse-error turn must retain
    its raw input and independently reproduce the exact claimed error code; omitted
    inputs (`raw_action_retained=False`) are rejected as unverifiable.

    `expected_budget=None` expects the default budget of the record's domain; an
    episode run under any other budget needs that budget named here.
    """
    rec = trajectory.to_dict() if isinstance(trajectory, EpisodeTrajectory) else trajectory
    if not isinstance(rec, Mapping):
        return _fail("", 0.0, 0.0, "", "", "trajectory must be a mapping")

    raw_tid = rec.get("task_id_hex")
    if type(raw_tid) is not str or not raw_tid or len(raw_tid) > _MAX_TASK_ID_HEX_LEN:
        return _fail("", 0.0, 0.0, "", "", "invalid task_id_hex")
    claimed_tid = raw_tid

    raw_status = rec.get("final_status")
    if type(raw_status) is not str or not raw_status or len(raw_status) > _MAX_RESULT_STATUS_LEN:
        return _fail(claimed_tid, 0.0, 0.0, "", "", "invalid final_status")
    claimed_status = raw_status

    claimed_reward = _parse_finite_float(rec.get("reward"))
    if claimed_reward is None:
        return _fail(claimed_tid, 0.0, 0.0, claimed_status, "", "invalid or non-finite claimed reward")

    try:
        spec = generate_task_spec(
            rec["domain"],  # type: ignore[arg-type]
            rec["split"],  # type: ignore[arg-type]
            rec["difficulty"],  # type: ignore[arg-type]
            rec["index"],  # type: ignore[arg-type]
        )
    except (KeyError, ValueError, TypeError) as exc:
        return _fail(
            claimed_tid,
            claimed_reward,
            0.0,
            claimed_status,
            "",
            f"invalid task coordinates: {exc}",
        )

    if spec.task_id_hex != claimed_tid:
        return _fail(
            claimed_tid,
            claimed_reward,
            0.0,
            claimed_status,
            "",
            "task_id_hex mismatch against regenerated canonical task",
        )
    if type(rec.get("seed")) is not int or rec.get("seed") != spec.seed:
        return _fail(
            claimed_tid,
            claimed_reward,
            0.0,
            claimed_status,
            "",
            "seed mismatch against split_seed(split, domain, index)",
        )

    try:
        budget = _extract_budget(rec["budget"])
    except (KeyError, ValueError, TypeError, OverflowError) as exc:
        return _fail(claimed_tid, claimed_reward, 0.0, claimed_status, "", f"invalid budget: {exc}")

    if expected_budget is None:
        expected_budget = _DEFAULT_BUDGETS[spec.domain]
    if _budget_to_dict(budget) != _budget_to_dict(expected_budget):
        return _fail(
            claimed_tid,
            claimed_reward,
            0.0,
            claimed_status,
            "",
            f"budget mismatch against expected_budget {_budget_to_dict(expected_budget)}",
        )

    allow_probe = rec.get("allow_probe", True)
    if type(allow_probe) is not bool:
        return _fail(claimed_tid, claimed_reward, 0.0, claimed_status, "", "allow_probe must be a bool")
    if expected_allow_probe is not None and allow_probe != expected_allow_probe:
        return _fail(
            claimed_tid,
            claimed_reward,
            0.0,
            claimed_status,
            "",
            "allow_probe mismatch against expected_allow_probe",
        )

    turns = rec.get("turns")
    if not isinstance(turns, (list, tuple)) or len(turns) > MAX_AUDIT_TURNS:
        return _fail(
            claimed_tid,
            claimed_reward,
            0.0,
            claimed_status,
            "",
            f"turns must be a list of <= {MAX_AUDIT_TURNS} entries",
        )

    env = make_env(spec, budget=budget, allow_probe=allow_probe)

    for idx, turn in enumerate(turns):
        if not isinstance(turn, Mapping):
            return _fail(claimed_tid, claimed_reward, 0.0, claimed_status, env.status, f"turn[{idx}] invalid")
        if env.status != "running":
            return _fail(
                claimed_tid,
                claimed_reward,
                0.0,
                claimed_status,
                env.status,
                f"extra turn[{idx}] recorded after terminal status {env.status}",
            )
        if type(turn.get("turn")) is not int or turn.get("turn") != idx:
            return _fail(
                claimed_tid,
                claimed_reward,
                0.0,
                claimed_status,
                env.status,
                f"turn[{idx}] turn index mismatch",
            )
        retained = turn.get("raw_action_retained")
        if type(retained) is not bool:
            return _fail(
                claimed_tid,
                claimed_reward,
                0.0,
                claimed_status,
                env.status,
                f"turn[{idx}] raw_action_retained must be a bool",
            )

        parse_err = turn.get("parse_error")
        if parse_err is not None:
            if type(parse_err) is not str or not (0 < len(parse_err) <= 64):
                return _fail(
                    claimed_tid,
                    claimed_reward,
                    0.0,
                    claimed_status,
                    env.status,
                    f"turn[{idx}] parse_error must be a non-empty bounded str",
                )
            if turn.get("outcome") != "parse_error":
                return _fail(
                    claimed_tid,
                    claimed_reward,
                    0.0,
                    claimed_status,
                    env.status,
                    f"turn[{idx}] parse_error outcome mismatch",
                )
            if turn.get("status") != env.status:
                return _fail(
                    claimed_tid,
                    claimed_reward,
                    0.0,
                    claimed_status,
                    env.status,
                    f"turn[{idx}] parse_error status mismatch",
                )
            if turn.get("refusal_kind") != f"parse:{parse_err}":
                return _fail(
                    claimed_tid,
                    claimed_reward,
                    0.0,
                    claimed_status,
                    env.status,
                    f"turn[{idx}] parse_error refusal_kind mismatch",
                )
            if turn.get("step_usage") is not None:
                return _fail(
                    claimed_tid,
                    claimed_reward,
                    0.0,
                    claimed_status,
                    env.status,
                    f"turn[{idx}] parse_error step_usage must be None",
                )

            if not retained:
                if "raw_action" in turn and turn["raw_action"] is not None:
                    return _fail(
                        claimed_tid,
                        claimed_reward,
                        0.0,
                        claimed_status,
                        env.status,
                        f"turn[{idx}] omitted parse_error must not carry raw_action",
                    )
                if strict_parse_errors:
                    return _fail(
                        claimed_tid,
                        claimed_reward,
                        0.0,
                        claimed_status,
                        env.status,
                        f"turn[{idx}] omitted parse_error is unverifiable under strict_parse_errors",
                    )
                if parse_err not in KNOWN_PARSE_ERROR_CODES:
                    return _fail(
                        claimed_tid,
                        claimed_reward,
                        0.0,
                        claimed_status,
                        env.status,
                        f"turn[{idx}] unknown parse_error code {parse_err!r}",
                    )
                fb_val = turn.get("feedback")
                expected_prefix = f"[{spec.domain}] outcome=parse_error code={parse_err} message="
                if type(fb_val) is not str or not fb_val.startswith(expected_prefix):
                    return _fail(
                        claimed_tid,
                        claimed_reward,
                        0.0,
                        claimed_status,
                        env.status,
                        f"turn[{idx}] omitted parse_error feedback mismatch",
                    )
                continue

            if "raw_action" not in turn:
                return _fail(
                    claimed_tid,
                    claimed_reward,
                    0.0,
                    claimed_status,
                    env.status,
                    f"turn[{idx}] missing required raw_action field",
                )
            raw_action = turn["raw_action"]
            if type(raw_action) not in (str, dict, list):
                return _fail(
                    claimed_tid,
                    claimed_reward,
                    0.0,
                    claimed_status,
                    env.status,
                    f"turn[{idx}] retained raw_action must be str, dict, or list",
                )

            # Strictly verify retained parse-error inputs reproduce the exact claimed error code.
            reproduced_code: str | None = None
            reproduced_fb: str | None = None
            try:
                if spec.domain == "film":
                    re_parsed: Any = _parse_interactive_film_action(raw_action)
                else:
                    re_parsed = parse_action(spec.domain, raw_action)
                _canonical_recorded_action(spec.domain, re_parsed)
            except ActionParseError as exc:
                reproduced_code = exc.code
                reproduced_fb = f"[{spec.domain}] outcome=parse_error code={exc.code} message={exc}"
            else:
                if parse_err == "decode_cap":
                    # Probe decode_cap on a forked environment so live state is untouched.
                    probe_env = env.fork()
                    try:
                        apply_parsed_action(spec.domain, probe_env, re_parsed)
                    except (ValueError, OverflowError) as exc:
                        msg = str(exc)
                        if "decoded memory cap" in msg or "rational normalization work cap" in msg:
                            reproduced_code = "decode_cap"
                            reproduced_fb = (
                                f"[{spec.domain}] outcome=parse_error code=decode_cap message={msg}"
                            )
            if reproduced_code != parse_err:
                return _fail(
                    claimed_tid,
                    claimed_reward,
                    0.0,
                    claimed_status,
                    env.status,
                    f"turn[{idx}] forged or mismatched parse_error {parse_err!r} (actual {reproduced_code!r})",
                )
            if turn.get("feedback") != reproduced_fb:
                return _fail(
                    claimed_tid,
                    claimed_reward,
                    0.0,
                    claimed_status,
                    env.status,
                    f"turn[{idx}] parse_error feedback mismatch",
                )
            continue

        if not retained:
            return _fail(
                claimed_tid,
                claimed_reward,
                0.0,
                claimed_status,
                env.status,
                f"turn[{idx}] executed turn must retain raw_action",
            )

        if "raw_action" not in turn:
            return _fail(
                claimed_tid,
                claimed_reward,
                0.0,
                claimed_status,
                env.status,
                f"turn[{idx}] missing required raw_action field",
            )
        raw_action = turn["raw_action"]
        if type(raw_action) not in (str, dict, list):
            return _fail(
                claimed_tid,
                claimed_reward,
                0.0,
                claimed_status,
                env.status,
                f"turn[{idx}] executed raw_action must be str, dict, or list",
            )
        usage_before = env.usage
        try:
            if spec.domain == "film":
                parsed: Any = _parse_interactive_film_action(raw_action)
            else:
                parsed = parse_action(spec.domain, raw_action)
            _canonical_recorded_action(spec.domain, parsed)
            step_out = apply_parsed_action(spec.domain, env, parsed)
        except (ActionParseError, ValueError, OverflowError, TypeError) as exc:
            return _fail(
                claimed_tid,
                claimed_reward,
                0.0,
                claimed_status,
                env.status,
                f"turn[{idx}] replay failed: {exc}",
            )

        usage_after = env.usage
        expected_delta = {
            "read_words": usage_after.read_words - usage_before.read_words,
            "rounds": usage_after.rounds - usage_before.rounds,
            "actions": usage_after.actions - usage_before.actions,
        }
        expected_outcome = str(step_out.get("outcome", "unknown"))
        expected_status = env.status
        ref = step_out.get("refusal")
        expected_refusal_kind = ref.get("kind") if isinstance(ref, dict) else None
        expected_fb = format_step_feedback(spec.domain, step_out)

        if type(turn.get("outcome")) is not str or turn.get("outcome") != expected_outcome:
            return _fail(
                claimed_tid,
                claimed_reward,
                0.0,
                claimed_status,
                env.status,
                f"turn[{idx}] outcome mismatch",
            )
        if type(turn.get("status")) is not str or turn.get("status") != expected_status:
            return _fail(
                claimed_tid,
                claimed_reward,
                0.0,
                claimed_status,
                env.status,
                f"turn[{idx}] status mismatch",
            )
        if turn.get("refusal_kind") != expected_refusal_kind or (
            expected_refusal_kind is not None and type(turn.get("refusal_kind")) is not str
        ):
            return _fail(
                claimed_tid,
                claimed_reward,
                0.0,
                claimed_status,
                env.status,
                f"turn[{idx}] refusal_kind mismatch",
            )
        if type(turn.get("feedback")) is not str or turn.get("feedback") != expected_fb:
            return _fail(
                claimed_tid,
                claimed_reward,
                0.0,
                claimed_status,
                env.status,
                f"turn[{idx}] feedback mismatch",
            )
        if not _exact_int_dict_eq(turn.get("step_usage"), expected_delta):
            return _fail(
                claimed_tid,
                claimed_reward,
                0.0,
                claimed_status,
                env.status,
                f"turn[{idx}] step_usage mismatch",
            )

    if isinstance(env, ActionEnv):
        grade_out = env.grade(action_grader if action_grader is not None else ActionGapGrader())
        verified_settled = env.status == "settled"
        verified_bracket = bool(grade_out["has_bracket"])
    elif isinstance(env, BarrierEnv):
        grade_out = env.grade(barrier_grader if barrier_grader is not None else BarrierWidthGrader())
        verified_settled = env.status == "settled"
        verified_bracket = bool(grade_out["certified"])
    else:
        grade_out = env.grade(grader if grader is not None else BinaryVerdictGrader())
        verified_settled = bool(grade_out["settled"])
        verified_bracket = False

    verified_reward = float(grade_out["reward"])
    verified_status = env.status

    if verified_status != claimed_status:
        return _fail(
            claimed_tid,
            claimed_reward,
            verified_reward,
            claimed_status,
            verified_status,
            f"status mismatch: claimed {claimed_status!r} != verified {verified_status!r}",
        )
    if type(rec.get("settled")) is not bool or rec.get("settled") != verified_settled:
        return _fail(
            claimed_tid,
            claimed_reward,
            verified_reward,
            claimed_status,
            verified_status,
            "settled flag mismatch",
        )
    claimed_bracket = rec.get("has_bracket", False)
    if type(claimed_bracket) is not bool or claimed_bracket != verified_bracket:
        return _fail(
            claimed_tid,
            claimed_reward,
            verified_reward,
            claimed_status,
            verified_status,
            "has_bracket flag mismatch",
        )
    claimed_penalty = _parse_finite_float(rec.get("work_penalty"))
    verified_penalty = float(grade_out["work_penalty"])
    if claimed_penalty is None or claimed_penalty != verified_penalty:
        return _fail(
            claimed_tid,
            claimed_reward,
            verified_reward,
            claimed_status,
            verified_status,
            "work_penalty mismatch",
        )
    if verified_reward != claimed_reward:
        return _fail(
            claimed_tid,
            claimed_reward,
            verified_reward,
            claimed_status,
            verified_status,
            f"reward mismatch: claimed {claimed_reward!r} != verified {verified_reward!r}",
        )
    if not _exact_int_dict_eq(rec.get("total_usage"), _usage_to_dict(env.usage)):
        return _fail(
            claimed_tid,
            claimed_reward,
            verified_reward,
            claimed_status,
            verified_status,
            "total_usage mismatch",
        )
    if not _exact_int_dict_eq(rec.get("counters"), _counters_to_dict(env.counters)):
        return _fail(
            claimed_tid,
            claimed_reward,
            verified_reward,
            claimed_status,
            verified_status,
            "counters mismatch",
        )

    return AuditResult(
        ok=True,
        task_id_hex=claimed_tid,
        claimed_reward=claimed_reward,
        verified_reward=verified_reward,
        claimed_status=claimed_status,
        verified_status=verified_status,
        mismatch_reason=None,
    )


def write_trajectories_jsonl(
    path: str | Path,
    trajectories: Iterable[EpisodeTrajectory],
    *,
    max_records: int = MAX_AUDIT_RECORDS,
    max_line_bytes: int = MAX_AUDIT_LINE_BYTES,
) -> int:
    """Atomically serialize trajectories to a deterministic UTF-8 JSONL ledger file,
    enforcing the same line-byte and record caps as [`audit_jsonl_file`].
    """
    if type(max_records) is not int or max_records < 1:
        raise ValueError("max_records must be a positive exact int")
    if type(max_line_bytes) is not int or max_line_bytes < 1:
        raise ValueError("max_line_bytes must be a positive exact int")

    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".navier_ledger_", suffix=".tmp", dir=str(target.parent))
    tmp_path = Path(tmp_name)
    count = 0
    committed = False
    try:
        with os.fdopen(fd, "wb") as fh:
            for traj in trajectories:
                if count >= max_records:
                    raise ValueError(f"JSONL ledger exceeds max_records ({max_records})")
                if len(traj.turns) > MAX_AUDIT_TURNS:
                    raise ValueError(f"trajectory exceeds MAX_AUDIT_TURNS ({MAX_AUDIT_TURNS})")
                line = (json.dumps(traj.to_dict(), sort_keys=True, allow_nan=False) + "\n").encode(
                    "utf-8"
                )
                if len(line) > max_line_bytes:
                    raise ValueError(
                        f"serialized trajectory line ({len(line)} bytes) exceeds max_line_bytes ({max_line_bytes})"
                    )
                fh.write(line)
                count += 1
        os.replace(tmp_path, target)
        committed = True
    finally:
        if not committed:
            tmp_path.unlink(missing_ok=True)
    return count


def audit_jsonl_file(
    path: str | Path,
    *,
    grader: BinaryVerdictGrader | None = None,
    action_grader: ActionGapGrader | None = None,
    barrier_grader: BarrierWidthGrader | None = None,
    expected_budget: WorkBudget | None = None,
    expected_allow_probe: bool | None = None,
    strict_parse_errors: bool = True,
    max_records: int = MAX_AUDIT_RECORDS,
    max_line_bytes: int = MAX_AUDIT_LINE_BYTES,
) -> list[AuditResult]:
    """Stream and audit every trajectory line in a JSONL file with bounded line/record caps.

    Audit under the CPython minor version that wrote the ledger. The recorded
    feedback on malformed JSON quotes that interpreter's own message, which
    changes between versions, so another one can reject an honest record.
    """
    if type(max_records) is not int or max_records < 1:
        raise ValueError("max_records must be a positive exact int")
    if type(max_line_bytes) is not int or max_line_bytes < 1:
        raise ValueError("max_line_bytes must be a positive exact int")

    max_physical_lines = max_records * 2 + 64
    physical_lines = 0
    results: list[AuditResult] = []
    with Path(path).open("rb") as fh:
        while True:
            raw_line = fh.readline(max_line_bytes + 1)
            if not raw_line:
                break
            physical_lines += 1
            if physical_lines > max_physical_lines:
                raise ValueError(f"JSONL ledger exceeds physical line cap ({max_physical_lines})")
            if len(raw_line) > max_line_bytes:
                raise ValueError(f"JSONL line exceeds max_line_bytes ({max_line_bytes})")
            if not raw_line.strip():
                continue
            if len(results) >= max_records:
                raise ValueError(f"JSONL ledger exceeds max_records ({max_records})")
            try:
                text = raw_line.decode("utf-8")
                obj = json.loads(
                    text,
                    parse_int=_parse_int_bounded,
                    parse_constant=lambda _c: (_ for _ in ()).throw(
                        ValueError("NaN/Infinity forbidden in audit ledger")
                    ),
                )
            except (UnicodeDecodeError, json.JSONDecodeError, ActionParseError, ValueError, RecursionError) as exc:
                results.append(_fail("", 0.0, 0.0, "", "", f"corrupt JSONL line: {exc}"))
                continue
            results.append(
                audit_trajectory(
                    obj,
                    grader=grader,
                    action_grader=action_grader,
                    barrier_grader=barrier_grader,
                    expected_budget=expected_budget,
                    expected_allow_probe=expected_allow_probe,
                    strict_parse_errors=strict_parse_errors,
                )
            )
    return results
