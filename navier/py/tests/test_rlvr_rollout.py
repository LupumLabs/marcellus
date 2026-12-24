"""Tests for multi-turn interactive RLVR rollouts and zero-trust JSONL trajectory auditing."""

from fractions import Fraction
import json
from pathlib import Path
import sys

from cost_growth import assert_cost_ratio_below
import pytest

from navier import ActionGapGrader, BinaryVerdictGrader, WorkBudget
from navier.rlvr import (
    ALL_DOMAINS,
    MAX_AUDIT_TURNS,
    apply_parsed_action,
    audit_jsonl_file,
    audit_trajectory,
    generate_task_spec,
    make_env,
    parse_action,
    run_interactive_episode,
    write_trajectories_jsonl,
)
from navier.rlvr.__main__ import main


def _crt_schedule(moduli: list[int]) -> list[list[int]]:
    out = []
    for i, m in enumerate(moduli):
        cof = 1
        for j, other in enumerate(moduli):
            if i != j:
                cof = (cof * (other % m)) % m
        out.append([m, pow(cof, -1, m)])
    return out


def test_multi_turn_unit_sign_parse_recovery_probe_and_audit():
    spec = None
    for idx in range(64):
        cand = generate_task_spec("unit_sign", "train", "easy", idx)
        if cand.metadata.get("family") == "positive_margin":
            spec = cand
            break
    assert spec is not None
    coeffs = spec.task.coeffs  # type: ignore[union-attr]
    probed_leaves: list[list[int]] = []

    def policy(prompt: str, history: tuple[str, ...]) -> str:
        turn = len(history)
        if turn == 0:
            assert "probe_leaves" in prompt
            return '{"kind": "subdivision", "scale": 1.5}'
        if turn == 1:
            assert "outcome=parse_error code=float_forbidden" in history[-1]
            return json.dumps({"kind": "probe_leaves", "factor": coeffs, "max_depth": 12, "max_leaves": 128})
        fb = history[-1]
        assert "probe_leaves=" in fb
        leaves_json = fb.split("probe_leaves=", 1)[1].split(" remaining(", 1)[0]
        probed_leaves.extend(json.loads(leaves_json))
        return json.dumps(
            {
                "kind": "subdivision",
                "scale": 1,
                "root": [1],
                "factor": coeffs,
                "leaves": probed_leaves,
            }
        )

    grader = BinaryVerdictGrader(settled_reward=1.0, efficiency_fraction=0.2)
    traj = run_interactive_episode(spec, policy, max_turns=5, grader=grader, allow_probe=True)
    assert traj.settled is True
    assert traj.final_status == "settled"
    assert traj.reward > 0.5
    assert len(traj.turns) == 3
    assert traj.turns[0].parse_error == "float_forbidden"
    assert traj.turns[0].raw_action_retained is True
    assert traj.turns[1].outcome == "inconclusive"
    assert traj.turns[2].outcome == "certified"

    audit = audit_trajectory(traj, grader=grader)
    assert audit.ok is True
    assert audit.verified_reward == traj.reward
    assert audit.verified_status == "settled"


def test_multi_turn_film_probe_receipt_public_composition_and_audit():
    spec = generate_task_spec("film", "validation", "easy", 0)
    ref_wind = spec.metadata["reference_wind_drift"]
    horizon = spec.task.horizon_ticks  # type: ignore[union-attr]

    # Public parse_action -> apply_parsed_action composition works directly for film lists.
    direct_env = make_env(spec)
    direct_out = apply_parsed_action("film", direct_env, parse_action("film", [ref_wind] * horizon))
    assert direct_out["status"] == "settled"

    def policy(prompt: str, history: tuple[str, ...]) -> dict:
        if len(history) == 0:
            assert "'kind': 'probe'" in prompt
            return {"kind": "probe", "wind_drift": ref_wind}
        if len(history) == 1:
            fb = history[0]
            assert "probe_receipt=" in fb
            receipt_json = fb.split("probe_receipt=", 1)[1].split(" remaining(", 1)[0]
            receipt = json.loads(receipt_json)
            assert isinstance(receipt, dict) and receipt is not None
            assert "arrived_nl" in receipt and "before_nl" in receipt and "digest" in receipt
        return {"kind": "step", "wind_drift": ref_wind}

    traj = run_interactive_episode(spec, policy, max_turns=horizon + 2, allow_probe=True)
    assert traj.settled is True
    assert traj.counters["cancelled"] == 1
    assert traj.counters["committed"] == horizon
    assert traj.reward == 1.0

    audit = audit_trajectory(traj)
    assert audit.ok is True
    assert audit.verified_reward == 1.0


def test_multi_turn_action_and_observation_rollout_and_audit(tmp_path: Path):
    # Action domain: multi-turn refusal -> finish -> JSONL round-trip -> audit.
    act_spec = generate_task_spec("action", "train", "easy", 0)

    def act_policy(_prompt: str, history: tuple[str, ...]) -> dict:
        if len(history) == 0:
            # Turn 0: invalid empty dual certificate -> refused cleanly.
            return {"kind": "dual", "certificate": {"cut": 0, "pieces": []}}
        assert "outcome=refused" in history[-1]
        return {"kind": "finish"}

    act_grader = ActionGapGrader()
    act_traj = run_interactive_episode(act_spec, act_policy, max_turns=2, action_grader=act_grader)
    assert len(act_traj.turns) == 2
    assert act_traj.turns[0].outcome == "refused" and act_traj.turns[0].refusal_kind == "dual"
    assert (
        act_traj.turns[1].outcome == "refused"
        and act_traj.turns[1].refusal_kind == "incomplete_bracket"
    )
    assert act_traj.final_status == "running"

    # Observation domain: multi-turn parse recovery -> refused certificate -> audit.
    obs_spec = generate_task_spec("observation", "train", "easy", 0)
    n = obs_spec.task.state_count  # type: ignore[union-attr]

    def obs_policy(_prompt: str, history: tuple[str, ...]) -> str | dict:
        if len(history) == 0:
            return '{"witness_scale": 1.25}'
        assert "code=float_forbidden" in history[-1]
        return {
            "witness_scale": 1,
            "primal": [0] * n,
            "dual": [0] * n,
            "entry_time": 0,
            "period": 1,
            "prefix": [],
            "trajectories": [0] * n,
            "heights": [0],
            "coefficient_denominator": 1,
            "entry_weights": [],
            "block_weights": [1],
        }

    obs_traj = run_interactive_episode(obs_spec, obs_policy, max_turns=2)
    assert len(obs_traj.turns) == 2
    assert obs_traj.turns[0].parse_error == "float_forbidden"
    assert obs_traj.turns[1].outcome == "refused"

    ledger = tmp_path / "five_domains.jsonl"
    assert write_trajectories_jsonl(ledger, [act_traj, obs_traj]) == 2
    audited = audit_jsonl_file(ledger, action_grader=act_grader)
    assert len(audited) == 2
    assert all(r.ok for r in audited)


def test_jsonl_roundtrip_tamper_forged_parse_error_and_turn_integrity(tmp_path: Path):
    spec = generate_task_spec("residue_sign", "test", "medium", 3)
    expected_sign = spec.metadata["expected_sign"]
    wrong_sign = "negative" if expected_sign != "negative" else "positive"
    sched = _crt_schedule([4_611_686_018_427_387_847, 4_611_686_018_427_387_817])

    def policy(_prompt: str, history: tuple[str, ...]) -> dict:
        if len(history) == 0:
            return {"claimed_sign": wrong_sign, "scale": spec.metadata["common_scale"], "schedule": sched}
        assert "sign_mismatch" in history[-1]
        return {"claimed_sign": expected_sign, "scale": spec.metadata["common_scale"], "schedule": sched}

    grader = BinaryVerdictGrader(settled_reward=1.0, efficiency_fraction=0.1)
    traj = run_interactive_episode(spec, policy, max_turns=4, grader=grader)
    assert traj.settled is True
    assert len(traj.turns) == 2

    ledger = tmp_path / "trajectories.jsonl"
    assert write_trajectories_jsonl(ledger, [traj]) == 1
    results = audit_jsonl_file(ledger, grader=grader)
    assert len(results) == 1 and results[0].ok is True

    base = traj.to_dict()

    # Aggregate-level tampering checks.
    for field, value, expected_substr in (
        ("reward", 99.0, "reward mismatch"),
        ("reward", True, "invalid or non-finite claimed reward"),
        ("work_penalty", 0.0, "work_penalty mismatch"),
        ("task_id_hex", "deadbeef", "task_id_hex mismatch"),
        ("seed", base["seed"] + 1, "seed mismatch"),
        ("settled", 1, "settled flag mismatch"),
        ("total_usage", {"read_words": 0, "rounds": 0, "actions": 0}, "total_usage mismatch"),
    ):
        forged = dict(base)
        forged[field] = value
        res = audit_trajectory(forged, grader=grader)
        assert res.ok is False, f"tampering {field} should have failed audit"
        assert res.mismatch_reason is not None and expected_substr in res.mismatch_reason

    # Per-turn tampering checks for EVERY recorded turn field.
    for turn_field, bad_val, expected_substr in (
        ("turn", 99, "turn index mismatch"),
        ("outcome", "certified", "outcome mismatch"),
        ("status", "settled", "status mismatch"),
        ("refusal_kind", "fabricated", "refusal_kind mismatch"),
        ("feedback", "[residue_sign] forged feedback", "feedback mismatch"),
        (
            "step_usage",
            {"read_words": False, "rounds": True, "actions": True},
            "step_usage mismatch",
        ),
    ):
        forged = json.loads(json.dumps(base))
        forged["turns"][0][turn_field] = bad_val
        res = audit_trajectory(forged, grader=grader)
        assert res.ok is False, f"tampering turns[0].{turn_field} must fail audit"
        assert expected_substr in (res.mismatch_reason or "")

    # Forged parse_error hiding an executable film probe is rejected even with expected_allow_probe=False.
    film_spec = generate_task_spec("film", "train", "easy", 0)
    ref_wind = film_spec.metadata["reference_wind_drift"]
    horizon = film_spec.task.horizon_ticks  # type: ignore[union-attr]
    film_traj = run_interactive_episode(
        film_spec,
        lambda _p, _h: {"wind_drifts": [ref_wind] * horizon},
        max_turns=2,
        allow_probe=False,
    )
    film_base = film_traj.to_dict()
    concealed = json.loads(json.dumps(film_base))
    concealed["turns"].insert(
        0,
        {
            "turn": 0,
            "raw_action": {"kind": "probe", "wind_drift": ref_wind},
            "raw_action_retained": True,
            "parse_error": "invalid_field",
            "outcome": "parse_error",
            "status": "running",
            "refusal_kind": "parse:invalid_field",
            "feedback": "[film] outcome=parse_error code=invalid_field message=forged",
            "step_usage": None,
        },
    )
    concealed["turns"][1]["turn"] = 1
    res_concealed = audit_trajectory(concealed, expected_allow_probe=False)
    assert res_concealed.ok is False and "forged or mismatched parse_error" in (
        res_concealed.mismatch_reason or ""
    )

    # Extra post-terminal turn rejected.
    extra_turn = json.loads(json.dumps(base))
    extra_turn["turns"].append(extra_turn["turns"][-1])
    res_extra = audit_trajectory(extra_turn, grader=grader)
    assert res_extra.ok is False and "after terminal status" in (res_extra.mismatch_reason or "")

    # Expected budget and expected_allow_probe enforcement.
    res_wrong_budget = audit_trajectory(base, grader=grader, expected_budget=WorkBudget(1, 1, 1))
    assert res_wrong_budget.ok is False and "expected_budget" in (res_wrong_budget.mismatch_reason or "")
    res_wrong_probe = audit_trajectory(base, grader=grader, expected_allow_probe=False)
    assert res_wrong_probe.ok is False and "expected_allow_probe" in (res_wrong_probe.mismatch_reason or "")


def _budget_words(budget: WorkBudget) -> tuple[int, int, int]:
    return budget.max_read_words, budget.max_rounds, budget.max_actions


@pytest.mark.parametrize("domain", ALL_DOMAINS)
def test_toolkit_default_budget_is_the_native_default(domain):
    spec = generate_task_spec(domain, "train", "easy", 0)
    env = make_env(spec)
    assert _budget_words(env.budget) == _budget_words(type(env)(spec.task).budget)


def test_a_record_cannot_choose_its_own_budget(tmp_path: Path, capsys):
    """Extra attempts bought with a self-declared budget must not audit clean."""
    spec = generate_task_spec("residue_sign", "train", "easy", 0)
    sign = spec.metadata["expected_sign"]
    honest = {
        "claimed_sign": sign,
        "scale": spec.metadata["common_scale"],
        "schedule": _crt_schedule([4_611_686_018_427_387_847, 4_611_686_018_427_387_817]),
    }
    wrong = dict(honest, claimed_sign="negative" if sign != "negative" else "positive")

    def play(budget):
        attempts = iter([wrong] * 39 + [honest])
        return run_interactive_episode(spec, lambda _p, _h: next(attempts), max_turns=64, budget=budget)

    within = play(None)
    assert (within.final_status, within.reward) == ("truncated", 0.0)
    assert audit_trajectory(within).ok is True

    unbounded = WorkBudget(*[2**64 - 1] * 3)
    beyond = play(unbounded)
    assert (beyond.final_status, beyond.reward) == ("settled", 1.0)
    refused = audit_trajectory(beyond)
    assert refused.ok is False and "expected_budget" in (refused.mismatch_reason or "")
    assert audit_trajectory(beyond, expected_budget=unbounded).ok is True
    assert audit_trajectory(within, expected_budget=unbounded).ok is False

    ledger = tmp_path / "beyond.jsonl"
    write_trajectories_jsonl(ledger, [beyond])
    named = ["--expect-budget", *map(str, _budget_words(unbounded))]
    assert main(["audit", str(ledger)]) == 1
    assert main(["audit", str(ledger), *named]) == 0
    with pytest.raises(SystemExit):
        main(["audit", str(ledger), "--expect-budget", "1", "1", "-1"])
    capsys.readouterr()


def test_overflow_integers_bounded_results_large_rationals_and_aligned_caps(tmp_path: Path):
    spec = generate_task_spec("film", "train", "easy", 1)
    ref_wind = spec.metadata["reference_wind_drift"]
    horizon = spec.task.horizon_ticks  # type: ignore[union-attr]
    good_traj = run_interactive_episode(
        spec,
        lambda _p, _h: {"wind_drifts": [ref_wind] * horizon},
        max_turns=2,
    )
    good_dict = good_traj.to_dict()

    # 10**350 in reward or work_penalty fails cleanly without aborting subsequent records in JSONL.
    huge_reward = dict(good_dict, reward=10**350)
    huge_penalty = dict(good_dict, work_penalty=10**350)
    huge_tid = dict(good_dict, task_id_hex="a" * 500_000, final_status="s" * 500_000)
    mixed_file = tmp_path / "mixed.jsonl"
    mixed_file.write_text(
        "\n".join(
            [
                json.dumps(huge_reward),
                json.dumps(huge_penalty),
                json.dumps(huge_tid),
                "{corrupt",
                json.dumps(good_dict),
            ]
        )
        + "\n\n",
        encoding="utf-8",
    )
    mixed_res = audit_jsonl_file(mixed_file, max_records=5)
    assert len(mixed_res) == 5
    assert mixed_res[0].ok is False and "reward" in (mixed_res[0].mismatch_reason or "")
    assert mixed_res[1].ok is False and "work_penalty" in (mixed_res[1].mismatch_reason or "")
    assert mixed_res[2].ok is False
    # AuditResult retains strictly bounded strings even for 500 KiB invalid ledger fields.
    assert len(mixed_res[2].task_id_hex) <= 256
    assert len(mixed_res[2].claimed_status) <= 32
    assert len(mixed_res[2].mismatch_reason or "") <= 256
    assert mixed_res[3].ok is False and "corrupt JSONL" in (mixed_res[3].mismatch_reason or "")
    assert mixed_res[4].ok is True

    # Structured >4300-digit integral and non-integral rationals fail cleanly as int_too_large BEFORE env execution.
    act_spec = generate_task_spec("action", "train", "easy", 0)
    big_rat = Fraction(1 << 15_000, 3)
    big_int = 1 << 15_000

    def huge_rat_policy(_prompt: str, history: tuple[str, ...]) -> dict:
        if len(history) == 0:
            return {
                "kind": "dual",
                "certificate": {
                    "cut": 0,
                    "pieces": [
                        {
                            "stop": big_rat,
                            "costate": [[0], [0]],
                            "tests": [],
                            "envelope": [0],
                            "rate_evidence": [
                                {"kind": "subdivision", "scale": 1, "root": [1], "factor": [1], "leaves": [[0, 0]]},
                                {"kind": "subdivision", "scale": 1, "root": [1], "factor": [1], "leaves": [[0, 0]]},
                            ],
                            "vertex_evidence": [],
                        }
                    ],
                },
            }
        if len(history) == 1:
            assert "code=int_too_large" in history[0]
            return {
                "kind": "dual",
                "certificate": {
                    "cut": 0,
                    "pieces": [
                        {
                            "stop": big_int,
                            "costate": [[0], [0]],
                            "tests": [],
                            "envelope": [0],
                            "rate_evidence": [
                                {"kind": "subdivision", "scale": 1, "root": [1], "factor": [1], "leaves": [[0, 0]]},
                                {"kind": "subdivision", "scale": 1, "root": [1], "factor": [1], "leaves": [[0, 0]]},
                            ],
                            "vertex_evidence": [],
                        }
                    ],
                },
            }
        assert "code=int_too_large" in history[1]
        return {"kind": "finish"}

    big_traj = run_interactive_episode(act_spec, huge_rat_policy, max_turns=3)
    assert big_traj.turns[0].parse_error == "int_too_large"
    assert big_traj.turns[0].raw_action_retained is False
    assert big_traj.turns[1].parse_error == "int_too_large"
    assert big_traj.turns[1].raw_action_retained is False
    assert big_traj.total_usage["actions"] == 1  # Only finish executed!
    # Strict audit rejects omitted parse_error turns; relaxed mode verifies them cleanly.
    assert audit_trajectory(big_traj, strict_parse_errors=True).ok is False
    assert audit_trajectory(big_traj, strict_parse_errors=False).ok is True

    # Two 1 MiB whitespace-padded film completions compact cleanly and round-trip under the default 2 MiB cap.
    padded = (" " * 1_000_000) + json.dumps({"kind": "probe", "wind_drift": ref_wind})

    def padded_policy(_prompt: str, history: tuple[str, ...]) -> str | dict:
        if len(history) < 2:
            return padded
        return {"wind_drifts": [ref_wind] * horizon}

    compact_traj = run_interactive_episode(spec, padded_policy, max_turns=4, allow_probe=True)
    compact_ledger = tmp_path / "compact.jsonl"
    assert write_trajectories_jsonl(compact_ledger, [compact_traj]) == 1
    assert compact_ledger.stat().st_size < 16_384
    assert audit_jsonl_file(compact_ledger)[0].ok is True

    # Aligned turn cap at rollout admission and atomic writer caps.
    with pytest.raises(ValueError, match="max_turns"):
        run_interactive_episode(spec, lambda _p, _h: {}, max_turns=MAX_AUDIT_TURNS + 1)

    capped_path = tmp_path / "capped.jsonl"
    with pytest.raises(ValueError, match="max_line_bytes"):
        write_trajectories_jsonl(capped_path, [good_traj], max_line_bytes=50)
    assert not capped_path.exists()

    with pytest.raises(ValueError, match="max_records"):
        write_trajectories_jsonl(capped_path, [good_traj, good_traj], max_records=1)
    assert not capped_path.exists()

    # Invalid UTF-8 parse error omits raw_action cleanly for UTF-8 JSONL safety.
    def bad_utf8_policy(_prompt: str, history: tuple[str, ...]) -> str | dict:
        if len(history) == 0:
            return "\ud800" + ("x" * 10_000)
        return {"wind_drifts": [ref_wind] * horizon}

    utf8_traj = run_interactive_episode(spec, bad_utf8_policy, max_turns=3)
    assert utf8_traj.turns[0].parse_error == "invalid_utf8"
    assert utf8_traj.turns[0].raw_action is None and utf8_traj.turns[0].raw_action_retained is False
    utf8_ledger = tmp_path / "utf8_safe.jsonl"
    assert write_trajectories_jsonl(utf8_ledger, [utf8_traj]) == 1
    assert audit_jsonl_file(utf8_ledger, strict_parse_errors=True)[0].ok is False
    assert audit_jsonl_file(utf8_ledger, strict_parse_errors=False)[0].ok is True


def test_round2_audit_and_rollout_security_regressions(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
):
    film_spec = generate_task_spec("film", "train", "easy", 0)
    ref_wind = film_spec.metadata["reference_wind_drift"]
    horizon = film_spec.task.horizon_ticks  # type: ignore[union-attr]

    # 1. An invalid action is retained up to the node and depth caps and omitted past them.
    #    k doublings of [0] expand to 3 * 2^k - 1 nodes: 191 fit under the cap of 256 and 383
    #    do not.
    def nested(levels: int, width: int) -> list:
        value: list = [0]
        for _ in range(levels):
            value = [value] * width
        return value

    def refuse(action: list, retained: bool) -> None:
        dag_traj = run_interactive_episode(
            film_spec,
            lambda _p, h: action if len(h) == 0 else {"wind_drifts": [ref_wind] * horizon},
            max_turns=3,
        )
        refused = dag_traj.turns[0]
        assert refused.parse_error is not None
        assert refused.raw_action_retained is retained
        assert refused.raw_action == (action if retained else None)
        assert audit_trajectory(dag_traj, strict_parse_errors=False).ok is True

    refuse(nested(6, 2), retained=True)
    refuse(nested(7, 2), retained=False)
    refuse(nested(15, 1), retained=True)
    refuse(nested(16, 1), retained=False)

    # Refusing must not expand the shared structure: 8 times the nodes cost no more.
    small, large = nested(15, 2), nested(18, 2)
    assert_cost_ratio_below(
        4, lambda: refuse(small, retained=False), lambda: refuse(large, retained=False)
    )

    # 2. Missing raw_action field on a retained turn is rejected even if None would reproduce the same error.
    us_spec = generate_task_spec("unit_sign", "train", "easy", 0)
    us_traj = run_interactive_episode(us_spec, lambda _p, _h: [], max_turns=1)
    assert us_traj.turns[0].parse_error == "invalid_schema"
    assert us_traj.turns[0].raw_action_retained is True
    missing_raw = us_traj.to_dict()
    del missing_raw["turns"][0]["raw_action"]
    res_missing = audit_trajectory(missing_raw, strict_parse_errors=True)
    assert res_missing.ok is False and "missing required raw_action" in (
        res_missing.mismatch_reason or ""
    )

    # 3. Rejected Fraction-valued integer field is never coerced to executable int 0.
    frac_traj = run_interactive_episode(
        film_spec,
        lambda _p, h: {"kind": "probe", "wind_drift": Fraction(0, 1)}
        if len(h) == 0
        else {"wind_drifts": [ref_wind] * horizon},
        max_turns=3,
    )
    assert frac_traj.turns[0].parse_error == "out_of_range"
    assert frac_traj.turns[0].raw_action is None and frac_traj.turns[0].raw_action_retained is False
    assert audit_trajectory(frac_traj, strict_parse_errors=True).ok is False
    assert audit_trajectory(frac_traj, strict_parse_errors=False).ok is True

    # 4. Oversized completion, 5000-char prose, and 5000-byte padded missing_field all pass relaxed audit.
    omitted_inputs = [
        "x" * (1_048_576 + 10),
        "prose " * 1000,
        (" " * 5000) + '{"kind": "probe"}',
    ]
    for bad_input, expected_code in zip(
        omitted_inputs, ("oversized", "no_json_block", "missing_field"), strict=True
    ):
        tr = run_interactive_episode(
            film_spec,
            lambda _p, h, b=bad_input: b if len(h) == 0 else {"wind_drifts": [ref_wind] * horizon},
            max_turns=3,
        )
        assert tr.turns[0].parse_error == expected_code
        assert tr.turns[0].raw_action_retained is False
        assert audit_trajectory(tr, strict_parse_errors=False).ok is True

    # 5. Lowered interpreter int_max_str_digits=640 converts 701-digit rationals to recoverable int_too_large,
    #    and absent sys.get_int_max_str_digits (CPython 3.10.0-3.10.6) falls back cleanly to MAX_INT_DIGITS.
    act_spec = generate_task_spec("action", "train", "easy", 0)
    getter = getattr(sys, "get_int_max_str_digits", None)
    setter = getattr(sys, "set_int_max_str_digits", None)
    if callable(getter) and callable(setter):
        prev_limit = getter()
        try:
            setter(640)
            d701_int = 10**700
            d701_frac = Fraction(10**700, 3)

            def lowered_limit_policy(_p: str, h: tuple[str, ...]) -> dict:
                val = d701_int if len(h) == 0 else d701_frac
                if len(h) < 2:
                    return {
                        "kind": "dual",
                        "certificate": {
                            "cut": 0,
                            "pieces": [
                                {
                                    "stop": val,
                                    "costate": [[0], [0]],
                                    "tests": [],
                                    "envelope": [0],
                                    "rate_evidence": [
                                        {"kind": "subdivision", "scale": 1, "root": [1], "factor": [1], "leaves": [[0, 0]]},
                                        {"kind": "subdivision", "scale": 1, "root": [1], "factor": [1], "leaves": [[0, 0]]},
                                    ],
                                    "vertex_evidence": [],
                                }
                            ],
                        },
                    }
                return {"kind": "finish"}

            lim_traj = run_interactive_episode(act_spec, lowered_limit_policy, max_turns=3)
            assert lim_traj.turns[0].parse_error == "int_too_large"
            assert lim_traj.turns[1].parse_error == "int_too_large"
            assert lim_traj.total_usage["actions"] == 1
            lim_path = tmp_path / "lowered_limit.jsonl"
            assert write_trajectories_jsonl(lim_path, [lim_traj]) == 1
        finally:
            setter(prev_limit)

    with monkeypatch.context() as mp:
        mp.delattr(sys, "get_int_max_str_digits", raising=False)
        fallback_traj = run_interactive_episode(
            film_spec,
            lambda _p, _h: {"wind_drifts": [ref_wind] * horizon},
            max_turns=2,
        )
        assert fallback_traj.settled is True
        assert audit_trajectory(fallback_traj).ok is True

    # 6. BaseException (KeyboardInterrupt) during write_trajectories_jsonl leaves no temp ledger behind.
    interrupted_dir = tmp_path / "interrupt_test"
    interrupted_dir.mkdir()
    target = interrupted_dir / "ledger.jsonl"

    def interrupting_gen():
        yield us_traj
        raise KeyboardInterrupt("simulated ctrl-c")

    with pytest.raises(KeyboardInterrupt):
        write_trajectories_jsonl(target, interrupting_gen())
    assert list(interrupted_dir.iterdir()) == []


def test_multi_turn_barrier_rollout_jsonl_and_strict_audit(tmp_path: Path):
    from navier import BarrierWidthGrader

    spec = None
    for idx in range(32):
        cand = generate_task_spec("barrier", "validation", "easy", idx)
        if cand.metadata.get("family") == "curved_improving":
            spec = cand
            break
    assert spec is not None
    ref_pair = spec.metadata["reference_pair"]
    grader = BarrierWidthGrader(verify_reward=0.25, tightening_bonus=0.75, efficiency_fraction=0.1)

    def policy(prompt: str, history: tuple[str, ...]) -> dict:
        if len(history) == 0:
            assert "Domain: barrier" in prompt
            return {"kind": "finish"}  # Turn 0: refused cleanly (no certified interval yet)
        if len(history) == 1:
            assert "no_certified_interval" in history[0]
            return {
                "kind": "submit_pair",
                "upper_deficit": ref_pair["upper_deficit"],
                "lower_deficit": ref_pair["lower_deficit"],
            }
        assert "best_width=" in history[-1]
        return {"kind": "finish"}

    traj = run_interactive_episode(spec, policy, max_turns=4, barrier_grader=grader)
    assert traj.settled is True
    assert traj.has_bracket is True
    assert traj.reward > 0.25
    assert len(traj.turns) == 3
    assert traj.turns[0].outcome == "refused"
    assert traj.turns[1].outcome == "certified"
    assert traj.turns[2].outcome == "certified"

    ledger = tmp_path / "barrier.jsonl"
    assert write_trajectories_jsonl(ledger, [traj]) == 1
    audited = audit_jsonl_file(ledger, barrier_grader=grader)
    assert len(audited) == 1 and audited[0].ok is True
    assert audited[0].verified_reward == traj.reward

    # Interactive startup probe parsing, feedback formatting, prompt gating, and disabled refusal.
    from navier import BarrierEnv, BarrierTask
    from navier.rlvr import ActionParseError, format_step_feedback, parse_action, render_task_prompt

    st_task = BarrierTask(
        parameters={
            "epsilon": Fraction(1, 2),
            "kappa": 1,
            "outer_radius": 2,
            "minimum_radius": Fraction(1, 2),
            "boundary": {"kind": "controlled", "concentration": Fraction(1, 2)},
        },
        observations=[{"outer_radius": 2, "amount": Fraction(7, 6)}],
        horizon=Fraction(1, 8192),
    )
    assert "propose_startup" in render_task_prompt("barrier", st_task, interactive=True, allow_probe=True)
    assert "propose_startup" not in render_task_prompt("barrier", st_task, interactive=True, allow_probe=False)
    with pytest.raises(ActionParseError):
        parse_action("barrier", {"kind": "propose_startup", "smoothing": "1/8", "durations": []})
    with pytest.raises(ActionParseError):
        parse_action("barrier", {"kind": "propose_startup", "smoothing": "1/8", "durations": [0]})

    parsed_probe = parse_action(
        "barrier", {"kind": "propose_startup", "smoothing": "1/8", "durations": ["1/8192"]}
    )
    dis_env = BarrierEnv(st_task, allow_startup_probe=False)
    dis_out = apply_parsed_action("barrier", dis_env, parsed_probe)
    assert dis_out["outcome"] == "refused"
    assert "startup_probe_disabled" in format_step_feedback("barrier", dis_out)

    en_env = BarrierEnv(st_task, allow_startup_probe=True)
    en_out = apply_parsed_action("barrier", en_env, parsed_probe)
    fb_probe = format_step_feedback("barrier", en_out)
    assert "startup_pair=" in fb_probe
    pair_payload = json.loads(fb_probe.split("startup_pair=", 1)[1].split(" remaining(", 1)[0])
    assert pair_payload["kind"] == "startup_pair"
    cert_out = apply_parsed_action(
        "barrier",
        en_env,
        parse_action(
            "barrier",
            {
                "kind": "submit_pair",
                "upper_deficit": pair_payload["upper_deficit"],
                "lower_deficit": pair_payload["lower_deficit"],
            },
        ),
    )
    assert cert_out["outcome"] == "certified"
