"""End-to-end tests for Navier's Python RLVR environments, graders, and batch verifiers."""

from fractions import Fraction
import json

import pytest

import navier
from navier import (
    ActionEnv,
    ActionGapGrader,
    ActionTask,
    BarrierEnv,
    BarrierTask,
    BarrierWidthGrader,
    BinaryVerdictGrader,
    DyadicLeaf,
    FilmEnv,
    FilmTask,
    ObservationEnv,
    ObservationTask,
    ResidueSignEnv,
    ResidueSignTask,
    UnitSignEnv,
    UnitSignTask,
    UnitSquareTerm,
    WorkBudget,
    evaluate_action_batch,
    evaluate_barrier_batch,
    evaluate_film_batch,
    generate_action_task,
    generate_barrier_task,
    generate_film_task,
    generate_observation_task,
    generate_residue_sign_task,
    generate_unit_sign_task,
    refute_unit_sign_bracket,
    split_seed,
    verify_dual_arc,
    verify_observation_batch,
    verify_primal_path,
    verify_residue_sign_batch,
    verify_unit_sign_batch,
)


def _const_pos_evidence(val: int = 1) -> dict:
    return {
        "kind": "subdivision",
        "scale": 1,
        "root": [1],
        "factor": [val],
        "leaves": [(0, 0)],
    }


def _zero_nonneg_evidence() -> dict:
    return {
        "kind": "subdivision",
        "scale": 1,
        "root": [],
        "factor": [1],
        "leaves": [(0, 0)],
    }


def _forced_jump_exact_dual() -> dict:
    # Exact optimal dual for forced_jump_model(): P=(4,4), z=(2,2), Q=8 on [0, 1/4];
    # P=(4/3, 4/3), z=(2/3, 2/3), Q=8/9 on [1/4, 1]. Exact price = 8/3.
    # For constant pieces, all rate tests and vertex inequalities reduce to 0 >= 0.
    z = _zero_nonneg_evidence()
    return {
        "cut": 1,
        "pieces": [
            {
                "stop": Fraction(1, 4),
                "costate": [[4], [4]],
                "tests": [[[2], [2]]],
                "envelope": [8],
                "rate_evidence": [z, z],
                "vertex_evidence": [z, z, z],
            },
            {
                "stop": Fraction(1, 1),
                "costate": [[Fraction(4, 3)], [Fraction(4, 3)]],
                "tests": [[[Fraction(2, 3)], [Fraction(2, 3)]]],
                "envelope": [Fraction(8, 9)],
                "rate_evidence": [z, z],
                "vertex_evidence": [z, z, z, z],
            },
        ],
    }


def _forced_jump_zero_dual() -> dict:
    z = _zero_nonneg_evidence()
    return {
        "cut": 1,
        "pieces": [
            {
                "stop": Fraction(1, 4),
                "costate": [[0], [0]],
                "tests": [[[0], [0]]],
                "envelope": [0],
                "rate_evidence": [z, z],
                "vertex_evidence": [z, z, z],
            },
            {
                "stop": Fraction(1, 1),
                "costate": [[0], [0]],
                "tests": [[[0], [0]]],
                "envelope": [0],
                "rate_evidence": [z, z],
                "vertex_evidence": [z, z, z, z],
            },
        ],
    }


def _forced_jump_exact_primal() -> dict:
    # Linear path (0,0) -> (1/2, 1/2) on [0, 1/4] -> (1, 1) on [1/4, 1].
    # Local derivative r'(u) = (1/2, 1/2), term_upper = 1/2, exact action = 8/3.
    pos = _const_pos_evidence(1)
    z = _zero_nonneg_evidence()
    # Half-spaces of first slab triangle (0,0),(1,0),(0,1):
    # - x >= 0 -> u/2 -> primitive u -> left_order=1, factor=[1]
    # - y >= 0 -> u/2 -> primitive u -> left_order=1, factor=[1]
    # - 1 - x - y >= 0 -> 1 - u -> right_order=1, factor=[1]
    ev_u = {
        "kind": "subdivision",
        "scale": 1,
        "left_order": 1,
        "right_order": 0,
        "root": [1],
        "factor": [1],
        "leaves": [(0, 0)],
    }
    ev_1_minus_u = {
        "kind": "subdivision",
        "scale": 1,
        "left_order": 0,
        "right_order": 1,
        "root": [1],
        "factor": [1],
        "leaves": [(0, 0)],
    }
    # On piece 2: x = 1/2 + u/2, y = 1/2 + u/2 in [0,1]^2:
    # - x >= 0 -> 1 + u > 0 on [0, 1]
    # - y >= 0 -> 1 + u > 0 on [0, 1]
    # - 1 - x >= 0 -> 1 - u -> right_order=1
    # - 1 - y >= 0 -> 1 - u -> right_order=1
    ev_1_plus_u = {
        "kind": "subdivision",
        "scale": 1,
        "root": [1],
        "factor": [1, 1],
        "leaves": [(0, 0)],
    }
    return {
        "cut": 1,
        "pieces": [
            {
                "stop": Fraction(1, 4),
                "path": [[0, Fraction(1, 2)], [0, Fraction(1, 2)]],
                "term_upper": [[Fraction(1, 2)]],
                "rate_evidence": [pos, pos],
                "hull_evidence": [ev_u, ev_1_minus_u, ev_u],
                "mass_pos_evidence": [pos],
                "upper_evidence": [z],
            },
            {
                "stop": Fraction(1, 1),
                "path": [
                    [Fraction(1, 2), Fraction(1, 2)],
                    [Fraction(1, 2), Fraction(1, 2)],
                ],
                "term_upper": [[Fraction(1, 2)]],
                "rate_evidence": [pos, pos],
                "hull_evidence": [ev_1_plus_u, ev_1_minus_u, ev_1_minus_u, ev_1_plus_u],
                "mass_pos_evidence": [pos],
                "upper_evidence": [z],
            },
        ],
    }


def test_unit_sign_env_multi_turn_fork_bracket_and_batch():
    # 1. Multi-turn probe, structured refusal, fork, subdivision & weighted SOS certification.
    task = UnitSignTask("positive", [5, -16, 16])
    env = UnitSignEnv(task)
    assert env.status == "running"
    assert env.task_id_hex == task.task_id_hex

    # Naive single leaf fails with structured refusal dict.
    s1 = env.submit_subdivision(
        scale=1,
        root=[1],
        factor=[5, -16, 16],
        leaves=[DyadicLeaf(0, 0)],
    )
    assert s1["outcome"] == "refused"
    assert s1["refusal"]["kind"] == "subdivision"
    assert s1["refusal"]["detail"] == "leaf_sign"
    assert s1["refusal"]["leaf"] == 0
    assert env.counters.refused == 1
    assert env.grade()["reward"] == 0.0

    # Fork independent branch for weighted SOS.
    branch = env.fork()

    # Branch A: probe leaves, then submit subdivision.
    probe = env.probe_leaves([5, -16, 16], max_depth=10, max_leaves=64)
    assert probe["outcome"] == "inconclusive"
    leaves = probe["probe_leaves"]
    assert len(leaves) >= 2

    cert = env.submit_subdivision(
        scale=1,
        root=[1],
        factor=[5, -16, 16],
        leaves=leaves,
    )
    assert cert["outcome"] == "certified"
    assert cert["status"] == "settled"
    assert cert["task_id_hex"] == task.task_id_hex
    graded = env.grade(BinaryVerdictGrader(settled_reward=1.0, efficiency_fraction=0.2))
    assert graded["settled"] is True
    assert 0.5 <= graded["reward"] <= 1.0

    # Branch B: settle via weighted SOS.
    w_cert = branch.submit_weighted(
        scale=1,
        root=[1],
        offset=1,
        terms=[UnitSquareTerm(1, "one", [-2, 4])],
    )
    assert w_cert["outcome"] == "certified"
    assert w_cert["method"]["kind"] == "weighted"
    assert branch.status == "settled"

    # 2. Direct bracket refutation of irrational double root (2u^2 - 1)^2.
    br = refute_unit_sign_bracket(
        "positive",
        [1, 0, -4, 0, 4],
        scale=1,
        divisor=[-1, 0, 2],
        cofactor=[-1, 0, 2],
        low=(0, 1),
        high=(1, 1),
    )
    assert br["ok"] is True
    assert br["claim"] == "positive"

    # 3. Procedural generator + GIL-free parallel batch verification.
    gen = generate_unit_sign_task(42, "medium", family="positive_margin")
    assert gen["expected_truth"] is True
    assert gen["family"] == "positive_margin"

    t_pos = UnitSignTask("positive", [1, 1, 2])
    t_neg = UnitSignTask("nonnegative", [1, -4, 3])
    t_irr = UnitSignTask("positive", [1, 0, -4, 0, 4])
    batch = [
        (
            t_pos,
            {
                "kind": "subdivision",
                "scale": 1,
                "root": [1],
                "factor": [1, 1, 2],
                "leaves": [(0, 0)],
            },
        ),
        (
            t_neg,
            {"kind": "point_refutation", "numerator": 2, "denominator": 3},
        ),
        (
            t_irr,
            {
                "kind": "bracket_refutation",
                "scale": 1,
                "divisor": [-1, 0, 2],
                "cofactor": [-1, 0, 2],
                "low": (0, 1),
                "high": (1, 1),
            },
        ),
        (
            t_pos,
            {"kind": "point_refutation", "numerator": 1, "denominator": 2},
            WorkBudget(1000, 100, 4),
        ),
    ]
    results = verify_unit_sign_batch(batch, max_workers=4)
    assert [r["outcome"] for r in results] == [
        "certified",
        "refuted",
        "refuted",
        "refused",
    ]


def test_action_env_untrusted_dual_primal_custom_model_and_grading():
    task = ActionTask.benchmark("forced_jump", target_gap=0)
    task_open = ActionTask.benchmark("forced_jump")
    assert task.model_id_hex == task_open.model_id_hex
    assert task.task_id_hex != task_open.task_id_hex

    # Round-trip model dict construction.
    rebuilt = ActionTask.from_dict(task.to_dict(), target_gap=Fraction(0, 1))
    assert rebuilt.task_id_hex == task.task_id_hex

    # One-shot untrusted verification functions.
    dual_ok = verify_dual_arc(task, _forced_jump_exact_dual())
    assert dual_ok["ok"] is True
    assert dual_ok["price"] == Fraction(8, 3)

    primal_ok = verify_primal_path(task, _forced_jump_exact_primal())
    assert primal_ok["ok"] is True
    assert primal_ok["action"] == Fraction(8, 3)

    # Interactive multi-turn monotonic refinement + fork + continuous gap grading.
    env = ActionEnv(task)
    grader = ActionGapGrader(bracket_reward=0.4, gap_bonus=0.6, gap_scale=1.0, efficiency_fraction=0.1)
    assert env.grade(grader)["reward"] == 0.0

    # Finish before bracket is refused.
    f0 = env.finish()
    assert f0["outcome"] == "refused"
    assert f0["refusal"]["kind"] == "incomplete_bracket"

    s1 = env.submit_dual(_forced_jump_zero_dual())
    assert s1["outcome"] == "certified" and s1["improved"] is True
    assert env.best_lower == Fraction(0, 1)

    s2 = env.submit_primal(_forced_jump_exact_primal())
    assert s2["outcome"] == "certified" and s2["has_bracket"] is True
    assert env.best_gap == Fraction(8, 3)
    wide_grade = env.grade(grader)
    assert wide_grade["has_bracket"] is True and wide_grade["reward"] > 0.2

    # Fork before tightening: branch A finishes early, branch B closes exact gap 0.
    branch = env.fork()
    assert branch.finish()["status"] == "settled"

    s3 = env.submit_dual(_forced_jump_exact_dual())
    assert s3["status"] == "settled"
    assert env.best_gap == Fraction(0, 1)
    exact_grade = env.grade(grader)
    assert exact_grade["tightness"] == 1.0
    assert exact_grade["reward"] > wide_grade["reward"]

    # Procedural SlabModel generator produces valid tasks.
    gen = generate_action_task(12, "medium")
    assert isinstance(gen["task"], ActionTask)
    model_dict = gen["task"].to_dict()
    assert any(t["s12"] != 0 for t in model_dict["terms"])

    # GIL-free parallel action batch evaluation.
    batch_res = evaluate_action_batch(
        [
            (
                task_open,
                [
                    {"kind": "dual", "certificate": _forced_jump_exact_dual()},
                    {"kind": "primal", "witness": _forced_jump_exact_primal()},
                    {"kind": "finish"},
                ],
            ),
            (task_open, [{"kind": "finish"}]),
        ],
        max_workers=2,
    )
    assert batch_res[0]["status"] == "settled"
    assert batch_res[0]["has_bracket"] is True
    assert batch_res[0]["gap"] == Fraction(0, 1)
    assert batch_res[1]["status"] == "running"
    assert batch_res[1]["has_bracket"] is False


def test_film_env_probe_cancel_fork_and_batch():
    gen = generate_film_task(7, "easy")
    task = gen["task"]
    ref_wind = gen["reference_wind_drift"]
    assert isinstance(task, FilmTask)

    env = FilmEnv(task, allow_probe=True)
    # Speculative probe cancels cleanly on OwnerCounters and keeps tick 0.
    p = env.probe(ref_wind)
    assert p["outcome"] == "inconclusive"
    assert p["progress"] == "probed"
    assert env.counters.cancelled == 1
    assert env.counters.committed == 0
    assert env.observation()["ticks_completed"] == 0

    branch = env.fork()
    for _ in range(task.horizon_ticks):
        out = branch.step(ref_wind)
    assert out["outcome"] == "certified"
    assert branch.status == "settled"
    assert branch.counters.committed == task.horizon_ticks
    assert branch.counters.cancelled == 1
    assert branch.grade()["reward"] == 1.0
    # Unbranched env remains at tick 0.
    assert env.observation()["ticks_completed"] == 0

    # Parallel batch rollout evaluation.
    items = [
        (task, [ref_wind] * task.horizon_ticks),
        (task, [ref_wind] * (task.horizon_ticks - 1)),
    ]
    batch_out = evaluate_film_batch(items, max_workers=2)
    assert batch_out[0]["certified"] is True and batch_out[0]["status"] == "settled"
    assert batch_out[1]["certified"] is False and batch_out[1]["status"] == "running"


def test_strict_type_validation_rejects_bool_and_oversized_rationals():
    with pytest.raises(TypeError):
        UnitSignTask("positive", [True])  # type: ignore[list-item]
    with pytest.raises(TypeError):
        WorkBudget(True, 10, 10)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        BinaryVerdictGrader(settled_reward=True)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        ActionGapGrader(bracket_reward=True)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        env = UnitSignEnv(UnitSignTask("positive", [1]))
        env.submit_subdivision(
            scale=1,
            left_order=True,  # type: ignore[arg-type]
            root=[1],
            factor=[1],
            leaves=[(0, 0)],
        )
    with pytest.raises(ValueError):
        verify_unit_sign_batch([], max_workers=0)
    with pytest.raises(ValueError):
        evaluate_action_batch([], max_workers=0)
    with pytest.raises(ValueError):
        evaluate_film_batch([], max_workers=0)
    with pytest.raises(OverflowError):
        ActionTask.benchmark("forced_jump", target_gap=1 << 20000)
    with pytest.raises(ValueError):
        BinaryVerdictGrader(efficiency_fraction=0.5)
    for name in navier.__all__:
        assert hasattr(navier, name)


def test_decode_budget_rejects_repeated_reference_amplification():
    task = ActionTask.benchmark("forced_jump")
    big_term = UnitSquareTerm(1, "one", [1, 2, 3])
    weighted_ev = {
        "kind": "weighted",
        "scale": 1,
        "root": [1],
        "offset": 1,
        "terms": [big_term] * 256,
    }
    piece = {
        "stop": Fraction(1, 1),
        "path": [[0], [0]],
        "term_upper": [[0]],
        "rate_evidence": [weighted_ev, weighted_ev],
        "hull_evidence": [weighted_ev] * 256,
        "mass_pos_evidence": [weighted_ev],
        "upper_evidence": [weighted_ev],
    }
    huge_witness = {"cut": 1, "pieces": [piece] * 128}

    with pytest.raises(ValueError, match="decoded memory cap"):
        verify_primal_path(task, huge_witness)

    env = ActionEnv(task)
    with pytest.raises(ValueError, match="decoded memory cap"):
        env.submit_primal(huge_witness)

    with pytest.raises(ValueError, match="decoded memory cap"):
        evaluate_action_batch([(task, [{"kind": "primal", "witness": huge_witness}])])

    # Repeated-reference empty-polynomial dual certificates charge retained
    # RawDualPiece and RawPolyPair vector storage and hit the 32 MiB batch cap.
    min_ev = {"kind": "weighted", "scale": 1, "root": [1], "offset": 0, "terms": []}
    empty_dual_piece = {
        "stop": 1,
        "costate": [[], []],
        "tests": [[[], []]] * 64,
        "envelope": [],
        "rate_evidence": [min_ev, min_ev],
        "vertex_evidence": [],
    }
    empty_dual_cert = {"cut": 1, "pieces": [empty_dual_piece] * 128}
    with pytest.raises(ValueError, match="decoded memory cap"):
        evaluate_action_batch([(task, [{"kind": "dual", "certificate": empty_dual_cert}])] * 800)

    # Repeated UnitSquareTerm([1]) references allocate only the canonical prefix
    # and account for UnitSquareTermInput storage against the 32 MiB batch cap.
    us_task = UnitSignTask("positive", [1])
    short_term = UnitSquareTerm(1, "one", [1])
    weighted_action = {
        "kind": "weighted",
        "scale": 1,
        "root": [1],
        "offset": 0,
        "terms": [short_term] * 256,
    }
    with pytest.raises(ValueError, match="decoded memory cap"):
        verify_unit_sign_batch([(us_task, weighted_action)] * 2500)


def test_aggregate_batch_action_caps_reject_oversized_batches():
    film_task = generate_film_task(1, "easy")["task"]
    # 17 items * 4096 actions = 69,632 > 65,536 aggregate cap.
    row = [0] * 4096
    with pytest.raises(ValueError):
        evaluate_film_batch([(film_task, row)] * 17)
    # 4th tuple element (removed dead allow_probe arg) is rejected cleanly.
    with pytest.raises(ValueError):
        evaluate_film_batch([(film_task, [0], None, True)])

    action_task = ActionTask.benchmark("forced_jump")
    # 9 items * 256 finish steps = 2,304 > 2,048 aggregate cap.
    step_row = [{"kind": "finish"}] * 256
    with pytest.raises(ValueError):
        evaluate_action_batch([(action_task, step_row)] * 9)


def test_unreduced_rational_gcd_budget_and_structured_refusals():
    task = ActionTask.benchmark("forced_jump")

    # Valid unreduced (num, den) tuples normalize off-GIL and verify identically.
    dual = _forced_jump_exact_dual()
    dual["pieces"][0]["stop"] = (2, 8)  # unreduced 1/4
    dual["pieces"][1]["envelope"] = [(16, 18)]  # unreduced 8/9
    res = verify_dual_arc(task, dual)
    assert res["ok"] is True
    assert res["price"] == Fraction(8, 3)

    # Large unreduced 16,384-bit tuples under a tiny read_words budget fail fast
    # on cumulative rational normalization work cap before running GCD.
    big_num = (1 << 16_380) - 3
    big_den = (1 << 16_380) - 5
    heavy_dual = _forced_jump_zero_dual()
    heavy_dual["pieces"][0]["costate"] = [[(big_num, big_den)], [(big_num, big_den)]]
    tight = WorkBudget(4, 100, 4)
    with pytest.raises(ValueError, match="rational normalization work cap"):
        verify_dual_arc(task, heavy_dual, budget=tight)

    env = ActionEnv(task, budget=tight)
    with pytest.raises(ValueError, match="rational normalization work cap"):
        env.submit_dual(heavy_dual)

    with pytest.raises(ValueError, match="rational normalization work cap"):
        evaluate_action_batch([(task, [{"kind": "dual", "certificate": heavy_dual}], tight)])

    # Structured refusal dict from one-shot verify_dual_arc / verify_primal_path.
    refused_dual = verify_dual_arc(task, _forced_jump_exact_dual(), budget=WorkBudget(1, 1, 1))
    assert refused_dual["ok"] is False
    assert isinstance(refused_dual["refusal"], dict)
    assert refused_dual["refusal"]["kind"] == "budget"

    refused_primal = verify_primal_path(
        task, _forced_jump_exact_primal(), budget=WorkBudget(1, 1, 1)
    )
    assert refused_primal["ok"] is False
    assert isinstance(refused_primal["refusal"], dict)
    assert refused_primal["refusal"]["kind"] == "budget"


def test_weighted_square_term_and_dict_billing_parity():
    task = UnitSignTask("positive", [5, -16, 16])
    term = UnitSquareTerm(1, "one", [-2, 4])
    assert len(term.square) == 33  # zero-padded fixed array on Python getter

    env_obj = UnitSignEnv(task)
    env_dict = UnitSignEnv(task)
    env_dict_padded = UnitSignEnv(task)

    r_obj = env_obj.submit_weighted(scale=1, root=[1], offset=1, terms=[term])
    r_dict = env_dict.submit_weighted(
        scale=1,
        root=[1],
        offset=1,
        terms=[{"multiplier": "one", "weight": 1, "square": [-2, 4]}],
    )
    r_padded = env_dict_padded.submit_weighted(
        scale=1,
        root=[1],
        offset=1,
        terms=[{"multiplier": "one", "weight": 1, "square": term.square}],
    )

    assert r_obj["outcome"] == r_dict["outcome"] == r_padded["outcome"] == "certified"
    assert (
        r_obj["step_usage"].read_words
        == r_dict["step_usage"].read_words
        == r_padded["step_usage"].read_words
    )
    grader = BinaryVerdictGrader(settled_reward=1.0, efficiency_fraction=0.25)
    assert env_obj.grade(grader) == env_dict.grade(grader) == env_dict_padded.grade(grader)

    # Also verify batch parity and default allow_leaf_probe=False behavior.
    batch = verify_unit_sign_batch(
        [
            (
                task,
                {
                    "kind": "weighted",
                    "scale": 1,
                    "root": [1],
                    "offset": 1,
                    "terms": [term],
                },
            ),
            (
                task,
                {
                    "kind": "weighted",
                    "scale": 1,
                    "root": [1],
                    "offset": 1,
                    "terms": [{"multiplier": "one", "weight": 1, "square": term.square}],
                },
            ),
            (task, {"kind": "probe_leaves", "factor": [5, -16, 16]}),
        ]
    )
    assert batch[0]["step_usage"].read_words == batch[1]["step_usage"].read_words
    assert batch[2]["outcome"] == "refused"
    assert batch[2]["refusal"]["kind"] == "probe_disabled"


def test_unknown_discriminators_emit_bounded_error_messages():
    huge = "x" * 100_000
    huge_escaped = "\\" * 50_000
    task = UnitSignTask("positive", [1])

    cases = [
        lambda: UnitSignTask(huge, [1]),
        lambda: generate_unit_sign_task(1, huge),
        lambda: generate_unit_sign_task(1, "easy", family=huge_escaped),
        lambda: generate_action_task(1, huge),
        lambda: generate_film_task(1, huge),
        lambda: ActionTask.benchmark(huge),
        lambda: verify_unit_sign_batch([(task, {"kind": huge})]),
        lambda: evaluate_action_batch([(ActionTask.benchmark("forced_jump"), [{"kind": huge}])]),
    ]
    for fn in cases:
        with pytest.raises(ValueError) as exc_info:
            fn()
        assert len(str(exc_info.value)) < 256
        assert "xxxx" not in str(exc_info.value)

    # A str subclass with a misleading __len__ is rejected before extraction.
    class LyingStr(str):
        def __len__(self) -> int:
            return 1

    lying = LyingStr("x" * 100_000)
    assert len(lying) == 1
    with pytest.raises(TypeError, match="exact str"):
        UnitSignTask(lying, [1])
    with pytest.raises(TypeError, match="exact str"):
        generate_unit_sign_task(1, lying)
    with pytest.raises(TypeError, match="exact str"):
        ActionTask.benchmark(lying)


def test_gil_released_during_batch_verification():
    import threading

    ready = threading.Barrier(2)
    stop = threading.Event()
    in_call = False
    ticks_during_call = 0

    def spinner() -> None:
        nonlocal ticks_during_call
        ready.wait()
        while not stop.is_set():
            if in_call:
                ticks_during_call += 1

    task = ActionTask.benchmark("forced_jump")
    items = [
        (
            task,
            [
                {"kind": "dual", "certificate": _forced_jump_exact_dual()},
                {"kind": "primal", "witness": _forced_jump_exact_primal()},
                {"kind": "finish"},
            ],
        )
    ] * 48

    t = threading.Thread(target=spinner)
    t.start()
    try:
        in_call = True
        ready.wait()
        out = evaluate_action_batch(items, max_workers=4)
    finally:
        in_call = False
        stop.set()
        t.join()

    assert len(out) == 48
    assert all(r["status"] == "settled" and r["gap"] == Fraction(0, 1) for r in out)
    assert ticks_during_call > 0


def _build_crt_schedule(moduli: list[int]) -> list[tuple[int, int]]:
    out = []
    for i, m in enumerate(moduli):
        cof = 1
        for j, other in enumerate(moduli):
            if i != j:
                cof = (cof * (other % m)) % m
        out.append((m, pow(cof, -1, m)))
    return out


def test_split_seed_disjoint_and_strict_validation():
    seen = set()
    for split in ("train", "validation", "test"):
        for domain in ("unit_sign", "action", "film", "residue_sign", "observation"):
            for idx in range(16):
                s = split_seed(split, domain, idx)
                assert s == split_seed(split, domain, idx)
                assert s not in seen
                seen.add(s)

    # Pin exact SplitMix64 bijection outputs including boundary index 2^60 - 1.
    def _ref_split_seed(lane: int, index: int) -> int:
        mask = (1 << 64) - 1
        pre = ((lane << 60) ^ index) & mask
        z = (pre + 0x9E3779B97F4A7C15) & mask
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask
        return (z ^ (z >> 31)) & mask

    assert split_seed("train", "unit_sign", 0) == _ref_split_seed(0, 0)
    assert split_seed("validation", "residue_sign", 42) == _ref_split_seed(8, 42)
    near_cap = (1 << 60) - 1
    assert split_seed("test", "observation", near_cap) == _ref_split_seed(14, near_cap)
    assert split_seed("train", "observation", near_cap) != split_seed("test", "observation", near_cap)

    # Past its lane an index would alias another split: unit_sign 5 * 2^60 is
    # validation index 0, and film 14 * 2^60 is test index 0.
    for domain in ("unit_sign", "action", "film", "residue_sign", "observation"):
        for index in (1 << 60, 5 << 60, 14 << 60, (1 << 64) - 1):
            with pytest.raises(ValueError, match="2\\^60"):
                split_seed("train", domain, index)  # type: ignore[arg-type]
        for index in (-1, 1 << 64):
            with pytest.raises(OverflowError):
                split_seed("train", domain, index)  # type: ignore[arg-type]

    with pytest.raises(ValueError):
        split_seed("dev", "unit_sign", 0)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        split_seed("train", "unknown", 0)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        split_seed("train", "unit_sign", True)  # type: ignore[arg-type]


def test_residue_sign_env_generator_fork_and_batch():
    gen = generate_residue_sign_task(17, "hard")
    task = gen["task"]
    assert isinstance(task, ResidueSignTask)
    assert gen["common_scale"] > (1 << 53)
    assert 24 <= task.term_count <= 48

    # Construct a valid 2-prime 62-bit CRT schedule covering the scaled sum.
    schedule = _build_crt_schedule([4_611_686_018_427_387_847, 4_611_686_018_427_387_817])
    expected_sign = gen["expected_sign"]
    wrong_sign = "negative" if expected_sign != "negative" else "positive"

    env = ResidueSignEnv(task)
    r_wrong = env.submit_schedule(
        claimed_sign=wrong_sign,
        scale=gen["common_scale"],
        schedule=schedule,
    )
    assert r_wrong["outcome"] == "refused"
    assert r_wrong["refusal"]["kind"] == "sign_mismatch"
    assert r_wrong["step_usage"].actions == 1
    assert r_wrong["step_usage"].read_words > 0
    assert env.status == "running"

    branch = env.fork()
    r_ok = branch.submit_schedule(
        claimed_sign=expected_sign,
        scale=gen["common_scale"],
        schedule=schedule,
    )
    assert r_ok["outcome"] == "certified"
    assert r_ok["status"] == "settled"
    assert r_ok["sign"] == expected_sign
    assert branch.grade(BinaryVerdictGrader(settled_reward=1.0, efficiency_fraction=0.2))["reward"] > 0.5
    assert env.status == "running"

    # Single-action budget settles on step 1; trailing step is closed with zero charge.
    one_shot = ResidueSignEnv(task, budget=WorkBudget(500_000, 10_000, 1))
    s1 = one_shot.submit_schedule(
        claimed_sign=expected_sign,
        scale=gen["common_scale"],
        schedule=schedule,
    )
    assert s1["status"] == "settled"
    s2 = one_shot.submit_schedule(
        claimed_sign=expected_sign,
        scale=gen["common_scale"],
        schedule=schedule,
    )
    assert s2["outcome"] == "refused"
    assert s2["refusal"]["kind"] == "episode_closed"
    assert s2["step_usage"].actions == 0
    assert s2["step_usage"].read_words == 0

    # Parallel batch verification.
    batch = verify_residue_sign_batch(
        [
            (
                task,
                {
                    "claimed_sign": expected_sign,
                    "scale": gen["common_scale"],
                    "schedule": schedule,
                },
            ),
            (
                task,
                {
                    "claimed_sign": expected_sign,
                    "scale": "product",
                    "schedule": [],
                },
            ),
        ],
        max_workers=2,
    )
    assert batch[0]["outcome"] == "certified"
    assert batch[1]["outcome"] == "refused"
    assert batch[1]["refusal"]["kind"] == "schedule_size"

    # Repeated large 4096-term task with tiny refused actions hits the 32 MiB
    # cumulative decode/identity cap before worker dispatch.
    large_task = ResidueSignTask([(1, 1)] * 4096, (0, 1))
    tiny_bad = {"claimed_sign": "positive", "scale": 1, "schedule": []}
    with pytest.raises(ValueError, match="decoded memory cap"):
        verify_residue_sign_batch([(large_task, tiny_bad)] * 256)


def test_observation_env_manual_generator_fork_batch_and_decode_caps():
    # Exact 2-state halving chain: P = [[3/4, 1/4], [1/4, 3/4]], pi = [1, 1], r = [1, -1].
    task = ObservationTask(
        transition_denominator=4,
        masses=[1, 1],
        edges=[(0, 0, 3), (0, 1, 1), (1, 0, 1), (1, 1, 3)],
        residual=[1, -1],
        residual_denominator=1,
    )
    assert task.state_count == 2
    assert task.mass_sum == 2

    # Non-zero-mean residual rejected at task construction.
    with pytest.raises(ValueError, match="zero stationary mean"):
        ObservationTask(
            transition_denominator=4,
            masses=[1, 1],
            edges=[(0, 0, 3), (0, 1, 1), (1, 0, 1), (1, 1, 3)],
            residual=[1, 1],
        )

    valid_witness = {
        "witness_scale": 4,
        "primal": [8, -8],
        "dual": [8, -8],
        "entry_time": 2,
        "period": 2,
        "prefix": [4, -4, 2, -2, 1, -1],
        "trajectories": [4, -4, 2, -2, 1, -1, 0, 0, 0, 0, 0, 0],
        "heights": [4, 4],
        "coefficient_denominator": 4,
        "entry_weights": [1, 3],
        "block_weights": [1, 3, 0, 4],
    }

    env = ObservationEnv(task)
    bad = dict(valid_witness, primal=[9, -8])
    r_bad = env.submit_certificate(**bad)
    assert r_bad["outcome"] == "refused"
    assert r_bad["refusal"] == {"kind": "primal", "state": 0}
    assert r_bad["step_usage"].actions == 1

    branch = env.fork()
    r_ok = branch.submit_certificate(**valid_witness)
    assert r_ok["outcome"] == "certified"
    assert r_ok["status"] == "settled"
    assert r_ok["variance_rate_parts"] == (96, 2, 4)
    assert branch.grade()["reward"] == 1.0
    assert env.status == "running"

    # Procedural generator produces valid reversible (Easy/Medium) and non-reversible (Hard) tasks.
    gen_hard = generate_observation_task(3, "hard")
    assert isinstance(gen_hard["task"], ObservationTask)
    assert gen_hard["reversible"] is False

    # Parallel batch verification.
    batch = verify_observation_batch(
        [(task, valid_witness), (task, bad)],
        max_workers=2,
    )
    assert batch[0]["outcome"] == "certified"
    assert batch[1]["outcome"] == "refused"
    assert batch[1]["refusal"]["kind"] == "primal"

    # Repeated-reference oversized witness batch hits the 32 MiB decode cap cleanly.
    big_wit = dict(valid_witness, trajectories=[0] * 100_000)
    with pytest.raises(ValueError, match="decoded memory cap"):
        verify_observation_batch([(task, big_wit)] * 32)

    # Repeated large 64-state / 4096-edge task with tiny refused witnesses hits
    # the 32 MiB cumulative decode/identity cap before worker dispatch.
    n_big = 64
    big_edges = [(s, t, 1) for s in range(n_big) for t in range(n_big)]
    big_residual = [1 if i % 2 == 0 else -1 for i in range(n_big)]
    big_obs_task = ObservationTask(
        transition_denominator=n_big,
        masses=[1] * n_big,
        edges=big_edges,
        residual=big_residual,
    )
    tiny_obs_wit = {
        "witness_scale": 1,
        "primal": [],
        "dual": [],
        "entry_time": 0,
        "period": 0,
        "prefix": [],
        "trajectories": [],
        "heights": [],
        "coefficient_denominator": 1,
        "entry_weights": [],
        "block_weights": [],
    }
    with pytest.raises(ValueError, match="decoded memory cap"):
        verify_observation_batch([(big_obs_task, tiny_obs_wit)] * 128)


def test_barrier_env_generator_fork_batch_and_trust_boundaries():
    # Verify split_seed supports 'barrier', enforces index < 2^58, and stays disjoint from legacy domains.
    seen = set()
    for sp in ("train", "validation", "test"):
        for dom in ("unit_sign", "action", "film", "residue_sign", "observation", "barrier"):
            for idx in (0, 1, 7):
                s = split_seed(sp, dom, idx)
                assert s not in seen
                seen.add(s)
    last_valid_barrier = split_seed("train", "barrier", (1 << 58) - 1)
    assert last_valid_barrier != split_seed("validation", "barrier", 0)
    with pytest.raises(ValueError, match="2\\^58"):
        split_seed("train", "barrier", 1 << 58)

    # Find CurvedImproving and SaturatedZeroRelease easy tasks via procedural generator.
    gen_curved = None
    gen_zero = None
    for idx in range(32):
        cand = generate_barrier_task(split_seed("train", "barrier", idx), "easy")
        if cand["family"] == "curved_improving" and gen_curved is None:
            gen_curved = cand
        if cand["family"] == "saturated_zero_release" and gen_zero is None:
            gen_zero = cand
    assert gen_curved is not None and gen_zero is not None
    task = gen_curved["task"]
    assert isinstance(task, BarrierTask)
    assert gen_curved["reference_width"] < task.fallback_width
    ref_pair = gen_curved["reference_pair"]

    # Interactive BarrierEnv: finish before verify refused, fork isolated, submit_pair improves width.
    grader = BarrierWidthGrader(verify_reward=0.25, tightening_bonus=0.75, efficiency_fraction=0.1)
    env = BarrierEnv(task)
    assert env.status == "running"
    assert env.grade(grader)["certified"] is False
    assert env.grade(grader)["reward"] == 0.0

    r_fin = env.finish()
    assert r_fin["outcome"] == "refused"
    assert r_fin["refusal"]["kind"] == "no_certified_interval"

    branch = env.fork()
    r_ok = branch.submit_pair(ref_pair["upper_deficit"], ref_pair["lower_deficit"])
    assert r_ok["outcome"] == "certified"
    assert r_ok["certified"]["kind"] == "pair_verified"
    assert r_ok["certified"]["best"]["task_id_hex"] == task.task_id_hex
    assert branch.best_width == gen_curved["reference_width"]
    g_branch = branch.grade(grader)
    assert g_branch["certified"] is True
    assert g_branch["tightening"] > 0.0
    assert g_branch["reward"] > 0.25
    assert env.best_width is None

    r_done = branch.finish()
    assert r_done["outcome"] == "certified"
    assert r_done["status"] == "settled"
    assert r_done["certified"]["best"]["task_id_hex"] == task.task_id_hex

    # Bit-for-bit parity between interactive BarrierEnv and evaluate_barrier_batch on identical history
    # `[finish (refused), submit_pair (certified), finish (settled)]`, confirming last_refusal clears on success.
    same_steps = [
        {"kind": "finish"},
        {
            "kind": "submit_pair",
            "upper_deficit": ref_pair["upper_deficit"],
            "lower_deficit": ref_pair["lower_deficit"],
        },
        {"kind": "finish"},
    ]
    zero_task = gen_zero["task"]
    zero_pair = gen_zero["reference_pair"]
    batch = evaluate_barrier_batch(
        [
            (task, same_steps),
            (
                zero_task,
                [
                    {
                        "kind": "submit_pair",
                        "upper_deficit": zero_pair["upper_deficit"],
                        "lower_deficit": zero_pair["lower_deficit"],
                    },
                    {"kind": "finish"},  # Auto-settled on step 0; must stop without episode_closed refusal!
                ],
            ),
            (task, [{"kind": "finish"}]),
        ],
        max_workers=2,
        grader=grader,
    )
    assert len(batch) == 3
    g_interactive = branch.grade(grader)
    assert batch[0]["status"] == branch.status == "settled"
    assert batch[0]["reward"] == g_interactive["reward"]
    assert batch[0]["work_penalty"] == g_interactive["work_penalty"]
    assert batch[0]["tightening"] == g_interactive["tightening"]
    assert batch[0]["total_usage"].read_words == branch.usage.read_words
    assert batch[0]["total_usage"].rounds == branch.usage.rounds
    assert batch[0]["total_usage"].actions == branch.usage.actions
    assert batch[0]["last_refusal"] is None  # Cleared after later certification!

    # Auto-settled saturated task stops at terminal status with zero trailing refusal.
    assert batch[1]["status"] == "settled"
    assert batch[1]["certified"] is True
    assert batch[1]["tightening"] == 1.0
    assert len(batch[1]["verdicts"]) == 1
    assert batch[1]["last_refusal"] is None

    assert batch[2]["certified"] is False
    assert batch[2]["reward"] == 0.0
    assert batch[2]["last_refusal"]["kind"] == "no_certified_interval"

    # Repeated-reference 64-shell BarrierTask shares Arc storage (no Problem/Segment deep clone)
    # and still enforces the cumulative 32 MiB decode/identity budget.
    shells64 = []
    for k in range(1, 65):
        shells64.append({"outer_radius": Fraction(64 + k, 64), "amount": 0})
    big_barrier_task = BarrierTask(
        parameters={
            "epsilon": Fraction(1, 5),
            "kappa": 1,
            "outer_radius": Fraction(2, 1),
            "minimum_radius": Fraction(1, 2),
            "boundary": "closed",
        },
        observations=shells64,
        horizon=Fraction(1, 4),
    )
    # Small repeated batch runs cleanly and fast via Arc sharing.
    shared_res = evaluate_barrier_batch([(big_barrier_task, [])] * 64, max_workers=2)
    assert len(shared_res) == 64 and all(r["status"] == "running" for r in shared_res)
    # Huge repeated batch exceeds the 32 MiB cumulative decode/identity cap cleanly.
    with pytest.raises(ValueError, match="decoded memory cap"):
        evaluate_barrier_batch([(big_barrier_task, [])] * 4096)

    # Manual BarrierTask construction + strict bool/float rejection.
    manual = BarrierTask(
        parameters={
            "epsilon": Fraction(1, 5),
            "kappa": 1,
            "outer_radius": "5/4",
            "minimum_radius": (1, 2),
            "boundary": "closed",
        },
        observations=[{"outer_radius": Fraction(5, 4), "amount": 0}],
        horizon=Fraction(1, 4),
        target_width=Fraction(1, 2),
    )
    assert manual.horizon == Fraction(1, 4)
    assert manual.target_width == Fraction(1, 2)
    assert manual.to_dict()["task_id_hex"] == manual.task_id_hex

    with pytest.raises(TypeError):
        BarrierTask(
            parameters={
                "epsilon": True,  # bool rejected!
                "kappa": 1,
                "outer_radius": Fraction(5, 4),
                "minimum_radius": Fraction(1, 2),
                "boundary": "closed",
            },
            observations=[{"outer_radius": Fraction(5, 4), "amount": 0}],
            horizon=Fraction(1, 4),
        )
    with pytest.raises(ValueError):
        BarrierWidthGrader(verify_reward=0.0)
    with pytest.raises(ValueError):
        BarrierWidthGrader(efficiency_fraction=0.5)

    # Metered startup probe: disabled by default, succeeds with cancel() when enabled,
    # and the probed pair certifies when submitted.
    startup_task = BarrierTask(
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
    disabled_env = BarrierEnv(startup_task)
    r_dis = disabled_env.propose_startup(Fraction(1, 8), [Fraction(1, 8192)])
    assert r_dis["outcome"] == "refused"
    assert r_dis["refusal"]["kind"] == "startup_probe_disabled"

    probe_env = BarrierEnv(startup_task, allow_startup_probe=True)
    r_pr = probe_env.propose_startup(Fraction(1, 8), [Fraction(1, 8192)])
    assert r_pr["outcome"] == "inconclusive"
    assert r_pr["probe"]["kind"] == "startup_pair"
    assert r_pr["step_usage"].read_words > 0
    assert probe_env.counters.cancelled == 1 and probe_env.counters.committed == 0
    r_cert = probe_env.submit_pair(
        r_pr["probe"]["upper_deficit"], r_pr["probe"]["lower_deficit"]
    )
    assert r_cert["outcome"] == "certified"

    # Batch startup probe with allow_startup_probe=True vs False.
    b_probe = evaluate_barrier_batch(
        [
            (
                startup_task,
                [
                    {
                        "kind": "propose_startup",
                        "smoothing": Fraction(1, 8),
                        "durations": [Fraction(1, 8192)],
                    }
                ],
            )
        ],
        allow_startup_probe=True,
    )
    assert b_probe[0]["verdicts"][0]["outcome"] == "inconclusive"
    assert b_probe[0]["verdicts"][0]["probe"]["kind"] == "startup_pair"
    assert b_probe[0]["counters"].cancelled == 1

    # Repeated 32-slab batch probes hit the 32 MiB cumulative decode/output cap before execution.
    heavy_probe = {
        "kind": "propose_startup",
        "smoothing": Fraction(1, 8),
        "durations": [Fraction(1, 8192 * 32)] * 32,
    }
    with pytest.raises(ValueError, match="decoded memory cap"):
        evaluate_barrier_batch([(startup_task, [heavy_probe])] * 40, allow_startup_probe=True)


@pytest.mark.parametrize(
    ("domain", "generate", "reference"),
    [
        ("unit_sign", navier.generate_unit_sign_task, navier.reference_unit_sign_action),
        ("action", navier.generate_action_task, navier.reference_action_steps),
        ("observation", navier.generate_observation_task, navier.reference_observation_action),
    ],
)
def test_reference_solutions_settle_their_task_in_one_reply(domain: str, generate, reference):
    from navier.rlvr import ALL_DIFFICULTIES, apply_parsed_action, generate_task_spec, make_env, parse_action

    for difficulty in ALL_DIFFICULTIES:
        for index in range(3):
            spec = generate_task_spec(domain, "test", difficulty, index)
            env = make_env(spec)
            reply = json.dumps(reference(spec.seed, difficulty), default=str)
            apply_parsed_action(domain, env, parse_action(domain, reply))
            assert env.status == "settled", (difficulty, index)
    # Omitting the difficulty means the same to both.
    task_id = generate(spec.seed)["task"].task_id_hex
    same = [level for level in ALL_DIFFICULTIES if generate(spec.seed, level)["task"].task_id_hex == task_id]
    assert reference(spec.seed) in [reference(spec.seed, level) for level in same]
    with pytest.raises(ValueError):
        reference(spec.seed, "impossible")
