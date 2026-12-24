"""End-to-end tests for the `navier.rlvr` training, codec, curriculum, GRPO, and search toolkit."""

from collections.abc import Callable
from fractions import Fraction
import json
import math

from cost_growth import assert_cost_ratio_below
import pytest

from navier import (
    ActionEnv,
    ActionGapGrader,
    ActionTask,
    BinaryVerdictGrader,
    FilmEnv,
    ObservationEnv,
    ObservationTask,
    ResidueSignEnv,
    ResidueSignTask,
    UnitSignEnv,
    UnitSignTask,
    WorkBudget,
    evaluate_action_batch,
    generate_film_task,
    generate_residue_sign_task,
)
from navier._native import UNIT_SIGN_MAX_LEAVES
from navier.rlvr import (
    ALL_DOMAINS,
    MAX_INJECTIVE_SPLIT_INDEX,
    ActionParseError,
    CurriculumSampler,
    ForkingRolloutTree,
    TaskSpec,
    compute_group_advantages,
    format_step_feedback,
    generate_task_spec,
    grade_binary_outcome,
    parse_action,
    parse_exact_json,
    render_task_prompt,
    score_group_rollouts,
)


def _forced_jump_steps_json() -> str:
    z = {"kind": "subdivision", "scale": 1, "root": [], "factor": [1], "leaves": [[0, 0]]}
    pos = {"kind": "subdivision", "scale": 1, "root": [1], "factor": [1], "leaves": [[0, 0]]}
    ev_u = {
        "kind": "subdivision",
        "scale": 1,
        "left_order": 1,
        "right_order": 0,
        "root": [1],
        "factor": [1],
        "leaves": [[0, 0]],
    }
    ev_1_minus_u = {
        "kind": "subdivision",
        "scale": 1,
        "left_order": 0,
        "right_order": 1,
        "root": [1],
        "factor": [1],
        "leaves": [[0, 0]],
    }
    ev_1_plus_u = {
        "kind": "subdivision",
        "scale": 1,
        "root": [1],
        "factor": [1, 1],
        "leaves": [[0, 0]],
    }
    steps = [
        {
            "kind": "dual",
            "certificate": {
                "cut": 1,
                "pieces": [
                    {
                        "stop": "1/4",
                        "costate": [[4], [4]],
                        "tests": [[[2], [2]]],
                        "envelope": [8],
                        "rate_evidence": [z, z],
                        "vertex_evidence": [z, z, z],
                    },
                    {
                        "stop": 1,
                        "costate": [["4/3"], ["4/3"]],
                        "tests": [[["2/3"], ["2/3"]]],
                        "envelope": ["8/9"],
                        "rate_evidence": [z, z],
                        "vertex_evidence": [z, z, z, z],
                    },
                ],
            },
        },
        {
            "kind": "primal",
            "witness": {
                "cut": 1,
                "pieces": [
                    {
                        "stop": [1, 4],
                        "path": [[0, "1/2"], [0, "1/2"]],
                        "term_upper": [["1/2"]],
                        "rate_evidence": [pos, pos],
                        "hull_evidence": [ev_u, ev_1_minus_u, ev_u],
                        "mass_pos_evidence": [pos],
                        "upper_evidence": [z],
                    },
                    {
                        "stop": 1,
                        "path": [["1/2", "1/2"], ["1/2", "1/2"]],
                        "term_upper": [["1/2"]],
                        "rate_evidence": [pos, pos],
                        "hull_evidence": [ev_1_plus_u, ev_1_minus_u, ev_1_minus_u, ev_1_plus_u],
                        "mass_pos_evidence": [pos],
                        "upper_evidence": [z],
                    },
                ],
            },
        },
        {"kind": "finish"},
    ]
    return "Reasoning step...\n```json\n" + json.dumps(steps) + "\n```"


def _crt_schedule(moduli: list[int]) -> list[list[int]]:
    out = []
    for i, m in enumerate(moduli):
        cof = 1
        for j, other in enumerate(moduli):
            if i != j:
                cof = (cof * (other % m)) % m
        out.append([m, pow(cof, -1, m)])
    return out


def test_exact_json_codec_trust_boundaries_and_extraction():
    # Rejects floats, NaN/Infinity, bool-for-int, deep nesting, oversized strings, and int overflow.
    with pytest.raises(ActionParseError) as e_float:
        parse_exact_json('{"x": 1.5}')
    assert e_float.value.code == "float_forbidden"

    with pytest.raises(ActionParseError) as e_nan:
        parse_exact_json('{"x": NaN}')
    assert e_nan.value.code == "invalid_constant"

    with pytest.raises(ActionParseError) as e_big:
        parse_exact_json("x" * 1_100_000)
    assert e_big.value.code == "oversized"

    with pytest.raises(ActionParseError) as e_depth:
        parse_exact_json("[" * 50 + "]" * 50)
    assert e_depth.value.code == "max_depth"

    with pytest.raises(ActionParseError) as e_digits:
        parse_exact_json('{"n": ' + "9" * 5000 + "}")
    assert e_digits.value.code == "int_too_large"

    with pytest.raises(ActionParseError) as e_bool:
        parse_action("film", {"wind_drifts": [True]})
    assert e_bool.value.code == "invalid_field"

    with pytest.raises(ActionParseError) as e_range:
        parse_action("film", {"wind_drifts": [10**20]})
    assert e_range.value.code == "out_of_range"

    # Extracts the last fenced JSON block after reasoning prose.
    completion = (
        "Draft:\n```json\n{\"kind\": \"wrong\"}\n```\n"
        "Final answer:\n```json\n{\"kind\": \"point_refutation\", \"numerator\": 2, \"denominator\": 3}\n```"
    )
    parsed = parse_action("unit_sign", completion)
    assert parsed == {"kind": "point_refutation", "numerator": 2, "denominator": 3}


def test_codec_admits_every_leaf_cover_the_kernel_admits():
    def cover(n: int) -> dict[str, object]:
        # Split the first cells of the finest uniform cover with at most `n` leaves.
        depth = n.bit_length() - 1
        split = n - (1 << depth)
        leaves = [(depth + 1, i) for i in range(2 * split)]
        leaves += [(depth, i) for i in range(split, 1 << depth)]
        assert len(leaves) == n
        return {"kind": "subdivision", "scale": 1, "left_order": 0, "right_order": 0,
                "root": [1], "factor": [1, 1], "leaves": leaves}

    for n in (1025, UNIT_SIGN_MAX_LEAVES):
        proof = parse_action("unit_sign", json.dumps(cover(n)))
        assert proof.pop("kind") == "subdivision"
        assert UnitSignEnv(UnitSignTask("positive", [1, 1])).submit_subdivision(**proof)["outcome"] == "certified"
        parse_action("unit_sign", {"kind": "probe_leaves", "factor": [1, 1], "max_leaves": n})
    with pytest.raises(ActionParseError):
        parse_action("unit_sign", json.dumps(cover(UNIT_SIGN_MAX_LEAVES + 1)))


def test_curriculum_sampler_disjoint_splits_prompts_and_feedback():
    train = CurriculumSampler("train", domains=ALL_DOMAINS, difficulties=("easy", "medium", "hard"))
    train_batch = train.sample_batch(30)
    assert len(train_batch) == 30
    assert {s.domain for s in train_batch} == set(ALL_DOMAINS)
    assert len({s.task_id_hex for s in train_batch}) == 30

    # Validation and test splits exclude all train task IDs for strict zero-overlap curation.
    val = CurriculumSampler("validation", exclude_task_ids=train.seen_task_ids)
    val_batch = val.sample_batch(20)
    test = CurriculumSampler("test", exclude_task_ids=train.seen_task_ids | val.seen_task_ids)
    test_batch = test.sample_batch(20)

    train_ids = {s.task_id_hex for s in train_batch}
    val_ids = {s.task_id_hex for s in val_batch}
    test_ids = {s.task_id_hex for s in test_batch}
    assert train_ids.isdisjoint(val_ids)
    assert train_ids.isdisjoint(test_ids)
    assert val_ids.isdisjoint(test_ids)

    # Prompt rendering works across all 5 domains deterministically.
    for domain in ALL_DOMAINS:
        spec = generate_task_spec(domain, "train", "easy", 0)
        prompt = render_task_prompt(domain, spec.task)
        assert f"Domain: {domain}" in prompt
        assert prompt == render_task_prompt(domain, spec.task)

    # Feedback formatter surfaces pinpoint refusal details cleanly.
    env = UnitSignEnv(UnitSignTask("positive", [5, -16, 16]))
    step = env.submit_subdivision(scale=1, root=[1], factor=[5, -16, 16], leaves=[(0, 0)])
    fb = format_step_feedback("unit_sign", step)
    assert "outcome=refused" in fb and "leaf_sign" in fb


def test_grader_bit_for_bit_parity_with_native_rust():
    bin_grader = BinaryVerdictGrader(settled_reward=2.5, efficiency_fraction=0.35)
    budget = WorkBudget(200_000, 10_000, 16)

    us_task = UnitSignTask("positive", [5, -16, 16])
    us_env = UnitSignEnv(us_task, budget=budget)
    us_env.submit_weighted(
        scale=1,
        root=[1],
        offset=1,
        terms=[{"multiplier": "one", "weight": 1, "square": [-2, 4]}],
    )
    native_g = us_env.grade(bin_grader)
    py_r, py_p = grade_binary_outcome(True, us_env.usage, budget, bin_grader)
    assert py_r == native_g["reward"]
    assert py_p == native_g["work_penalty"]

    # Action batch native grading matches interactive ActionEnv.grade identically
    # on a settled nonzero-reward bracket.
    act_budget = WorkBudget(2_000_000_000, 100_000, 16)
    act_task = ActionTask.benchmark("forced_jump", target_gap=0)
    act_grader = ActionGapGrader(bracket_reward=0.35, gap_bonus=0.65, gap_scale=2.0, efficiency_fraction=0.15)
    steps = parse_action("action", _forced_jump_steps_json())
    act_env = ActionEnv(act_task, budget=act_budget)
    act_env.submit_dual(steps[0]["certificate"])
    act_env.submit_primal(steps[1]["witness"])
    interactive_g = act_env.grade(act_grader)
    assert interactive_g["has_bracket"] is True
    assert interactive_g["reward"] > 0.8
    batch_g = evaluate_action_batch([(act_task, steps, act_budget)], grader=act_grader)[0]["grade"]
    assert batch_g == interactive_g


def test_heterogeneous_5_domain_grpo_rloo_and_dr_grpo_scoring():
    # 1. unit_sign task
    us_task = UnitSignTask("positive", [5, -16, 16])
    us_spec = TaskSpec("unit_sign", "train", "easy", 0, 1, us_task.task_id_hex, us_task, {})
    us_good = json.dumps(
        {
            "kind": "weighted",
            "scale": 1,
            "root": [1],
            "offset": 1,
            "terms": [{"multiplier": "one", "weight": 1, "square": [-2, 4]}],
        }
    )
    us_bad = json.dumps(
        {"kind": "subdivision", "scale": 1, "root": [1], "factor": [5, -16, 16], "leaves": [[0, 0]]}
    )
    us_malformed = "Here is my guess: 1.25 (not json)"

    # 2. action task
    act_task = ActionTask.benchmark("forced_jump", target_gap=0)
    act_spec = TaskSpec("action", "train", "medium", 0, 2, act_task.task_id_hex, act_task, {})
    act_good = _forced_jump_steps_json()
    act_bad = json.dumps([{"kind": "finish"}])

    # 3. film task
    film_gen = generate_film_task(7, "easy")
    film_task = film_gen["task"]
    film_spec = TaskSpec("film", "train", "easy", 0, 7, film_task.task_id_hex, film_task, {})
    film_good = json.dumps({"wind_drifts": [film_gen["reference_wind_drift"]] * film_task.horizon_ticks})
    film_bad = json.dumps({"wind_drifts": [film_gen["reference_wind_drift"]] * (film_task.horizon_ticks - 1)})
    film_overflow = json.dumps({"wind_drifts": [10**25]})

    # 4. residue_sign task
    rs_gen = generate_residue_sign_task(11, "medium")
    rs_task = rs_gen["task"]
    rs_spec = TaskSpec("residue_sign", "train", "medium", 0, 11, rs_task.task_id_hex, rs_task, {})
    rs_sched = _crt_schedule([4_611_686_018_427_387_847, 4_611_686_018_427_387_817])
    rs_good = json.dumps(
        {"claimed_sign": rs_gen["expected_sign"], "scale": rs_gen["common_scale"], "schedule": rs_sched}
    )
    rs_wrong = json.dumps(
        {
            "claimed_sign": "negative" if rs_gen["expected_sign"] != "negative" else "positive",
            "scale": rs_gen["common_scale"],
            "schedule": rs_sched,
        }
    )

    # 5. observation task
    obs_task = ObservationTask(
        transition_denominator=4,
        masses=[1, 1],
        edges=[(0, 0, 3), (0, 1, 1), (1, 0, 1), (1, 1, 3)],
        residual=[1, -1],
    )
    obs_spec = TaskSpec("observation", "train", "easy", 0, 1, obs_task.task_id_hex, obs_task, {})
    obs_good = json.dumps(
        {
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
    )
    obs_bad = json.dumps(
        {
            "witness_scale": 4,
            "primal": [9, -8],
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
    )

    groups = [
        (us_spec, [us_good, us_bad, us_malformed]),
        (act_spec, [act_good, act_bad]),
        (film_spec, [film_good, film_bad, film_overflow]),
        (rs_spec, [rs_good, rs_wrong]),
        (obs_spec, [obs_good, obs_bad]),
    ]

    grpo = score_group_rollouts(
        groups,
        grader=BinaryVerdictGrader(settled_reward=1.0, efficiency_fraction=0.1),
        action_grader=ActionGapGrader(bracket_reward=0.4, gap_bonus=0.6, gap_scale=1.0, efficiency_fraction=0.1),
        advantage_mode="grpo",
        max_workers=4,
    )
    assert len(grpo) == 5
    # Every domain had exactly 1 winning candidate with positive advantage and losing candidates with negative advantage.
    for g in grpo:
        assert g.candidates[0].settled is True
        assert g.candidates[0].reward > 0.5
        assert g.candidates[0].advantage > 0.0
        assert all(c.advantage < 0.0 for c in g.candidates[1:])
        assert math.isclose(sum(c.advantage for c in g.candidates), 0.0, abs_tol=1e-12)

    assert grpo[0].candidates[2].parse_error == "no_json_block"
    assert grpo[2].candidates[1].parse_error == "film_horizon_mismatch"
    assert grpo[2].candidates[2].parse_error == "out_of_range"
    assert grpo[3].refusal_counts == {"sign_mismatch": 1}
    assert grpo[4].refusal_counts == {"primal": 1}

    # Verify RLOO, Dr. GRPO, constant nonzero rewards, and extreme finite rewards.
    rloo_adv, _, _ = compute_group_advantages([1.0, 0.0, 0.0], mode="rloo")
    assert math.isclose(rloo_adv[0], 1.0) and math.isclose(rloo_adv[1], -0.5)
    dr_adv, _, _ = compute_group_advantages([1.0, 0.0], mode="dr_grpo")
    assert dr_adv == [0.5, -0.5]
    for mode in ("grpo", "rloo", "dr_grpo"):
        const_adv, mean_c, std_c = compute_group_advantages([0.1, 0.1, 0.1], mode=mode)
        assert const_adv == [0.0, 0.0, 0.0]
        assert mean_c == 0.1 and std_c == 0.0
        ext_adv, ext_mean, ext_std = compute_group_advantages([1e200, 0.0], mode=mode)
        assert all(math.isfinite(x) for x in ext_adv)
        assert math.isfinite(ext_mean) and math.isfinite(ext_std)
        wide_adv, _, _ = compute_group_advantages([-1e300, 1e300], mode=mode)
        assert all(math.isfinite(x) for x in wide_adv)


def test_forking_rollout_tree_search():
    task = UnitSignTask("positive", [5, -16, 16])
    tree = ForkingRolloutTree(
        UnitSignEnv(task),
        grader=BinaryVerdictGrader(settled_reward=1.0, efficiency_fraction=0.2),
    )
    # Branch 1: naive single leaf (refused, reward 0).
    n1 = tree.expand(
        0,
        lambda e: e.submit_subdivision(scale=1, root=[1], factor=[5, -16, 16], leaves=[(0, 0)]),
    )
    assert n1.reward == 0.0

    # Mutating a returned node's env snapshot never corrupts tree's canonical state.
    n1.env.submit_weighted(
        scale=1,
        root=[1],
        offset=1,
        terms=[{"multiplier": "one", "weight": 1, "square": [-2, 4]}],
    )
    assert n1.env.status == "settled"
    assert tree.fork_env(n1.node_id).status == "running"

    # Branch 2 from root (unaffected by n1's refusal): probe leaves then certify.
    n2 = tree.expand(0, lambda e: e.probe_leaves([5, -16, 16], max_depth=10, max_leaves=64))
    assert n2.last_step is not None
    leaves = n2.last_step["probe_leaves"]
    n3 = tree.expand(
        n2.node_id,
        lambda e: e.submit_subdivision(scale=1, root=[1], factor=[5, -16, 16], leaves=leaves),
    )
    assert n3.status == "settled" and n3.reward > 0.5
    assert tree.best_node().node_id == n3.node_id
    assert [n.node_id for n in tree.lineage(n3.node_id)] == [0, n2.node_id, n3.node_id]
    # Verify root env remained untouched (zero attempts on root copy).
    assert tree.node(0).env.counters.attempted == 0

    # Reentrant callback cannot bypass max_nodes=2.
    bounded = ForkingRolloutTree(UnitSignEnv(task), max_nodes=2)
    inner_failed = False

    def reentrant_step(env: UnitSignEnv) -> dict:
        nonlocal inner_failed
        try:
            bounded.expand(
                0,
                lambda e2: e2.submit_subdivision(
                    scale=1, root=[1], factor=[5, -16, 16], leaves=[(0, 0)]
                ),
            )
        except ValueError:
            inner_failed = True
        return env.submit_subdivision(scale=1, root=[1], factor=[5, -16, 16], leaves=[(0, 0)])

    child = bounded.expand(0, reentrant_step)
    assert inner_failed is True
    assert len(bounded.nodes) == 2
    assert child.node_id == 1


def _assert_scan_is_linear(make_text: Callable[[int], str], size: int) -> None:
    """Rejecting 8 times the text must cost about 8 times as much, not 64."""

    def reject(text: str) -> None:
        try:
            parse_exact_json(text)
        except ActionParseError as error:
            assert error.code == "no_json_block"
        else:
            raise AssertionError("the text holds no JSON block")

    small, large = make_text(size), make_text(8 * size)
    assert_cost_ratio_below(24, lambda: reject(small), lambda: reject(large))


def test_round1_security_and_contract_regressions():
    # 1. An adversarial unterminated fence full of newlines is scanned in linear time.
    _assert_scan_is_linear(lambda n: "```json" + "\n" * n + "x", 100_000)

    # 2. Repeated-reference dict amplification fails fast under Python _NormBudget.
    dict_term = {"multiplier": "one", "weight": 1, "square": [1, 2, 3]}
    weighted_ev = {
        "kind": "weighted",
        "scale": 1,
        "root": [1],
        "offset": 1,
        "terms": [dict_term] * 256,
    }
    piece = {
        "stop": 1,
        "path": [[0], [0]],
        "term_upper": [[0]],
        "rate_evidence": [weighted_ev, weighted_ev],
        "hull_evidence": [weighted_ev] * 256,
        "mass_pos_evidence": [weighted_ev],
        "upper_evidence": [weighted_ev],
    }
    huge_action = [{"kind": "primal", "witness": {"cut": 1, "pieces": [piece] * 128}}]
    with pytest.raises(ActionParseError) as e_amp:
        parse_action("action", huge_action)
    assert e_amp.value.code == "oversized_payload"

    # 3. 4301-digit integer and unpaired UTF-8 surrogate isolate cleanly in score_group_rollouts.
    us_task = UnitSignTask("positive", [1])
    us_spec = TaskSpec("unit_sign", "train", "easy", 0, 1, us_task.task_id_hex, us_task, {})
    valid_us = json.dumps(
        {"kind": "subdivision", "scale": 1, "root": [1], "factor": [1], "leaves": [[0, 0]]}
    )
    big_digits = '{"kind": "point_refutation", "numerator": ' + "9" * 4301 + ', "denominator": 1}'
    surrogate = '{"kind": "point_refutation", "x": "\ud800"}'
    res_iso = score_group_rollouts([(us_spec, [valid_us, big_digits, surrogate])])
    assert res_iso[0].candidates[0].settled is True
    assert res_iso[0].candidates[1].parse_error == "int_too_large"
    assert res_iso[0].candidates[2].parse_error == "invalid_utf8"

    # 4. Primal evidence 64-entry cap for mass_pos_evidence and upper_evidence.
    z = {"kind": "subdivision", "scale": 1, "root": [], "factor": [1], "leaves": [[0, 0]]}
    bad_primal_65 = [
        {
            "kind": "primal",
            "witness": {
                "cut": 1,
                "pieces": [
                    {
                        "stop": 1,
                        "path": [[0], [0]],
                        "term_upper": [[0]],
                        "rate_evidence": [z, z],
                        "hull_evidence": [z],
                        "mass_pos_evidence": [z] * 65,
                        "upper_evidence": [z],
                    }
                ],
            },
        }
    ]
    act_task = ActionTask.benchmark("forced_jump", target_gap=0)
    act_spec = TaskSpec("action", "train", "medium", 0, 1, act_task.task_id_hex, act_task, {})
    res_65 = score_group_rollouts([(act_spec, [_forced_jump_steps_json(), bad_primal_65])])
    assert res_65[0].candidates[0].settled is True
    assert res_65[0].candidates[1].parse_error == "oversized_field"

    # 5. Action settled vs has_bracket: running and truncated brackets are NOT counted as settled.
    steps_full = parse_action("action", _forced_jump_steps_json())
    zero_dual = {
        "kind": "dual",
        "certificate": {
            "cut": 1,
            "pieces": [
                {
                    "stop": "1/4",
                    "costate": [[0], [0]],
                    "tests": [[[0], [0]]],
                    "envelope": [0],
                    "rate_evidence": [z, z],
                    "vertex_evidence": [z, z, z],
                },
                {
                    "stop": 1,
                    "costate": [[0], [0]],
                    "tests": [[[0], [0]]],
                    "envelope": [0],
                    "rate_evidence": [z, z],
                    "vertex_evidence": [z, z, z, z],
                },
            ],
        },
    }
    running_bracket = [zero_dual, steps_full[1]]  # gap 8/3 > target 0, no finish -> status=running
    res_br = score_group_rollouts(
        [(act_spec, [_forced_jump_steps_json(), running_bracket])],
        budget=WorkBudget(2_000_000_000, 100_000, 3),
    )
    assert res_br[0].candidates[0].settled is True and res_br[0].candidates[0].has_bracket is True
    assert res_br[0].candidates[1].settled is False and res_br[0].candidates[1].has_bracket is True
    assert res_br[0].candidates[1].reward > 0.2
    assert res_br[0].pass_rate == 0.5  # Only the truly settled episode counts in pass_rate.

    # Truncated episode with a partial bracket (max_actions=2 exhausted without settling).
    res_trunc = score_group_rollouts(
        [(act_spec, [running_bracket])],
        budget=WorkBudget(2_000_000_000, 100_000, 2),
    )
    assert res_trunc[0].candidates[0].outcome == "truncated"
    assert res_trunc[0].candidates[0].settled is False
    assert res_trunc[0].candidates[0].has_bracket is True
    assert res_trunc[0].pass_rate == 0.0

    # 6. Native 32 MiB chunking handles 256 large residue tasks and 32 oversized observation witnesses.
    large_rs = ResidueSignTask([(1, 1)] * 4096, (0, 1))
    large_rs_spec = TaskSpec("residue_sign", "train", "hard", 0, 1, large_rs.task_id_hex, large_rs, {})
    tiny_rs_act = {"claimed_sign": "positive", "scale": 1, "schedule": []}
    rs_chunked = score_group_rollouts([(large_rs_spec, [tiny_rs_act] * 256)])
    assert len(rs_chunked[0].candidates) == 256
    assert all(c.refusal_kind == "schedule_size" for c in rs_chunked[0].candidates)

    obs_task = ObservationTask(
        transition_denominator=4,
        masses=[1, 1],
        edges=[(0, 0, 3), (0, 1, 1), (1, 0, 1), (1, 1, 3)],
        residual=[1, -1],
    )
    obs_spec = TaskSpec("observation", "train", "easy", 0, 1, obs_task.task_id_hex, obs_task, {})
    big_obs_wit = {
        "witness_scale": 4,
        "primal": [8, -8],
        "dual": [8, -8],
        "entry_time": 2,
        "period": 2,
        "prefix": [4, -4, 2, -2, 1, -1],
        "trajectories": [0] * 100_000,
        "heights": [4, 4],
        "coefficient_denominator": 4,
        "entry_weights": [1, 3],
        "block_weights": [1, 3, 0, 4],
    }
    obs_chunked = score_group_rollouts([(obs_spec, [big_obs_wit] * 32)])
    assert len(obs_chunked[0].candidates) == 32

    # 7. Film overlong winning sequence with out-of-bounds suffix is rejected.
    film_gen = generate_film_task(7, "easy")
    film_task = film_gen["task"]
    film_spec = TaskSpec("film", "train", "easy", 0, 7, film_task.task_id_hex, film_task, {})
    win_seq = [film_gen["reference_wind_drift"]] * film_task.horizon_ticks
    overlong_bad_suffix = win_seq + [film_task.wind_bounds[1] + 5]
    oob_same_len = [film_task.wind_bounds[1] + 5] * film_task.horizon_ticks
    res_film = score_group_rollouts([(film_spec, [win_seq, overlong_bad_suffix, oob_same_len])])
    assert res_film[0].candidates[0].settled is True
    assert res_film[0].candidates[1].parse_error == "film_horizon_mismatch"
    assert res_film[0].candidates[1].reward == 0.0
    assert res_film[0].candidates[2].parse_error == "film_wind_out_of_bounds"
    assert res_film[0].candidates[2].reward == 0.0

    # 8. CurriculumSampler injective index bounds and exclude_task_ids with deduplicate=False.
    assert generate_task_spec("unit_sign", "train", "easy", MAX_INJECTIVE_SPLIT_INDEX).index == MAX_INJECTIVE_SPLIT_INDEX
    with pytest.raises(ValueError):
        generate_task_spec("unit_sign", "train", "easy", 1 << 60)
    with pytest.raises(ValueError):
        CurriculumSampler("train", start_index=1 << 60)
    exhaust = CurriculumSampler("train", domains=("unit_sign",), difficulties=("easy",), start_index=MAX_INJECTIVE_SPLIT_INDEX)
    exhaust.next_task()
    with pytest.raises(RuntimeError, match="exhausted"):
        exhaust.next_task()

    first_spec = generate_task_spec("unit_sign", "train", "easy", 0)
    no_dedup = CurriculumSampler(
        "train",
        domains=("unit_sign",),
        difficulties=("easy",),
        deduplicate=False,
        exclude_task_ids={first_spec.task_id_hex},
    )
    picked = no_dedup.next_task()
    assert picked.task_id_hex != first_spec.task_id_hex
    assert picked.task_id_hex in no_dedup.seen_task_ids
    assert first_spec.task_id_hex in no_dedup.seen_task_ids

    # 9. Prompts include ordered slab/contact vertices for action and rain_seed/law for film.
    m1 = act_task.to_dict()
    m2 = dict(m1, touch=[(Fraction(1, 3), Fraction(2, 3)), (Fraction(2, 3), Fraction(1, 3))])
    t_mod = ActionTask.from_dict(m2, target_gap=0)
    p1 = render_task_prompt("action", act_task)
    p2 = render_task_prompt("action", t_mod)
    assert "First slab vertices:" in p1 and "Touch contact vertices:" in p1
    assert p1 != p2

    f1 = generate_film_task(1, "easy")["task"]
    f2 = generate_film_task(2, "easy")["task"]
    pf1 = render_task_prompt("film", f1)
    pf2 = render_task_prompt("film", f2)
    assert f"Rain seed: {f1.rain_seed}" in pf1
    assert "Physical law:" in pf1 and "Per-tick budget:" in pf1
    assert pf1 != pf2


def test_round2_numerical_fence_and_tree_isolation_regressions():
    # 1. Permutation-invariant near-max finite rewards and exact adjacent-float antisymmetry.
    for mode in ("grpo", "rloo", "dr_grpo"):
        a1, m1, s1 = compute_group_advantages([1e308, 0.0, 0.0], mode=mode)
        a2, m2, s2 = compute_group_advantages([0.0, 1e308, 0.0], mode=mode)
        assert all(math.isfinite(x) for x in a1 + a2)
        assert m1 == m2 and s1 == s2
        assert a1[0] == a2[1] and a1[1] == a2[0] and a1[2] == a2[2]

        adj, _, _ = compute_group_advantages([1.0, 1.0000000000000002], mode=mode)
        assert adj[0] < 0.0 and adj[1] > 0.0 and adj[0] == -adj[1]

    # 2. Inline ```json``` in prose does not swallow the real fenced block, and an empty
    # final JSON fence is rejected instead of falling back to an earlier draft.
    inline_prose = (
        "Use a ```json``` block as requested.\n"
        "```json\n"
        '{"kind": "point_refutation", "numerator": 1, "denominator": 2}\n'
        "```"
    )
    assert parse_action("unit_sign", inline_prose) == {
        "kind": "point_refutation",
        "numerator": 1,
        "denominator": 2,
    }

    empty_final = (
        "Draft:\n```json\n"
        '{"kind": "point_refutation", "numerator": 1, "denominator": 2}\n'
        "```\nFinal:\n```json\n   \n```"
    )
    with pytest.raises(ActionParseError) as e_empty:
        parse_action("unit_sign", empty_final)
    assert e_empty.value.code == "empty"

    # Many inline fence pairs on one long line are scanned in linear time, up to ~900 KiB.
    _assert_scan_is_linear(lambda n: "```" * n + "\nx", 37_500)

    # 3. Failed fork releases reservation cleanly, fork reading tree.nodes does not deadlock,
    # and mutating a callback-retained env never corrupts the tree's canonical state.
    class SpyEnv:
        def __init__(self, fail_next_fork: list[bool], tree_ref: list[ForkingRolloutTree | None]) -> None:
            self.status = "running"
            self.reward = 0.0
            self._fail = fail_next_fork
            self._tree_ref = tree_ref

        def fork(self) -> "SpyEnv":
            if self._tree_ref[0] is not None:
                _ = self._tree_ref[0].nodes  # Must not deadlock!
            if self._fail and self._fail[0]:
                self._fail[0] = False
                raise RuntimeError("transient fork failure")
            clone = SpyEnv(self._fail, self._tree_ref)
            clone.status = self.status
            clone.reward = self.reward
            return clone

        def grade(self, _grader: object = None) -> dict[str, object]:
            return {"reward": self.reward}

    fail_flag = [False]
    tree_ref: list[ForkingRolloutTree | None] = [None]
    tree = ForkingRolloutTree(SpyEnv(fail_flag, tree_ref), max_nodes=2)
    tree_ref[0] = tree

    # Trigger transient fork failure; reservation must be released so next expand succeeds.
    fail_flag[0] = True
    with pytest.raises(RuntimeError, match="transient fork failure"):
        tree.expand(0, lambda e: {"ok": True})
    assert len(tree.nodes) == 1

    # Fork reading tree.nodes works from fork_env too.
    assert tree.fork_env(0).status == "running"

    retained: list[SpyEnv] = []

    def capture_step(e: SpyEnv) -> dict[str, object]:
        retained.append(e)
        e.reward = 0.5
        return {"captured": True}

    node1 = tree.expand(0, capture_step)
    assert node1.node_id == 1 and node1.reward == 0.5
    # Mutate the callback-retained env after publication: canonical tree copy stays intact.
    retained[0].status = "settled"
    retained[0].reward = 999.0
    assert tree.fork_env(1).status == "running"
    assert tree.fork_env(1).reward == 0.5


def test_barrier_domain_codec_curriculum_and_grpo_scoring():
    from navier import BarrierWidthGrader
    from navier.rlvr import MAX_BARRIER_INJECTIVE_SPLIT_INDEX

    # Barrier index ceiling enforces 2^58 - 1 while legacy domains allow 2^59.
    with pytest.raises(ValueError, match="index"):
        generate_task_spec("barrier", "train", "easy", MAX_BARRIER_INJECTIVE_SPLIT_INDEX + 1)
    assert generate_task_spec("unit_sign", "train", "easy", 1 << 59).index == 1 << 59

    # Find a curved_improving barrier task and score valid vs refused vs parse-error candidates.
    spec = None
    for idx in range(32):
        cand = generate_task_spec("barrier", "train", "easy", idx)
        if cand.metadata.get("family") == "curved_improving":
            spec = cand
            break
    assert spec is not None
    ref_pair = spec.metadata["reference_pair"]
    prompt = render_task_prompt("barrier", spec.task)
    assert "Domain: barrier" in prompt and "Fallback release interval" in prompt

    # Codec accepts bare pair dict, step list, and JSON strings, while rejecting malformed meshes.
    parsed_pair = parse_action("barrier", ref_pair)
    assert len(parsed_pair) == 1 and parsed_pair[0]["kind"] == "submit_pair"
    bad_mesh = dict(ref_pair["upper_deficit"], mesh=[0, Fraction(1, 2)])
    with pytest.raises(ActionParseError) as e_mesh:
        parse_action("barrier", {"upper_deficit": bad_mesh, "lower_deficit": ref_pair["lower_deficit"]})
    assert e_mesh.value.code == "invalid_field"

    bar_grader = BarrierWidthGrader(verify_reward=0.25, tightening_bonus=0.75, efficiency_fraction=0.0)
    groups = [
        (
            spec,
            [
                [
                    {
                        "kind": "submit_pair",
                        "upper_deficit": ref_pair["upper_deficit"],
                        "lower_deficit": ref_pair["lower_deficit"],
                    },
                    {"kind": "finish"},
                ],
                {"kind": "finish"},
                '{"kind": "submit_pair", "upper_deficit": 1.5}',
            ],
        )
    ]
    res = score_group_rollouts(groups, barrier_grader=bar_grader, advantage_mode="grpo")
    assert len(res) == 1
    g = res[0]
    assert g.domain == "barrier"
    assert g.candidates[0].settled is True
    assert g.candidates[0].has_bracket is True
    assert g.candidates[0].reward > 0.25
    assert g.candidates[0].advantage > 0.0
    assert g.candidates[1].reward == 0.0 and g.candidates[1].refusal_kind == "no_certified_interval"
    assert g.candidates[2].reward == 0.0 and g.candidates[2].parse_error == "float_forbidden"

    # Default deduplicating CurriculumSampler completes 256-task batches cleanly without
    # failing when finite small pools (such as easy barrier) exhaust their unique tasks.
    default_sampler = CurriculumSampler("train")
    batch_256 = default_sampler.sample_batch(256)
    assert len(batch_256) == 256
    assert len({s.task_id_hex for s in batch_256}) == 256
    assert {s.domain for s in batch_256} == set(ALL_DOMAINS)

    # Temporary retry exhaustion on an excluded prefix does NOT permanently disable a slot.
    first_spec = generate_task_spec("barrier", "train", "easy", 0)
    # Find the next index producing a distinct task ID.
    next_distinct_idx = 1
    while generate_task_spec("barrier", "train", "easy", next_distinct_idx).task_id_hex == first_spec.task_id_hex:
        next_distinct_idx += 1
    retry_sampler = CurriculumSampler(
        "train",
        domains=("barrier",),
        difficulties=("easy",),
        deduplicate=False,
        exclude_task_ids={first_spec.task_id_hex},
        max_skip_per_sample=1,
    )
    for _ in range(next_distinct_idx):
        with pytest.raises(RuntimeError):
            retry_sampler.next_task()
    recovered = retry_sampler.next_task()
    assert recovered.index == next_distinct_idx
    assert recovered.task_id_hex != first_spec.task_id_hex

    # Auto-settled saturated barrier pair followed by finish reports zero refusal_counts in GRPO.
    zero_spec = None
    for idx in range(32):
        cand = generate_task_spec("barrier", "train", "easy", idx)
        if cand.metadata.get("family") == "saturated_zero_release":
            zero_spec = cand
            break
    assert zero_spec is not None
    zpair = zero_spec.metadata["reference_pair"]
    zres = score_group_rollouts(
        [
            (
                zero_spec,
                [
                    [
                        {
                            "kind": "submit_pair",
                            "upper_deficit": zpair["upper_deficit"],
                            "lower_deficit": zpair["lower_deficit"],
                        },
                        {"kind": "finish"},
                    ]
                ],
            )
        ],
        barrier_grader=bar_grader,
    )
    assert zres[0].candidates[0].settled is True
    assert zres[0].candidates[0].reward == 1.0
    assert zres[0].candidates[0].refusal_kind is None
    assert zres[0].refusal_counts == {}
