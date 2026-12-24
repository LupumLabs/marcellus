"""Tests for TRL/verl reward adapters, disjoint JSONL dataset exporters, and eval suite."""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
from typing import Any

import pytest

from navier import ActionGapGrader, BarrierWidthGrader, BinaryVerdictGrader, WorkBudget
import navier.rlvr as rlvr_pkg
from navier.rlvr import (
    ALL_DOMAINS,
    DEFAULT_SYSTEM_PROMPT,
    MAX_AUDIT_RECORDS,
    ActionParseError,
    NavierRewardFunction,
    build_chat_messages,
    evaluate_policy_suite,
    export_rlvr_dataset_jsonl,
    export_train_val_test_splits,
    extract_completion_text,
    extract_json_payload,
    generate_task_spec,
    pass_at_k,
    resolve_task_coords,
    task_coords_dict,
    verl_compute_score,
)
from navier.rlvr.eval import _audit_bound_ledger


def _crt_schedule(moduli: list[int]) -> list[list[int]]:
    out = []
    for i, m in enumerate(moduli):
        cof = 1
        for j, other in enumerate(moduli):
            if i != j:
                cof = (cof * (other % m)) % m
        out.append([m, pow(cof, -1, m)])
    return out


_CRT_PRIMES = [4_611_686_018_427_387_847, 4_611_686_018_427_387_817]


def _serialize_proposal(prop: dict[str, Any]) -> dict[str, Any]:
    def _conv(v: Any) -> Any:
        if isinstance(v, Fraction):
            return str(v.numerator) if v.denominator == 1 else f"{v.numerator}/{v.denominator}"
        if isinstance(v, list):
            return [_conv(x) for x in v]
        if isinstance(v, dict):
            return {k: _conv(val) for k, val in v.items()}
        return v

    return _conv(prop)


def _winning_action_json(spec: Any) -> str:
    """Build a valid single-turn winning JSON completion for deterministic test specs."""
    if spec.domain == "film":
        ref_wind = spec.metadata["reference_wind_drift"]
        horizon = spec.task.horizon_ticks
        return f"```json\n{json.dumps([ref_wind] * horizon)}\n```"
    if spec.domain == "residue_sign":
        return json.dumps(
            {
                "claimed_sign": spec.metadata["expected_sign"],
                "scale": spec.metadata["common_scale"],
                "schedule": _crt_schedule(_CRT_PRIMES),
            }
        )
    if spec.domain == "barrier":
        ref_pair = spec.metadata["reference_pair"]
        return json.dumps(
            [
                {
                    "kind": "submit_pair",
                    "upper_deficit": _serialize_proposal(ref_pair["upper_deficit"]),
                    "lower_deficit": _serialize_proposal(ref_pair["lower_deficit"]),
                },
                {"kind": "finish"},
            ]
        )
    if spec.domain == "action":
        return json.dumps({"kind": "propose_lower", "value": "0"})
    if spec.domain == "observation":
        return json.dumps({"kind": "submit_envelope", "min_num": -100, "max_num": 100, "den": 1})
    if spec.domain == "unit_sign":
        coeffs = spec.task.coeffs
        return json.dumps(
            {"kind": "subdivision", "scale": 1, "root": [1], "factor": coeffs, "leaves": [[0, 0]]}
        )
    raise AssertionError(f"unexpected domain {spec.domain}")


def test_task_coords_roundtrip_and_zero_trust_rejection():
    spec = generate_task_spec("barrier", "test", "easy", 3)
    coords = task_coords_dict(spec)
    assert set(coords.keys()) == {"domain", "split", "difficulty", "index", "seed", "task_id_hex"}
    resolved = resolve_task_coords(coords)
    assert resolved.task_id_hex == spec.task_id_hex
    assert resolved.seed == spec.seed

    # Tampered task_id_hex must fail.
    bad_tid = dict(coords, task_id_hex="0" * 64)
    with pytest.raises(ValueError, match="task_id_hex mismatch"):
        resolve_task_coords(bad_tid)

    # Tampered seed must fail.
    bad_seed = dict(coords, seed=spec.seed ^ 1)
    with pytest.raises(ValueError, match="seed mismatch"):
        resolve_task_coords(bad_seed)

    # Booleans in integer positions must be rejected.
    with pytest.raises(ValueError, match="exact int"):
        resolve_task_coords(dict(coords, index=True))
    with pytest.raises(ValueError, match="exact int"):
        resolve_task_coords(dict(coords, seed=False))

    # Missing required key or non-mapping must fail.
    with pytest.raises(ValueError, match="missing required field"):
        resolve_task_coords({"domain": "film"})
    with pytest.raises(ValueError, match="must be a mapping"):
        resolve_task_coords(["film"])  # type: ignore[arg-type]


def test_build_chat_messages_and_extract_completion_text():
    spec = generate_task_spec("film", "train", "easy", 0)
    msgs = build_chat_messages(spec, interactive=True, allow_probe=True)
    assert len(msgs) == 2
    assert msgs[0] == {"role": "system", "content": DEFAULT_SYSTEM_PROMPT}
    assert msgs[1]["role"] == "user"
    assert "'kind': 'probe'" in msgs[1]["content"]

    assert extract_completion_text('{"kind": "foo"}') == '{"kind": "foo"}'
    assert (
        extract_completion_text(
            [
                {"role": "user", "content": "solve"},
                {"role": "assistant", "content": "first"},
                {"role": "assistant", "content": '{"kind": "final"}'},
            ]
        )
        == '{"kind": "final"}'
    )
    assert (
        extract_completion_text(
            [
                {
                    "role": "assistant",
                    "content": [
                        {"type": "text", "text": "line1"},
                        {"type": "text", "text": "line2"},
                    ],
                }
            ]
        )
        == "line1\nline2"
    )
    assert extract_completion_text({"role": "assistant", "content": "hello"}) == "hello"
    assert extract_completion_text({"kind": "direct"}) == {"kind": "direct"}
    assert extract_completion_text([0, 0, 0]) == [0, 0, 0]
    assert extract_completion_text(12345) == ""


def test_navier_reward_function_trl_column_and_grouped_interleaved_batch():
    film_spec = generate_task_spec("film", "train", "easy", 0)
    res_spec = generate_task_spec("residue_sign", "train", "easy", 1)
    barrier_spec = generate_task_spec("barrier", "train", "easy", 2)

    film_win = _winning_action_json(film_spec)
    res_win = _winning_action_json(res_spec)
    barrier_win = _winning_action_json(barrier_spec)

    # Interleave completions for the same tasks across positions, using chat format and raw strings.
    specs = [film_spec, res_spec, film_spec, barrier_spec, res_spec]
    completions: list[Any] = [
        [{"role": "assistant", "content": film_win}],
        res_win,
        "not valid json at all",
        barrier_win,
        '{"kind": "crt_schedule", "schedule": [[2, 1.5]]}',
    ]

    rf = NavierRewardFunction(
        grader=BinaryVerdictGrader(settled_reward=1.0),
        barrier_grader=BarrierWidthGrader(),
        max_workers=2,
    )
    rewards = rf(
        completions,
        domain=[s.domain for s in specs],
        split=[s.split for s in specs],
        difficulty=[s.difficulty for s in specs],
        index=[s.index for s in specs],
        task_id_hex=[s.task_id_hex for s in specs],
        seed=[s.seed for s in specs],
    )
    assert len(rewards) == 5
    assert rewards[0] == 1.0  # film win
    assert rewards[1] == 1.0  # residue_sign win
    assert rewards[2] == 0.0  # film parse error
    assert rewards[3] > 0.0  # barrier startup pair certified
    assert rewards[4] == 0.0  # residue_sign float forbidden

    m = rf.last_metrics
    assert m is not None
    assert m.num_completions == 5
    assert math.isclose(m.parse_error_rate, 2.0 / 5.0)
    assert m.per_domain_pass_rate["film"] == 0.5
    assert m.per_domain_pass_rate["residue_sign"] == 0.5
    assert m.per_domain_pass_rate["barrier"] == 1.0

    # Also test passing `ground_truth` mapping sequence directly and empty batch.
    rewards2 = rf([film_win], ground_truth=[task_coords_dict(film_spec)])
    assert rewards2 == [1.0]
    assert rf([]) == []
    assert rf.last_metrics is not None and rf.last_metrics.num_completions == 0


def test_navier_reward_function_cache_cannot_bypass_tamper_or_bool_index():
    spec_idx1 = generate_task_spec("film", "train", "easy", 1)
    coords_ok = task_coords_dict(spec_idx1)
    rf = NavierRewardFunction()

    # Second row shares (domain, split, difficulty, index) with row 0 but has tampered task_id_hex.
    tampered = dict(coords_ok, task_id_hex="f" * 64)
    with pytest.raises(ValueError, match="task_id_hex mismatch"):
        rf(["[]", "[]"], ground_truth=[coords_ok, tampered])

    # Second row has bool `True` for `index` which collides with int `1` in Python dict hashing.
    bool_idx = dict(coords_ok, index=True)
    with pytest.raises(ValueError, match="exact int"):
        rf(["[]", "[]"], ground_truth=[coords_ok, bool_idx])

    # Bare string passed as completions must raise TypeError.
    with pytest.raises(TypeError, match="non-string Sequence"):
        rf("not a batch", ground_truth=[coords_ok])  # type: ignore[arg-type]


def test_verl_compute_score_dict_and_json_ground_truth():
    spec = generate_task_spec("residue_sign", "validation", "easy", 0)
    coords = task_coords_dict(spec)
    win = _winning_action_json(spec)

    out_dict = verl_compute_score("navier/residue_sign", win, coords)
    assert out_dict["score"] == 1.0
    assert out_dict["settled"] is True
    assert out_dict["parse_error"] == ""
    assert out_dict["task_id_hex"] == spec.task_id_hex

    # verl keeps its own "reward" column, cannot average None, and needs the same
    # keys and types from every sample, solved or not.
    wrong = json.loads(win)
    wrong["claimed_sign"] = "zero" if wrong["claimed_sign"] != "zero" else "positive"
    schema = {key: type(value) for key, value in out_dict.items()}
    assert "reward" not in schema and type(None) not in schema.values()
    refused = verl_compute_score("navier/residue_sign", json.dumps(wrong), coords)
    assert (refused["refusal_kind"], refused["parse_error"]) == ("sign_mismatch", "")
    unread = verl_compute_score("navier/residue_sign", "no action", coords)
    assert unread["refusal_kind"].startswith("parse:") and unread["parse_error"]
    for lost in (refused, unread):
        assert lost["score"] == 0.0
        assert {key: type(value) for key, value in lost.items()} == schema

    out_json = verl_compute_score(
        "navier/residue_sign",
        [{"role": "assistant", "content": win}],
        json.dumps(coords),
        extra_info={"step": 42},
    )
    assert out_json["score"] == 1.0
    assert out_json["settled"] is True

    # Mismatched data_source domain fails loudly.
    with pytest.raises(ValueError, match="disagrees with ground_truth domain"):
        verl_compute_score("navier/film", win, coords)

    # NaN in ground_truth JSON string rejected.
    with pytest.raises(ValueError, match="NaN/Infinity forbidden"):
        verl_compute_score("navier/residue_sign", win, '{"index": NaN}')

    # Tampered task_id_hex rejected.
    with pytest.raises(ValueError, match="task_id_hex mismatch"):
        verl_compute_score("navier/residue_sign", win, dict(coords, task_id_hex="a" * 64))


def test_export_train_val_test_splits_disjoint_checksummed_and_zero_leakage(tmp_path: Path):
    out_dir = tmp_path / "rlvr_ds"
    manifest = export_train_val_test_splits(
        out_dir,
        train_count=18,
        val_count=12,
        test_count=12,
        domains=ALL_DOMAINS,
        difficulties=("easy", "medium"),
        interactive=False,
    )
    assert manifest["schema"] == "navier.rlvr.dataset_manifest.v1"
    assert (out_dir / "manifest.json").is_file()

    # Verify SHA-256 checksums, lossless int53-safe JSON numbers, zero overlap across splits,
    # zero solution leakage, and TRL column-plus-ground_truth round-trip compatibility.
    split_ids: dict[str, set[str]] = {}
    rf = NavierRewardFunction(max_workers=2)
    max_int53 = (1 << 53) - 1

    def _assert_int53_safe(tok: str) -> int:
        val = int(tok)
        assert abs(val) <= max_int53, f"JSON number {val} exceeds IEEE-754 int53 / signed int64 safety"
        return val

    for split_name in ("train", "validation", "test"):
        meta = manifest["splits"][split_name]
        jsonl_path = Path(meta["path"])
        raw_bytes = jsonl_path.read_bytes()
        assert hashlib.sha256(raw_bytes).hexdigest() == meta["sha256"]

        # Zero witness / reference solution leakage in raw JSONL text.
        text = raw_bytes.decode("utf-8")
        assert "reference_wind_drift" not in text
        assert "expected_sign" not in text
        assert "reference_lower" not in text

        records = [json.loads(line, parse_int=_assert_int53_safe) for line in text.splitlines()]
        assert len(records) == meta["count"]
        assert all(type(r["seed"]) is str and type(r["ground_truth"]["seed"]) is str for r in records)
        ids = {r["task_id_hex"] for r in records}
        assert len(ids) == len(records)
        split_ids[split_name] = ids

        # Simulate HF TRL GRPOTrainer passing ALL dataset columns simultaneously.
        rewards = rf(
            ["{}" for _ in records],
            domain=[r["domain"] for r in records],
            split=[r["split"] for r in records],
            difficulty=[r["difficulty"] for r in records],
            index=[r["index"] for r in records],
            seed=[r["seed"] for r in records],
            task_id_hex=[r["task_id_hex"] for r in records],
            ground_truth=[r["ground_truth"] for r in records],
        )
        assert len(rewards) == len(records)

        # Spot-check verl_compute_score on first record of each split.
        r0 = records[0]
        v_out = verl_compute_score(r0["data_source"], "{}", r0["ground_truth"])
        assert v_out["task_id_hex"] == r0["task_id_hex"]

    assert split_ids["train"].isdisjoint(split_ids["validation"])
    assert split_ids["train"].isdisjoint(split_ids["test"])
    assert split_ids["validation"].isdisjoint(split_ids["test"])

    # Also verify `record_format="verl"` emits standard conversational `prompt` and `reward_model.ground_truth`.
    verl_dir = tmp_path / "verl_ds"
    verl_manifest = export_train_val_test_splits(
        verl_dir,
        train_count=6,
        val_count=6,
        test_count=6,
        domains=("film", "residue_sign"),
        difficulties=("easy",),
        record_format="verl",
    )
    assert verl_manifest["format"] == "verl"
    verl_test_path = Path(verl_manifest["splits"]["test"]["path"])
    verl_rows = [
        json.loads(line, parse_int=_assert_int53_safe)
        for line in verl_test_path.read_text(encoding="utf-8").splitlines()
    ]
    assert len(verl_rows) == 6
    for row in verl_rows:
        assert isinstance(row["prompt"], list) and len(row["prompt"]) == 2
        assert row["prompt"][0]["role"] == "system" and row["prompt"][1]["role"] == "user"
        assert row["reward_model"]["style"] == "rule"
        gt = row["reward_model"]["ground_truth"]
        spec = resolve_task_coords(gt)
        res = verl_compute_score(
            row["data_source"],
            _winning_action_json(spec),
            gt,
            extra_info=row["extra_info"],
        )
        assert res["score"] == 1.0 and res["settled"] is True

    # Invalid arguments must fail BEFORE creating any files.
    clean_dir = tmp_path / "should_not_exist"
    with pytest.raises(ValueError, match="train_count"):
        export_train_val_test_splits(clean_dir, train_count=-1, val_count=2, test_count=2)
    assert not clean_dir.exists()

    with pytest.raises(ValueError, match="duplicates"):
        export_rlvr_dataset_jsonl(tmp_path / "dup.jsonl", "train", 2, domains=("film", "film"))


def test_pass_at_k_exact_combinatorics_and_validation():
    assert pass_at_k(10, 0, 1) == 0.0
    assert pass_at_k(10, 0, 5) == 0.0
    assert pass_at_k(10, 10, 1) == 1.0
    assert pass_at_k(10, 8, 3) == 1.0  # n - c = 2 < k = 3
    assert math.isclose(pass_at_k(10, 1, 1), 0.1, rel_tol=0.0, abs_tol=1e-15)
    assert math.isclose(pass_at_k(4, 2, 2), 5.0 / 6.0, rel_tol=0.0, abs_tol=1e-15)
    # Large n without overflow: 1 - comb(999, 10) / comb(1000, 10) == 10 / 1000 == 0.01
    assert math.isclose(pass_at_k(1000, 1, 10), 0.01, rel_tol=0.0, abs_tol=1e-15)

    with pytest.raises(TypeError, match="exact int"):
        pass_at_k(True, 1, 1)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        pass_at_k(5, 6, 1)
    with pytest.raises(ValueError):
        pass_at_k(5, 2, 6)


def test_evaluate_policy_suite_multi_domain_with_audited_ledger(tmp_path: Path):
    # Pre-index reference pairs for the two easy test barrier tasks by prompt text
    # so the policy exercises both interactive startup probing and certified submission.
    barrier_refs: dict[str, dict[str, Any]] = {}
    for idx in range(8):
        s = generate_task_spec("barrier", "test", "easy", idx)
        from navier.rlvr import render_task_prompt

        p_txt = render_task_prompt("barrier", s.task, interactive=True, allow_probe=True)
        barrier_refs[p_txt] = s.metadata["reference_pair"]

    def policy(prompt: str, history: tuple[str, ...]) -> str:
        if "Domain: barrier" in prompt:
            if len(history) == 0:
                h_line = [ln for ln in prompt.splitlines() if ln.startswith("Horizon: ")][0]
                horizon_str = h_line.split("Horizon: ", 1)[1].split(",", 1)[0].strip()
                return json.dumps(
                    {
                        "kind": "propose_startup",
                        "smoothing": "1/8",
                        "durations": [horizon_str],
                    }
                )
            if len(history) == 1:
                if "startup_pair=" in history[-1]:
                    probe_json = history[-1].split("startup_pair=", 1)[1].split(" remaining(", 1)[0]
                    pair = json.loads(probe_json)
                    return json.dumps(
                        {
                            "kind": "submit_pair",
                            "upper_deficit": pair["upper_deficit"],
                            "lower_deficit": pair["lower_deficit"],
                        }
                    )
                ref_pair = barrier_refs[prompt]
                return json.dumps(
                    {
                        "kind": "submit_pair",
                        "upper_deficit": _serialize_proposal(ref_pair["upper_deficit"]),
                        "lower_deficit": _serialize_proposal(ref_pair["lower_deficit"]),
                    }
                )
            return json.dumps({"kind": "finish"})
        if "Domain: residue_sign" in prompt:
            if len(history) == 0:
                return '{"claimed_sign": "positive", "scale": 1.5, "schedule": []}'
            terms_line = [ln for ln in prompt.splitlines() if ln.startswith("Terms (")][0]
            cand_line = [ln for ln in prompt.splitlines() if ln.startswith("Candidate: ")][0]
            terms_str = terms_line.split("[", 1)[1].rsplit("]", 1)[0]
            cand_str = cand_line.split(": ", 1)[1]
            total = sum(Fraction(tok.strip()) for tok in terms_str.split(","))
            cand = Fraction(cand_str.strip())
            diff = total - cand
            sign = "positive" if diff > 0 else ("negative" if diff < 0 else "zero")
            return json.dumps(
                {
                    "claimed_sign": sign,
                    "scale": "product",
                    "schedule": _crt_schedule(_CRT_PRIMES),
                }
            )
        return "{}"

    ledger = tmp_path / "eval_ledger.jsonl"
    report = evaluate_policy_suite(
        policy,
        split="test",
        domains=("barrier", "residue_sign"),
        difficulties=("easy",),
        tasks_per_slot=2,
        max_turns=4,
        barrier_grader=BarrierWidthGrader(),
        action_grader=ActionGapGrader(),
        budget=WorkBudget(1_000_000, 10_000, 64),
        ledger_path=ledger,
        audit_ledger=True,
    )
    assert report.overall.episodes == 4
    assert report.overall.settled_count == 4
    assert report.overall.settled_rate == 1.0
    assert report.audit_passed == 4
    assert report.audit_failed == 0
    assert ledger.is_file()

    # Check structured summary and Markdown rendering.
    summary = report.to_dict()
    assert summary["overall"]["settled_count"] == 4
    assert summary["audit_passed"] == 4
    md = report.to_markdown()
    assert "| `barrier` |" in md
    assert "| `residue_sign` |" in md
    assert "Zero-trust ledger audit: 4 passed, 0 failed" in md

    # Reject duplicate domains / bad types upfront.
    with pytest.raises(ValueError, match="duplicates"):
        evaluate_policy_suite(policy, domains=("barrier", "barrier"))
    with pytest.raises(TypeError, match="non-string Sequence"):
        evaluate_policy_suite(policy, domains="barrier")  # type: ignore[arg-type]


def test_review_regressions_adapters_datasets_eval_and_exports(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
):
    # 1. Public __all__ export integrity (including extract_json_payload).
    assert "extract_json_payload" in rlvr_pkg.__all__
    assert rlvr_pkg.extract_json_payload is extract_json_payload
    assert len(set(rlvr_pkg.__all__)) == len(rlvr_pkg.__all__)
    for sym in rlvr_pkg.__all__:
        assert hasattr(rlvr_pkg, sym), f"missing exported symbol {sym}"

    # 2. Lossless u64 seed (> 2^63 - 1) serialization and strict decimal string validation.
    u64_spec = generate_task_spec("unit_sign", "train", "easy", 0)
    assert u64_spec.seed > (1 << 63) - 1
    u64_coords = task_coords_dict(u64_spec)
    assert u64_coords["seed"] == str(u64_spec.seed)
    assert resolve_task_coords(u64_coords).seed == u64_spec.seed
    for bad_seed in ("", "-1", "01", f"{u64_spec.seed}\n", str(1 << 64), "1.0"):
        with pytest.raises(ValueError, match="seed"):
            resolve_task_coords(dict(u64_coords, seed=bad_seed))

    # 3. Swapped ground_truth with unchanged flat columns must be rejected by NavierRewardFunction.
    s0 = generate_task_spec("film", "train", "easy", 0)
    s1 = generate_task_spec("film", "train", "easy", 1)
    c0, c1 = task_coords_dict(s0), task_coords_dict(s1)
    rf = NavierRewardFunction()
    with pytest.raises(ValueError, match="conflicting"):
        rf(
            [_winning_action_json(s0), _winning_action_json(s1)],
            domain=[s0.domain, s1.domain],
            split=[s0.split, s1.split],
            difficulty=[s0.difficulty, s1.difficulty],
            index=[s0.index, s1.index],
            seed=[str(s0.seed), str(s1.seed)],
            task_id_hex=[s0.task_id_hex, s1.task_id_hex],
            ground_truth=[c1, c0],  # swapped!
        )
    with pytest.raises(ValueError, match="conflicting"):
        rf(["[]", "[]"], task_coords=[c0, c1], ground_truth=[c1, c0])

    # 4. Bounded multipart expansion: repeated references totaling 2 GiB fail in O(1) without OOM.
    huge_part = {"type": "text", "text": "a" * (512 * 1024)}
    bomb_completion = [{"role": "assistant", "content": [huge_part] * 4096}]
    with pytest.raises(ActionParseError) as exc_info:
        extract_completion_text(bomb_completion)
    assert exc_info.value.code == "oversized"

    bomb_rewards = rf([bomb_completion, _winning_action_json(s0)], ground_truth=[c0, c0])
    assert bomb_rewards == [0.0, 1.0]
    assert rf.last_metrics is not None
    assert rf.last_metrics.refusal_counts.get("parse:oversized") == 1

    verl_bomb = verl_compute_score("navier/film", bomb_completion, c0)
    assert verl_bomb["score"] == 0.0
    assert verl_bomb["parse_error"] == "oversized"

    # 5. Last assistant message with content=None must NOT credit an earlier valid assistant turn.
    win_film = _winning_action_json(s0)
    stale_transcript = [
        {"role": "user", "content": "solve"},
        {"role": "assistant", "content": win_film},
        {"role": "assistant", "content": None},
    ]
    assert extract_completion_text(stale_transcript) == ""
    assert rf([stale_transcript], ground_truth=[c0]) == [0.0]

    # 6. Held-out contamination collision test (exact unit_sign train=112/val=15/test=15/slot=5 case).
    ds_dir = tmp_path / "unit_sign_ds"
    man = export_train_val_test_splits(
        ds_dir,
        train_count=112,
        val_count=15,
        test_count=15,
        domains=("unit_sign",),
        difficulties=("easy", "medium", "hard"),
    )
    train_ids = {
        json.loads(ln)["task_id_hex"]
        for ln in Path(man["splits"]["train"]["path"]).read_text(encoding="utf-8").splitlines()
    }
    val_ids = {
        json.loads(ln)["task_id_hex"]
        for ln in Path(man["splits"]["validation"]["path"]).read_text(encoding="utf-8").splitlines()
    }
    test_path = Path(man["splits"]["test"]["path"])
    # Evaluating directly against exported test.jsonl has ZERO overlap with train/val.
    rep_ds = evaluate_policy_suite(
        lambda _p, _h: "{}",
        split="test",
        domains=("unit_sign",),
        difficulties=("easy", "medium", "hard"),
        dataset_path=test_path,
        exclude_task_ids=train_ids | val_ids,
        max_turns=1,
    )
    eval_ids_ds = {t.task_id_hex for t in rep_ds.trajectories}
    assert len(eval_ids_ds) == 15
    assert eval_ids_ds.isdisjoint(train_ids)
    assert eval_ids_ds.isdisjoint(val_ids)

    # Fresh sampling with shared CurriculumSampler + exclude_task_ids also has ZERO overlap.
    rep_excl = evaluate_policy_suite(
        lambda _p, _h: "{}",
        split="test",
        domains=("unit_sign",),
        difficulties=("easy", "medium", "hard"),
        tasks_per_slot=5,
        exclude_task_ids=train_ids | val_ids,
        max_turns=1,
    )
    eval_ids_excl = {t.task_id_hex for t in rep_excl.trajectories}
    assert eval_ids_excl == eval_ids_ds

    # Passing a contaminated dataset_path (train.jsonl under exclude_task_ids=train_ids) fails loudly.
    with pytest.raises(ValueError, match="contamination"):
        evaluate_policy_suite(
            lambda _p, _h: "{}",
            split="train",
            domains=("unit_sign",),
            difficulties=("easy", "medium", "hard"),
            dataset_path=Path(man["splits"]["train"]["path"]),
            exclude_task_ids=train_ids,
            max_turns=1,
        )

    # 7. Atomic split re-export failure leaves existing manifest and split files 100% intact.
    orig_manifest_bytes = (ds_dir / "manifest.json").read_bytes()
    orig_hashes = {
        sp: hashlib.sha256(Path(man["splits"][sp]["path"]).read_bytes()).hexdigest()
        for sp in ("train", "validation", "test")
    }
    import navier.rlvr.datasets as ds_mod

    real_export = ds_mod.export_rlvr_dataset_jsonl

    def _failing_export(path, split, *args, **kwargs):
        if split == "train":
            raise RuntimeError("simulated training split exhaustion")
        return real_export(path, split, *args, **kwargs)

    monkeypatch.setattr(ds_mod, "export_rlvr_dataset_jsonl", _failing_export)
    with pytest.raises(RuntimeError, match="simulated training split exhaustion"):
        export_train_val_test_splits(
            ds_dir,
            train_count=10,
            val_count=5,
            test_count=5,
            domains=("unit_sign",),
            difficulties=("easy",),
        )
    monkeypatch.undo()
    assert (ds_dir / "manifest.json").read_bytes() == orig_manifest_bytes
    for sp, expected_sha in orig_hashes.items():
        assert hashlib.sha256(Path(man["splits"][sp]["path"]).read_bytes()).hexdigest() == expected_sha
    assert not list((ds_dir / "generations").glob(".staging_*"))

    # 8. Preflight MAX_AUDIT_RECORDS rejects oversized suite BEFORE invoking policy_fn once.
    calls = 0

    def _counting_policy(_p: str, _h: tuple[str, ...]) -> str:
        nonlocal calls
        calls += 1
        return "{}"

    with pytest.raises(ValueError, match="MAX_AUDIT_RECORDS"):
        evaluate_policy_suite(
            _counting_policy,
            domains=("film",),
            difficulties=("easy",),
            tasks_per_slot=MAX_AUDIT_RECORDS + 1,
            ledger_path=tmp_path / "too_big.jsonl",
        )
    assert calls == 0

    # 9. Bound ledger audit catches both empty truncation and substituted valid ledgers.
    ledger_a = tmp_path / "ledger_a.jsonl"
    ledger_b = tmp_path / "ledger_b.jsonl"
    rep_a = evaluate_policy_suite(
        lambda _p, _h: "{}",
        split="test",
        domains=("film",),
        difficulties=("easy",),
        tasks_per_slot=1,
        max_turns=1,
        ledger_path=ledger_a,
    )
    evaluate_policy_suite(
        lambda _p, _h: "{}",
        split="test",
        domains=("residue_sign",),
        difficulties=("easy",),
        tasks_per_slot=1,
        max_turns=1,
        ledger_path=ledger_b,
    )
    empty_ledger = tmp_path / "empty.jsonl"
    empty_ledger.write_text("", encoding="utf-8")

    p_empty, f_empty = _audit_bound_ledger(
        empty_ledger,
        rep_a.trajectories,
        grader=None,
        action_grader=None,
        barrier_grader=None,
        expected_budget=None,
        expected_allow_probe=True,
        strict_parse_errors=True,
    )
    assert (p_empty, f_empty) == (0, 1)

    p_swap, f_swap = _audit_bound_ledger(
        ledger_b,
        rep_a.trajectories,
        grader=None,
        action_grader=None,
        barrier_grader=None,
        expected_budget=None,
        expected_allow_probe=True,
        strict_parse_errors=True,
    )
    assert (p_swap, f_swap) == (0, 1)


def test_round2_review_regressions(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    import os

    from navier.rlvr import MAX_AUDIT_LINE_BYTES
    import navier.rlvr.eval as eval_mod

    # 1. KeyboardInterrupt immediately after real manifest os.replace must NOT delete the generation.
    int_dir = tmp_path / "interrupt_manifest"
    real_replace = os.replace

    def _interrupt_after_manifest(src: Any, dst: Any) -> None:
        real_replace(src, dst)
        if Path(dst).name == "manifest.json":
            raise KeyboardInterrupt("simulated interrupt right after manifest publish")

    monkeypatch.setattr(os, "replace", _interrupt_after_manifest)
    with pytest.raises(KeyboardInterrupt, match="after manifest publish"):
        export_train_val_test_splits(
            int_dir,
            train_count=4,
            val_count=2,
            test_count=2,
            domains=("film",),
            difficulties=("easy",),
        )
    monkeypatch.undo()

    pub_manifest = json.loads((int_dir / "manifest.json").read_text(encoding="utf-8"))
    for sp in ("train", "validation", "test"):
        sp_meta = pub_manifest["splits"][sp]
        sp_path = Path(sp_meta["path"])
        assert sp_path.is_file(), f"split {sp} was deleted after manifest publish"
        assert hashlib.sha256(sp_path.read_bytes()).hexdigest() == sp_meta["sha256"]

    # 2. Bounded dataset reader rejects oversized whitespace line and enforces finite record cap
    #    even when ledger_path is None.
    ws_file = tmp_path / "oversized_ws.jsonl"
    ws_file.write_bytes(b" " * (MAX_AUDIT_LINE_BYTES + 64) + b"\n")
    with pytest.raises(ValueError, match="byte cap"):
        evaluate_policy_suite(
            lambda _p, _h: "{}",
            split="test",
            domains=("film",),
            difficulties=("easy",),
            dataset_path=ws_file,
            ledger_path=None,
        )

    small_cap_file = tmp_path / "three_rows.jsonl"
    export_rlvr_dataset_jsonl(
        small_cap_file, "test", 3, domains=("film",), difficulties=("easy",)
    )
    monkeypatch.setattr(eval_mod, "MAX_AUDIT_RECORDS", 2)
    policy_calls = 0

    def _count_policy(_p: str, _h: tuple[str, ...]) -> str:
        nonlocal policy_calls
        policy_calls += 1
        return "{}"

    with pytest.raises(ValueError, match="episode cap"):
        evaluate_policy_suite(
            _count_policy,
            split="test",
            domains=("film",),
            difficulties=("easy",),
            dataset_path=small_cap_file,
            ledger_path=None,
        )
    assert policy_calls == 0
    monkeypatch.undo()

    # 3. Retry-exhaustion quota check: excluding the first 512 unit_sign/easy test IDs must fail
    #    explicitly instead of silently returning 2 film episodes and 0 unit_sign episodes.
    excluded_us = {generate_task_spec("unit_sign", "test", "easy", i).task_id_hex for i in range(512)}
    with pytest.raises(RuntimeError, match="mismatched quotas"):
        evaluate_policy_suite(
            _count_policy,
            split="test",
            domains=("unit_sign", "film"),
            difficulties=("easy",),
            tasks_per_slot=1,
            exclude_task_ids=excluded_us,
        )
    assert policy_calls == 0

    # 4. verl_compute_score reconciles extra_info coordinates against ground_truth (same-domain swap).
    verl_dir = tmp_path / "verl_swap"
    v_man = export_train_val_test_splits(
        verl_dir,
        train_count=2,
        val_count=2,
        test_count=2,
        domains=("film",),
        difficulties=("easy",),
        record_format="verl",
    )
    v_rows = [
        json.loads(ln)
        for ln in Path(v_man["splits"]["test"]["path"]).read_text(encoding="utf-8").splitlines()
    ]
    assert len(v_rows) == 2
    with pytest.raises(ValueError, match="conflicting"):
        verl_compute_score(
            v_rows[0]["data_source"],
            "{}",
            v_rows[1]["reward_model"]["ground_truth"],  # swapped same-domain ground_truth
            extra_info=v_rows[0]["extra_info"],
        )

    # 5. Dataset ingestion strict reconciliation: omitted ground_truth.seed with tampered top-level
    #    seed and malformed ground_truth with valid flat fields must both fail loudly.
    base_spec = generate_task_spec("film", "test", "easy", 0)
    base_coords = task_coords_dict(base_spec)
    no_seed_gt = {k: v for k, v in base_coords.items() if k != "seed"}
    tampered_row = {
        **base_coords,
        "seed": str(base_spec.seed ^ 1),
        "ground_truth": no_seed_gt,
    }
    tampered_file = tmp_path / "tampered_seed.jsonl"
    tampered_file.write_text(json.dumps(tampered_row) + "\n", encoding="utf-8")
    with pytest.raises(ValueError, match="seed mismatch"):
        evaluate_policy_suite(
            _count_policy,
            split="test",
            domains=("film",),
            difficulties=("easy",),
            dataset_path=tampered_file,
        )

    malformed_gt_row = {
        **base_coords,
        "ground_truth": "not-a-mapping",
    }
    malformed_file = tmp_path / "malformed_gt.jsonl"
    malformed_file.write_text(json.dumps(malformed_gt_row) + "\n", encoding="utf-8")
    with pytest.raises(ValueError, match="ground_truth must be a mapping"):
        evaluate_policy_suite(
            _count_policy,
            split="test",
            domains=("film",),
            difficulties=("easy",),
            dataset_path=malformed_file,
        )
    assert policy_calls == 0
