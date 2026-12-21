"""End-to-end zero-dependency RLVR quickstart for HuggingFace TRL and `verl`.

Demonstrates:
1. Atomic, strictly disjoint train/validation/test JSONL split export (`trl` and `verl` layouts).
2. Zero-trust reward scoring through `NavierRewardFunction` (TRL `GRPOTrainer` drop-in)
   and `verl_compute_score` (`verl` `compute_score` drop-in).
3. Interactive multi-turn evaluation with a prompt-only policy, private-snapshot
   ledger auditing, and tamper detection.

Run from `py/`:
    uv run --no-editable python examples/rlvr_trl_verl_quickstart.py
"""

from __future__ import annotations

import json
from pathlib import Path
import tempfile

from navier import ActionGapGrader, BarrierWidthGrader, BinaryVerdictGrader
from navier.rlvr import (
    NavierRewardFunction,
    audit_jsonl_file,
    evaluate_policy_suite,
    export_train_val_test_splits,
    resolve_task_coords,
    verl_compute_score,
)
from navier.rlvr.__main__ import baseline_prompt_policy


def main() -> None:
    with tempfile.TemporaryDirectory(prefix="navier_rlvr_demo_") as tmp:
        root = Path(tmp)

        # 1. Export strictly disjoint TRL and verl splits with SHA-256 manifests.
        trl_manifest = export_train_val_test_splits(
            root / "trl_dataset",
            train_count=12,
            val_count=6,
            test_count=6,
            domains=("unit_sign", "residue_sign", "film"),
            difficulties=("easy",),
            record_format="trl",
        )
        verl_manifest = export_train_val_test_splits(
            root / "verl_dataset",
            train_count=12,
            val_count=6,
            test_count=6,
            domains=("unit_sign", "residue_sign"),
            difficulties=("easy",),
            record_format="verl",
        )
        print(
            f"Exported TRL generation {trl_manifest['generation']} "
            f"(test={trl_manifest['splits']['test']['count']})"
        )

        # 2. Score a flat TRL batch using NavierRewardFunction (reconciles flat columns + ground_truth).
        trl_rows = [
            json.loads(line)
            for line in Path(trl_manifest["splits"]["test"]["path"])
            .read_text(encoding="utf-8")
            .splitlines()
        ]
        completions = [baseline_prompt_policy(row["prompt"], ()) for row in trl_rows]
        reward_fn = NavierRewardFunction(
            grader=BinaryVerdictGrader(settled_reward=1.0),
            action_grader=ActionGapGrader(),
            barrier_grader=BarrierWidthGrader(),
        )
        rewards = reward_fn(
            completions,
            domain=[r["domain"] for r in trl_rows],
            split=[r["split"] for r in trl_rows],
            difficulty=[r["difficulty"] for r in trl_rows],
            index=[r["index"] for r in trl_rows],
            seed=[r["seed"] for r in trl_rows],
            task_id_hex=[r["task_id_hex"] for r in trl_rows],
            ground_truth=[r["ground_truth"] for r in trl_rows],
        )
        assert len(rewards) == len(trl_rows)
        assert reward_fn.last_metrics is not None
        print(
            f"TRL batch scored: n={reward_fn.last_metrics.num_completions}, "
            f"mean_reward={reward_fn.last_metrics.mean_reward:.3f}, "
            f"pass_rate={reward_fn.last_metrics.pass_rate:.1%}"
        )

        # 3. Score a verl record via verl_compute_score (reconciles reward_model.ground_truth + extra_info).
        verl_rows = [
            json.loads(line)
            for line in Path(verl_manifest["splits"]["test"]["path"])
            .read_text(encoding="utf-8")
            .splitlines()
        ]
        sample = next(r for r in verl_rows if r["data_source"] == "navier/residue_sign")
        user_prompt = sample["prompt"][-1]["content"]
        verl_out = verl_compute_score(
            sample["data_source"],
            baseline_prompt_policy(user_prompt, ()),
            sample["reward_model"]["ground_truth"],
            extra_info=sample["extra_info"],
        )
        spec = resolve_task_coords(sample["reward_model"]["ground_truth"])
        assert verl_out["settled"] is True and verl_out["task_id_hex"] == spec.task_id_hex
        print(
            f"verl compute_score ({sample['data_source']}): "
            f"score={verl_out['score']:.3f}, settled={verl_out['settled']}"
        )

        # 4. Evaluate held-out verl test split interactively and verify zero-trust ledger audit.
        train_ids = {
            json.loads(ln)["reward_model"]["ground_truth"]["task_id_hex"]
            for ln in Path(verl_manifest["splits"]["train"]["path"])
            .read_text(encoding="utf-8")
            .splitlines()
        }
        val_ids = {
            json.loads(ln)["reward_model"]["ground_truth"]["task_id_hex"]
            for ln in Path(verl_manifest["splits"]["validation"]["path"])
            .read_text(encoding="utf-8")
            .splitlines()
        }
        ledger = root / "eval_ledger.jsonl"
        report = evaluate_policy_suite(
            baseline_prompt_policy,
            split="test",
            domains=("unit_sign", "residue_sign"),
            difficulties=("easy",),
            dataset_path=verl_manifest["splits"]["test"]["path"],
            exclude_task_ids=train_ids | val_ids,
            max_turns=4,
            ledger_path=ledger,
            audit_ledger=True,
        )
        assert report.audit_failed == 0 and report.audit_passed == report.overall.episodes
        print()
        print(report.to_markdown())

        # 5. Demonstrate zero-trust tamper detection on the exported trajectory ledger.
        lines = ledger.read_text(encoding="utf-8").splitlines()
        forged_row = json.loads(lines[0])
        forged_row["reward"] = 999.0
        forged_ledger = root / "forged_ledger.jsonl"
        forged_ledger.write_text(
            "\n".join([json.dumps(forged_row), *lines[1:]]) + "\n", encoding="utf-8"
        )
        audit_results = audit_jsonl_file(forged_ledger)
        assert not audit_results[0].ok
        print(f"\nTamper check caught forged row 0: {audit_results[0].mismatch_reason}")


if __name__ == "__main__":
    main()
