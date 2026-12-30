"""End-to-end subprocess and direct tests for the `python -m navier.rlvr` CLI."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

from navier.rlvr.__main__ import main


def _run_cli(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-m", "navier.rlvr", *args],
        capture_output=True,
        text=True,
        check=False,
    )


def test_readme_six_domain_section_runs_as_printed(tmp_path: Path):
    readme = (Path(__file__).parents[1] / "README.md").read_text("utf-8")
    section = readme.split("## Install & Run All Six Domains in Two Minutes")[1].split("\n## ")[0]
    script, printed = (
        section.split(f"```{tag}\n")[1].split("```")[0] for tag in ("python", "text")
    )
    (tmp_path / "rollout.py").write_text(script, "utf-8")
    out = "".join(
        subprocess.run(
            [sys.executable, *args], cwd=tmp_path, capture_output=True, text=True, check=True
        ).stdout
        for args in (["rollout.py"], ["-m", "navier.rlvr", "audit", "rollout.jsonl"])
    )
    assert out == printed


def test_cli_export_eval_baseline_and_audit_end_to_end(tmp_path: Path):
    ds_dir = tmp_path / "dataset"
    exp = _run_cli(
        "export-splits",
        "--output-dir",
        str(ds_dir),
        "--train",
        "8",
        "--val",
        "4",
        "--test",
        "4",
        "--format",
        "verl",
        "--domains",
        "unit_sign",
        "residue_sign",
        "--difficulties",
        "easy",
    )
    assert exp.returncode == 0, exp.stderr
    manifest = json.loads(exp.stdout)
    assert manifest["format"] == "verl"
    test_jsonl = manifest["splits"]["test"]["path"]
    train_jsonl = manifest["splits"]["train"]["path"]
    val_jsonl = manifest["splits"]["validation"]["path"]

    ledger = tmp_path / "baseline_ledger.jsonl"
    ev = _run_cli(
        "eval-baseline",
        "--split",
        "test",
        "--domains",
        "unit_sign",
        "residue_sign",
        "--difficulties",
        "easy",
        "--dataset-path",
        test_jsonl,
        "--exclude-jsonl",
        train_jsonl,
        "--exclude-jsonl",
        val_jsonl,
        "--ledger",
        str(ledger),
        "--json",
    )
    assert ev.returncode == 0, ev.stderr
    report = json.loads(ev.stdout)
    assert report["overall"]["episodes"] == 4
    assert report["overall"]["settled_count"] == 4
    assert report["audit_passed"] == 4
    assert report["audit_failed"] == 0

    # Audit the generated ledger via CLI (human and JSON modes).
    aud = _run_cli("audit", str(ledger), "--expect-allow-probe", "true", "--json")
    assert aud.returncode == 0, aud.stderr
    aud_data = json.loads(aud.stdout)
    assert aud_data["total"] == 4
    assert aud_data["passed"] == 4
    assert aud_data["failed"] == 0

    # Tampering a reward inside the ledger must cause CLI `audit` to exit 1.
    tampered = tmp_path / "tampered.jsonl"
    lines = ledger.read_text(encoding="utf-8").splitlines()
    row0 = json.loads(lines[0])
    row0["reward"] = 999.0
    tampered.write_text("\n".join([json.dumps(row0), *lines[1:]]) + "\n", encoding="utf-8")

    aud_bad = _run_cli("audit", str(tampered), "--json")
    assert aud_bad.returncode == 1
    bad_data = json.loads(aud_bad.stdout)
    assert bad_data["failed"] == 1
    assert bad_data["passed"] == 3

    # Empty ledger must fail audit (exit 1), never silently pass.
    empty = tmp_path / "empty.jsonl"
    empty.write_text("", encoding="utf-8")
    aud_empty = _run_cli("audit", str(empty))
    assert aud_empty.returncode == 1

    # Evaluating train.jsonl while excluding train.jsonl must fail cleanly with exit 2.
    contaminated = _run_cli(
        "eval-baseline",
        "--split",
        "train",
        "--domains",
        "unit_sign",
        "residue_sign",
        "--difficulties",
        "easy",
        "--dataset-path",
        train_jsonl,
        "--exclude-jsonl",
        train_jsonl,
    )
    assert contaminated.returncode == 2
    assert "contamination" in contaminated.stderr


def test_cli_direct_main_error_handling(tmp_path: Path):
    # Invalid negative count returns exit code 2 cleanly.
    rc = main(
        [
            "export-splits",
            "--output-dir",
            str(tmp_path / "bad"),
            "--train",
            "-1",
            "--val",
            "1",
            "--test",
            "1",
        ]
    )
    assert rc == 2
    assert not (tmp_path / "bad").exists()

    # Markdown output path on eval-baseline succeeds cleanly.
    rc_md = main(
        [
            "eval-baseline",
            "--split",
            "test",
            "--domains",
            "residue_sign",
            "--difficulties",
            "easy",
            "--tasks-per-slot",
            "1",
        ]
    )
    assert rc_md == 0

    # Conflicting task_id_hex inside --exclude-jsonl must fail cleanly with exit 2.
    bad_excl = tmp_path / "bad_excl.jsonl"
    bad_excl.write_text(
        json.dumps({"task_id_hex": "aa", "ground_truth": {"task_id_hex": "bb"}}) + "\n",
        encoding="utf-8",
    )
    rc_excl = main(
        [
            "eval-baseline",
            "--split",
            "test",
            "--domains",
            "residue_sign",
            "--difficulties",
            "easy",
            "--tasks-per-slot",
            "1",
            "--exclude-jsonl",
            str(bad_excl),
        ]
    )
    assert rc_excl == 2


def test_cli_review_regressions(tmp_path: Path, monkeypatch):
    import pytest

    from navier.rlvr import generate_task_spec, run_interactive_episode, write_trajectories_jsonl
    import navier.rlvr.__main__ as cli_mod

    # 1. --ledger colliding with --dataset-path or --exclude-jsonl fails with exit 2 and leaves
    #    both input files untouched.
    ds_dir = tmp_path / "collide_ds"
    assert (
        main(
            [
                "export-splits",
                "--output-dir",
                str(ds_dir),
                "--train",
                "2",
                "--val",
                "2",
                "--test",
                "2",
                "--domains",
                "residue_sign",
                "--difficulties",
                "easy",
            ]
        )
        == 0
    )
    man = json.loads((ds_dir / "manifest.json").read_text(encoding="utf-8"))
    test_p = Path(man["splits"]["test"]["path"])
    train_p = Path(man["splits"]["train"]["path"])
    orig_test = test_p.read_bytes()
    orig_train = train_p.read_bytes()

    rc_col_ds = _run_cli(
        "eval-baseline",
        "--split",
        "test",
        "--dataset-path",
        str(test_p),
        "--ledger",
        str(test_p),
    )
    assert rc_col_ds.returncode == 2
    assert test_p.read_bytes() == orig_test

    rc_col_ex = _run_cli(
        "eval-baseline",
        "--split",
        "test",
        "--domains",
        "residue_sign",
        "--difficulties",
        "easy",
        "--tasks-per-slot",
        "1",
        "--exclude-jsonl",
        str(train_p),
        "--ledger",
        str(train_p),
    )
    assert rc_col_ex.returncode == 2
    assert train_p.read_bytes() == orig_train

    # 2. Exclusion loader: oversized ID, non-hex ID, duplicate JSON keys, and aggregate byte cap.
    oversized_id_f = tmp_path / "oversized_id.jsonl"
    oversized_id_f.write_text(json.dumps({"task_id_hex": "aa" * 33_000}) + "\n", encoding="utf-8")
    with pytest.raises(ValueError, match="exceeds"):
        cli_mod._load_excluded_task_ids([str(oversized_id_f)])

    non_hex_f = tmp_path / "non_hex.jsonl"
    non_hex_f.write_text(json.dumps({"task_id_hex": "not-hex!"}) + "\n", encoding="utf-8")
    with pytest.raises(ValueError, match="canonical even-length lowercase hex"):
        cli_mod._load_excluded_task_ids([str(non_hex_f)])

    dup_key_f = tmp_path / "dup_key.jsonl"
    dup_key_f.write_text('{"task_id_hex": "0011", "task_id_hex": "2233"}\n', encoding="utf-8")
    with pytest.raises(ValueError, match="duplicate JSON object key"):
        cli_mod._load_excluded_task_ids([str(dup_key_f)])

    f1 = tmp_path / "agg1.jsonl"
    f2 = tmp_path / "agg2.jsonl"
    f1.write_text(json.dumps({"task_id_hex": "aa" * 32}) + "\n", encoding="utf-8")
    f2.write_text(json.dumps({"task_id_hex": "bb" * 32}) + "\n", encoding="utf-8")
    monkeypatch.setattr(cli_mod, "_MAX_EXCLUDE_BYTES", 80)
    with pytest.raises(ValueError, match="aggregate excluded ID bytes"):
        cli_mod._load_excluded_task_ids([str(f1), str(f2)])
    monkeypatch.undo()

    # 3. --relaxed-parse-errors accepts an otherwise valid omitted-raw_action parse-error turn
    #    while still rejecting a forged retained parse error.
    spec = generate_task_spec("residue_sign", "test", "easy", 0)
    traj = run_interactive_episode(
        spec,
        lambda _p, _h: "x" * (1_048_576 + 16),  # oversized -> parse_error, raw_action not retained
        max_turns=1,
    )
    assert traj.turns[0].raw_action_retained is False
    omitted_ledger = tmp_path / "omitted.jsonl"
    write_trajectories_jsonl(omitted_ledger, [traj])

    assert _run_cli("audit", str(omitted_ledger)).returncode == 1
    assert _run_cli("audit", str(omitted_ledger), "--relaxed-parse-errors").returncode == 0

    forged_retained = traj.to_dict()
    forged_retained["turns"][0]["raw_action"] = {
        "claimed_sign": "positive",
        "scale": "product",
        "schedule": [[3, 1]],
    }
    forged_retained["turns"][0]["raw_action_retained"] = True
    forged_ledger = tmp_path / "forged_retained.jsonl"
    forged_ledger.write_text(json.dumps(forged_retained) + "\n", encoding="utf-8")
    assert _run_cli("audit", str(forged_ledger), "--relaxed-parse-errors").returncode == 1

    # 4. Human-readable stderr escapes control characters and ANSI escapes in untrusted task_id_hex.
    ctrl_row = traj.to_dict()
    ctrl_row["task_id_hex"] = "evil\nFAKE PASS\x1b[31m"
    ctrl_ledger = tmp_path / "ctrl.jsonl"
    ctrl_ledger.write_text(json.dumps(ctrl_row) + "\n", encoding="utf-8")
    aud_ctrl = _run_cli("audit", str(ctrl_ledger))
    assert aud_ctrl.returncode == 1
    assert "\x1b" not in aud_ctrl.stderr
    assert "\\nFAKE PASS\\u001b[31m" in aud_ctrl.stderr
    assert all(not ln.startswith("FAKE PASS") for ln in aud_ctrl.stderr.splitlines())

    # 5. Hard residue_sign baseline and unreduced-denominator train/easy/index=0 settle cleanly.
    ev_hard = _run_cli(
        "eval-baseline",
        "--split",
        "test",
        "--domains",
        "residue_sign",
        "--difficulties",
        "hard",
        "--tasks-per-slot",
        "2",
        "--json",
    )
    assert ev_hard.returncode == 0, ev_hard.stderr
    hard_rep = json.loads(ev_hard.stdout)
    assert hard_rep["overall"]["settled_count"] == 2

    train_easy_0 = generate_task_spec("residue_sign", "train", "easy", 0)
    traj_te0 = run_interactive_episode(train_easy_0, cli_mod.baseline_prompt_policy, max_turns=2)
    assert traj_te0.settled is True
    assert traj_te0.reward == 1.0


def test_quickstart_example_runs_cleanly():
    example_path = Path(__file__).resolve().parent.parent / "examples" / "rlvr_trl_verl_quickstart.py"
    res = subprocess.run(
        [sys.executable, str(example_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0, res.stderr
    assert "TRL batch scored:" in res.stdout
    assert "verl compute_score" in res.stdout
    assert "Zero-trust ledger audit:" in res.stdout
    assert "Tamper check caught forged row 0:" in res.stdout


def test_benchmark_film_native_and_e2e_certification_parity():
    import importlib.util

    bench_path = Path(__file__).resolve().parent.parent / "examples" / "rlvr_benchmark.py"
    spec = importlib.util.spec_from_file_location("rlvr_benchmark", bench_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    row = mod._bench_batch("film", 2, 2, 2, 1)
    assert row["total"] == 4
    assert row["settled"] == 4
    assert row["native_settled"] == 4
