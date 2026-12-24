"""Runs the benchmark driver at a small size, and plants faults its checks must report."""

import importlib.util
import json
from pathlib import Path
import subprocess
import sys

import pytest

from navier.rlvr import ALL_DIFFICULTIES, ALL_DOMAINS, generate_task_spec, task_coords_dict

DRIVER = Path(__file__).resolve().parents[1] / "benchmarks" / "rlvr_suite.py"


def load_driver():
    spec = importlib.util.spec_from_file_location("rlvr_suite", DRIVER)
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    return driver


def run_suite(out: Path, *, train: int):
    sizes = ["--train", str(train), "--validation", "1", "--test", "1", "--repeats", "1", "--sweep", "8"]
    # `-O` strips `assert`, which no check may rely on. The timeout only stops a hang.
    run = subprocess.run(
        [sys.executable, "-O", str(DRIVER), *sizes, "--json", str(out)],
        capture_output=True,
        text=True,
        check=False,
        timeout=900,
    )
    assert out.exists(), run.stdout + run.stderr
    return run, json.loads(out.read_text("utf-8"))


def test_suite_settles_audits_and_scores_every_domain(tmp_path: Path):
    run, result = run_suite(tmp_path / "result.json", train=2)
    assert run.returncode == 0, run.stdout + run.stderr
    assert result["failures"] == []
    assert tuple(result["domains"]) == ALL_DOMAINS
    for domain in result["domains"].values():
        assert domain["settled"] == domain["episodes"] == len(ALL_DIFFICULTIES)
    # Of 3 splits x 8 indices, one hard task turns up in two splits.
    assert result["domains"]["observation"]["index_sweep"]["easy"] == {"distinct": 24, "shared": 0}
    assert result["domains"]["observation"]["index_sweep"]["hard"] == {"distinct": 23, "shared": 1}


def test_suite_refuses_a_slot_with_too_few_distinct_tasks(tmp_path: Path):
    # Hard `observation` has 144 distinct tasks, so another slot fills in for the 145th.
    run, result = run_suite(tmp_path / "result.json", train=145)
    assert run.returncode == 1, run.stdout + run.stderr
    assert result["domains"] == {}
    assert any(failure.startswith("train:") and "observation/hard" in failure for failure in result["failures"])


def test_check_splits_reports_swapped_files_and_a_task_from_another_split(tmp_path: Path):
    driver = load_driver()
    counts = dict.fromkeys(driver.SPLITS, 1)
    trl, verl = (driver.export(tmp_path / layout, layout, counts)[1] for layout in ("trl", "verl"))

    def failures(trl, verl):
        checks = driver.Checks()
        driver.check_splits(trl, verl, counts, checks)
        return checks.failures

    swap = {"train": "train", "validation": "test", "test": "validation"}
    swapped = ({split: rows[source] for split, source in swap.items()} for rows in (trl, verl))
    assert failures(*swapped) == [f"{split}: holds tasks of another split" for split in ("validation", "test")]
    # The generator gives these two indices one task, so only the coordinates tell them apart.
    here, there = (generate_task_spec("observation", *at) for at in (("test", "hard", 2), ("train", "hard", 58)))
    assert here.task_id_hex == there.task_id_hex
    row = next(i for i, r in enumerate(trl["test"]) if (r["domain"], r["difficulty"]) == ("observation", "hard"))
    trl["test"][row]["ground_truth"] = task_coords_dict(here)
    verl["test"][row]["reward_model"]["ground_truth"] = task_coords_dict(there)
    assert failures(trl, verl) == ["test: TRL and verl tasks differ"]


LEDGER_FAULTS = ("repeats one episode", "holds unsettled episodes", "holds shorter solutions", "ends in a corrupt line")
AUDIT_FAULTS = {
    "names one episode throughout": lambda audits: audits[:1] * len(audits),
    "names an extra episode": lambda audits: audits + audits[-1:],
}


@pytest.mark.parametrize("fault", (*LEDGER_FAULTS, *AUDIT_FAULTS))
def test_a_ledger_or_audit_of_the_wrong_episodes_is_reported(tmp_path: Path, monkeypatch, fault: str):
    driver = load_driver()
    counts = dict.fromkeys(driver.SPLITS, 1)
    layouts = [driver.export(tmp_path / layout, layout, counts)[1]["test"] for layout in ("trl", "verl")]
    film = [[row for row in rows if row["data_source"] == "navier/film"] for rows in layouts]
    honest = driver.write_trajectories_jsonl

    def writes_wrong(path, episodes):
        if fault == "repeats one episode":
            return honest(path, episodes[:1] * len(episodes))
        if fault == "ends in a corrupt line":
            written = honest(path, episodes)
            with path.open("ab") as ledger:
                ledger.write(b"\xff\n")
            return written
        specs = [driver.resolve_task_coords(row["ground_truth"]) for row in film[0]]
        says = driver.solution if fault == "holds shorter solutions" else lambda _: None
        play = driver.run_interactive_episode
        others = [play(spec, lambda *_: driver.reply(says(spec)), max_turns=1) for spec in specs]
        if fault == "holds shorter solutions":  # Same tasks, same rewards: only the turns give them away.
            assert [(e.task_id_hex, e.reward) for e in others] == [(e.task_id_hex, e.reward) for e in episodes]
        return honest(path, others)

    if fault in LEDGER_FAULTS:
        monkeypatch.setattr(driver, "write_trajectories_jsonl", writes_wrong)
    else:
        audit = driver.audit_jsonl_file
        monkeypatch.setattr(driver, "audit_jsonl_file", lambda path: AUDIT_FAULTS[fault](audit(path)))
    checks = driver.Checks()
    assert driver.run_domain("film", *film, tmp_path, 1, checks)
    assert len(checks.failures) == 1
    assert checks.failures[0].startswith("film: the audit does not bear out the episodes played")


def test_timing_survives_a_coarse_clock_and_leaves_out_cleanup(monkeypatch):
    driver = load_driver()
    tick, cost = 15_625_000, 1_000_000
    now = 0

    class Result:
        def __del__(self):
            nonlocal now
            now += 2 * cost

    def work(_):
        nonlocal now
        now += cost
        return Result()

    monkeypatch.setattr(driver.time, "process_time_ns", lambda: now // tick * tick)
    spent, results = driver.cpu_ns(work)
    assert spent == pytest.approx(cost, rel=0.35) and len(results) > 50
