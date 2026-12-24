"""Reproducible benchmark of the six `navier.rlvr` domains: export, rollout, audit, reward.

Solves every held-out task from reference solutions, so it measures the
environments and not a policy. A reference settles its task but need not be the
best answer: `action` and `barrier` pay more for tighter certificates, so their
mean rewards are not ceilings. The `barrier` mean also mixes task families of
very different reference rewards. Timings are CPU time, averaged over batches of at
least `TIMED_NS`. Step and audit rates are medians over repeats; grade times are
quantiles over tasks, one batch each.

A failed check exits nonzero. The checks tie the numbers to the right tasks:
splits are disjoint and full, both layouts name the same test tasks, each one
settled, and the audit and both adapters agree on what it earned. They trust the
library otherwise. Row layout, ledger tampering and unpaid replies are tested in
`py/tests`, not here.

The reward section calls `NavierRewardFunction` and `verl_compute_score` as TRL
and verl call them, on rows of the exported datasets. It exercises the adapters'
call contracts, not a live TRL or verl trainer.

Run from `py/`:
    uv run --no-editable python benchmarks/rlvr_suite.py --json result.json
"""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Callable
import hashlib
from importlib.metadata import version
from itertools import chain, combinations, product, zip_longest
import json
from pathlib import Path
import platform
from statistics import fmean, median, quantiles
import sys
import tempfile
import time
from typing import Any

import navier
from navier.rlvr import (
    ALL_DIFFICULTIES,
    ALL_DOMAINS,
    NavierRewardFunction,
    TaskSpec,
    apply_parsed_action,
    audit_jsonl_file,
    export_train_val_test_splits,
    generate_task_spec,
    make_env,
    parse_action,
    resolve_task_coords,
    run_interactive_episode,
    task_coords_dict,
    verl_compute_score,
    write_trajectories_jsonl,
)

SPLITS: tuple[Any, ...] = ("train", "validation", "test")
SLOTS = len(ALL_DOMAINS) * len(ALL_DIFFICULTIES)
CRT_PRIMES = (4_611_686_018_427_387_847, 4_611_686_018_427_387_817)
TIMED_NS = 50_000_000  # Several ticks of even a 16 ms clock.
MALFORMED = '```json\n{"kind": 0.5}\n```'

Row = dict[str, Any]
Rows = dict[str, list[Row]]  # By split.


class Checks:
    """Counts the checks that held and keeps the ones that did not."""

    def __init__(self) -> None:
        self.passed = 0
        self.failures: list[str] = []

    def require(self, held: bool, failure: str) -> None:
        if held:
            self.passed += 1
        else:
            self.failures.append(failure)


def solution(spec: TaskSpec) -> Any:
    """An action that settles `spec` in one reply."""
    hints = spec.metadata
    if spec.domain == "unit_sign":
        return navier.reference_unit_sign_action(spec.seed, spec.difficulty)
    if spec.domain == "action":
        return navier.reference_action_steps(spec.seed, spec.difficulty)
    if spec.domain == "film":
        return {"wind_drifts": [hints["reference_wind_drift"]] * spec.task.horizon_ticks}
    if spec.domain == "residue_sign":
        p, q = CRT_PRIMES
        schedule = [[p, pow(q, -1, p)], [q, pow(p, -1, q)]]
        return {"claimed_sign": hints["expected_sign"], "scale": hints["common_scale"], "schedule": schedule}
    if spec.domain == "observation":
        return navier.reference_observation_action(spec.seed, spec.difficulty)
    return [{"kind": "submit_pair", **hints["reference_pair"]}, {"kind": "finish"}]


def refusable(spec: TaskSpec) -> Any:
    """A well-formed action that `spec` refuses."""
    if spec.domain == "unit_sign":
        return {"kind": "subdivision", "scale": 1, "root": [1], "factor": spec.task.coeffs, "leaves": []}
    if spec.domain == "film":
        return {"kind": "step", "wind_drift": spec.task.wind_bounds[1] + 1}
    if spec.domain == "residue_sign":
        honest = solution(spec)
        return honest | {"claimed_sign": "positive" if honest["claimed_sign"] == "zero" else "zero"}
    if spec.domain == "observation":
        honest = solution(spec)
        return honest | {"primal": [honest["primal"][0] + 1, *honest["primal"][1:]]}
    return {"kind": "finish"}  # Nothing is certified yet.


def reply(action: Any) -> str:
    """Render `action` as a model would; `str` writes a `Fraction` as `num/den`."""
    return f"```json\n{json.dumps(action, default=str)}\n```"


def cpu_ns(work: Callable[[Any], Any], prepare: Callable[[], Any] = lambda: None) -> tuple[float, list[Any]]:
    """CPU time of one `work(prepare())` and what every run returned, `prepare` untimed."""
    runs, results = 1, []
    while True:
        results.clear()  # Untimed: freeing the last batch is not this one's work.
        prepared = [prepare() for _ in range(runs)]
        begin = time.process_time_ns()
        results = [work(item) for item in prepared]
        spent = time.process_time_ns() - begin
        if spent >= TIMED_NS:
            return spent / runs, results
        runs *= 2


def export(folder: Path, record_format: Any, counts: dict[str, int]) -> tuple[Row, Rows]:
    """Export all three splits; return their digests and the rows read back from disk."""
    train, val, test = (counts[split] * SLOTS for split in SPLITS)
    splits = export_train_val_test_splits(
        folder, train_count=train, val_count=val, test_count=test, record_format=record_format
    )["splits"]
    files = {split: Path(splits[split]["path"]).read_bytes() for split in SPLITS}
    rows = {split: [json.loads(line) for line in data.splitlines()] for split, data in files.items()}
    return {split: hashlib.sha256(data).hexdigest() for split, data in files.items()}, rows


def check_splits(trl: Rows, verl: Rows, counts: dict[str, int], checks: Checks) -> None:
    ids = {}
    for split in SPLITS:
        # Regenerates each task from its coordinates and refuses any that disagree.
        specs = [resolve_task_coords(row["ground_truth"]) for row in trl[split]]
        others = [resolve_task_coords(row["reward_model"]["ground_truth"]) for row in verl[split]]
        ids[split] = [spec.task_id_hex for spec in specs]
        same = [*map(task_coords_dict, specs)] == [*map(task_coords_dict, others)]
        checks.require(same, f"{split}: TRL and verl tasks differ")
        checks.require(all(spec.split == split for spec in specs), f"{split}: holds tasks of another split")
        # The sampler fills in for a slot that has run out of distinct tasks.
        drawn = Counter((spec.domain, spec.difficulty) for spec in specs)
        uneven = {f"{d}/{level}": drawn[d, level] for d, level in product(ALL_DOMAINS, ALL_DIFFICULTIES)}
        uneven = {slot: n for slot, n in uneven.items() if n != counts[split]}
        checks.require(not uneven, f"{split}: wanted {counts[split]} tasks in every slot, got {uneven}")
        checks.require(len(set(ids[split])) == len(specs), f"{split}: repeated task ids")
    for a, b in combinations(SPLITS, 2):
        checks.require(set(ids[a]).isdisjoint(ids[b]), f"{a} and {b} share task ids")


def index_sweep(domain: Any, size: int) -> Row:
    """Ids that indices `0..size` of the three splits share when no exporter removes repeats.

    A property of the generators, not of the exported datasets: those are disjoint.
    """
    out: Row = {}
    for level in ALL_DIFFICULTIES:
        drawn = [{generate_task_spec(domain, s, level, i).task_id_hex for i in range(size)} for s in SPLITS]
        holders = Counter(chain(*drawn))
        out[level] = {"distinct": len(holders), "shared": sum(n > 1 for n in holders.values())}
    return out


def run_domain(domain: Any, trl: list[Row], verl: list[Row], folder: Path, repeats: int, checks: Checks) -> Row | None:
    """Every check and timing of one domain, or `None` if a task has no reference to run."""
    specs = [resolve_task_coords(row["ground_truth"]) for row in trl]
    honest = []
    for spec in specs:
        try:
            honest.append(reply(solution(spec)))
        except Exception as error:
            checks.require(False, f"{domain}/{spec.difficulty}/test/{spec.index}: reference raised {error!r}")
    if len(honest) < len(specs):
        return None

    episodes = []
    for spec, last in zip(specs, honest, strict=True):
        script = (MALFORMED, reply(refusable(spec)), last)
        episode = run_interactive_episode(spec, lambda _, history: script[len(history)], max_turns=len(script))
        episodes.append(episode)
        outcomes = [turn.outcome for turn in episode.turns]
        held = episode.settled and len(outcomes) == 3 and outcomes[:2] == ["parse_error", "refused"]
        where = f"{domain}/{spec.difficulty}/test/{spec.index}"
        checks.require(held, f"{where}: {episode.final_status} after {outcomes}: {episode.turns[-1].feedback[:200]}")
    ledger = folder / f"{domain}.jsonl"
    write_trajectories_jsonl(ledger, episodes)
    audits = audit_jsonl_file(ledger)
    faults = [audit.mismatch_reason for audit in audits if not audit.ok]
    # Whole records, so a shorter episode of the same task and reward does not pass for the one played.
    records = [json.dumps(episode.to_dict(), sort_keys=True).encode() for episode in episodes]
    earned = [(spec.task_id_hex, "settled", episode.reward) for spec, episode in zip(specs, episodes, strict=True)]
    found = [(audit.task_id_hex, audit.verified_status, audit.verified_reward) for audit in audits]
    rows = zip_longest(records, ledger.read_bytes().splitlines(), earned, found)
    wrong = faults or [i for i, (played, kept, owed, paid) in enumerate(rows) if (played, owed) != (kept, paid)]
    checks.require(not wrong, f"{domain}: the audit does not bear out the episodes played: {wrong[:3]}")

    def score(row: Row, text: str) -> Row:
        return verl_compute_score(
            data_source=row["data_source"],
            solution_str=text,
            ground_truth=row["reward_model"]["ground_truth"],
            extra_info=row["extra_info"],
        )

    # TRL passes `prompts`, `completions` and every other column by keyword.
    columns = {key: [row[key] for row in trl] for key in trl[0] if key != "prompt"}
    paid = NavierRewardFunction()(prompts=[row["prompt"] for row in trl], completions=honest, **columns)
    scores = [score(row, text)["score"] for row, text in zip(verl, honest, strict=True)]
    rewards = [episode.reward for episode in episodes]
    checks.require(min(rewards) > 0, f"{domain}: a settled episode went unpaid")
    checks.require(paid == rewards, f"{domain}: TRL rewards differ from the audited ones")
    checks.require(scores == rewards, f"{domain}: verl rewards differ from the audited ones")

    actions = [parse_action(domain, text) for text in honest]

    def play(envs: list[Any]) -> list[Any]:
        for env, action in zip(envs, actions, strict=True):
            apply_parsed_action(domain, env, action)
        return envs

    step_rates, audit_rates = [], []
    for _ in range(repeats):
        spent, runs = cpu_ns(play, lambda: [make_env(spec) for spec in specs])
        checks.require(all(env.status == "settled" for env in chain(*runs)), f"{domain}: a timed task did not settle")
        step_rates.append(sum(env.usage.actions for env in runs[0]) * 1e9 / spent)
        spent, runs = cpu_ns(lambda _: audit_jsonl_file(ledger))
        checks.require(all(run == audits for run in runs), f"{domain}: a timed audit came out differently")
        audit_rates.append(len(episodes) * 1e9 / spent)
    grade_ms = []
    for row, text, reward in zip(verl, honest, rewards, strict=True):
        spent, runs = cpu_ns(lambda _: score(row, text)["score"])
        checks.require(set(runs) == {reward}, f"{domain}: a timed grade came out differently")
        grade_ms.append(spent / 1e6)
    indices = {level: [spec.index for spec in specs if spec.difficulty == level] for level in ALL_DIFFICULTIES}
    return {
        "test_tasks": {level: len(drawn) for level, drawn in indices.items()},
        "test_index_range": {level: [min(drawn), max(drawn) + 1] for level, drawn in indices.items()},
        "episodes": len(episodes),
        "settled": sum(episode.settled for episode in episodes),
        "mean_reward": fmean(rewards),
        "steps_per_second": median(step_rates),
        "grade_ms_median": median(grade_ms),
        "grade_ms_p95": quantiles(grade_ms, n=20, method="inclusive")[-1],
        "audits_per_second": median(audit_rates),
    }


def to_markdown(domains: Row, sweep: int) -> str:
    lines = [
        "| Domain | Settled | Mean reward | Steps/s | Grade ms, median | Grade ms, p95 | Audits/s "
        f"| Ids in several splits, first {sweep} indices, no exporter (easy, medium, hard) |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
    ]
    for domain, r in domains.items():
        swept = [r["index_sweep"][level] for level in ALL_DIFFICULTIES]
        shared = ", ".join(f"{ids['shared']} of {ids['distinct']}" for ids in swept)
        lines.append(
            f"| `{domain}` | {r['settled']} of {r['episodes']} | {r['mean_reward']:.4f} | {r['steps_per_second']:,.0f} "
            f"| {r['grade_ms_median']:.3f} | {r['grade_ms_p95']:.3f} | {r['audits_per_second']:,.0f} | {shared} |"
        )
    return "\n".join(lines)


def positive(text: str) -> int:
    if (value := int(text)) < 1:
        raise ValueError(text)
    return value


def main() -> int:
    parser = argparse.ArgumentParser(description="Benchmark the six navier.rlvr domains.")
    for split, count in zip(SPLITS, (60, 20, 20), strict=True):
        parser.add_argument(f"--{split}", type=positive, default=count, help="tasks per domain and difficulty")
    parser.add_argument("--repeats", type=positive, default=5, help="repeats of the step and audit timings")
    parser.add_argument("--sweep", type=positive, default=200, help="indices per split and difficulty in the id sweep")
    parser.add_argument("--json", type=Path, help="write the full result here")
    args = parser.parse_args()

    counts = {split: getattr(args, split) for split in SPLITS}
    checks, domains = Checks(), {}
    with tempfile.TemporaryDirectory(prefix="navier-rlvr-suite-") as tmp:
        folder = Path(tmp)
        trl_sha, trl = export(folder / "trl", "trl", counts)
        verl_sha, verl = export(folder / "verl", "verl", counts)
        check_splits(trl, verl, counts, checks)
        # Results on the wrong tasks would mislead, so none are produced.
        for domain in () if checks.failures else ALL_DOMAINS:
            picked = [i for i, row in enumerate(trl["test"]) if row["ground_truth"]["domain"] == domain]
            sides = ([rows["test"][i] for i in picked] for rows in (trl, verl))
            if ran := run_domain(domain, *sides, folder, args.repeats, checks):
                domains[domain] = ran | {"index_sweep": index_sweep(domain, args.sweep)}

    print(to_markdown(domains, args.sweep))
    print(f"\n{checks.passed} checks passed, {len(checks.failures)} failed")
    for failure in checks.failures:
        print(f"FAIL {failure}", file=sys.stderr)
    if args.json:
        result = {
            "navier": version("navier"),
            "python": platform.python_version(),
            "platform": platform.platform(),
            "clock": "time.process_time_ns",
            "repeats": args.repeats,
            "tasks_per_domain_and_difficulty": counts,
            "sweep_indices": args.sweep,
            "dataset_sha256": {"trl": trl_sha, "verl": verl_sha},
            "domains": domains,
            "checks_passed": checks.passed,
            "failures": checks.failures,
        }
        args.json.write_text(json.dumps(result, indent=2) + "\n", "utf-8")
    return 1 if checks.failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
