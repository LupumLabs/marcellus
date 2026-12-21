"""Reproducible GIL-free batch verification and `env.fork()` throughput benchmark.

Measures median throughput over repeated trials across Navier's RLVR domains for
single-worker (`max_workers=1`) vs parallel native Rust worker pools, plus
deterministic `env.fork()` branching throughput for tree search.

Run from `py/`:
    uv run --no-editable python examples/rlvr_benchmark.py
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import os
import statistics
import time
from typing import Any

import navier
from navier.rlvr import generate_task_spec, parse_action, score_group_rollouts

_CRT_PRIMES = (4_611_686_018_427_387_847, 4_611_686_018_427_387_817)


def _serialize_exact(v: Any) -> Any:
    if isinstance(v, Fraction):
        return str(v.numerator) if v.denominator == 1 else f"{v.numerator}/{v.denominator}"
    if isinstance(v, list):
        return [_serialize_exact(x) for x in v]
    if isinstance(v, dict):
        return {k: _serialize_exact(val) for k, val in v.items()}
    return v


def _crt_schedule(moduli: tuple[int, int]) -> list[list[int]]:
    p0, p1 = moduli
    return [[p0, pow(p1 % p0, -1, p0)], [p1, pow(p0 % p1, -1, p1)]]


def _build_groups(domain: str, n_tasks: int, n_cands: int) -> list[tuple[Any, list[str]]]:
    specs = []
    idx = 0
    while len(specs) < n_tasks:
        spec = generate_task_spec(domain, "train", "easy", idx)  # type: ignore[arg-type]
        idx += 1
        if domain == "unit_sign" and spec.metadata.get("family") != "positive_margin":
            continue
        specs.append(spec)

    sched = _crt_schedule(_CRT_PRIMES)
    groups: list[tuple[Any, list[str]]] = []
    for s in specs:
        if domain == "unit_sign":
            leaves = [[lf.depth, lf.index] for lf in navier.propose_unit_sign_leaves(s.task.coeffs)]
            act = json.dumps(
                {
                    "kind": "subdivision",
                    "scale": 1,
                    "root": [1],
                    "factor": s.task.coeffs,
                    "leaves": leaves,
                }
            )
        elif domain == "film":
            w = s.metadata["reference_wind_drift"]
            act = json.dumps([w] * s.task.horizon_ticks)
        elif domain == "residue_sign":
            act = json.dumps(
                {
                    "claimed_sign": s.metadata["expected_sign"],
                    "scale": s.metadata["common_scale"],
                    "schedule": sched,
                }
            )
        elif domain == "barrier":
            rp = s.metadata["reference_pair"]
            act = json.dumps(
                [
                    {
                        "kind": "submit_pair",
                        "upper_deficit": _serialize_exact(rp["upper_deficit"]),
                        "lower_deficit": _serialize_exact(rp["lower_deficit"]),
                    },
                    {"kind": "finish"},
                ]
            )
        else:
            raise ValueError(f"unsupported benchmark domain {domain!r}")
        groups.append((s, [act] * n_cands))
    return groups


def _bench_batch(domain: str, n_tasks: int, n_cands: int, workers: int, trials: int) -> dict[str, Any]:
    groups = _build_groups(domain, n_tasks, n_cands)
    total = n_tasks * n_cands

    # Use matching domain budgets across native and end-to-end paths (omitting explicit
    # budget uses each environment's native default, matching `score_group_rollouts`).
    from navier.rlvr.grpo import _DEFAULT_BUDGETS

    domain_budget = _DEFAULT_BUDGETS[domain]  # type: ignore[index]
    native_items = [
        (spec.task, parse_action(domain, cand), domain_budget)  # type: ignore[arg-type]
        for spec, cands in groups
        for cand in cands
    ]

    def _run_native(max_workers: int) -> list[dict[str, Any]]:
        if domain == "unit_sign":
            return navier.verify_unit_sign_batch(native_items, max_workers=max_workers)
        if domain == "film":
            return navier.evaluate_film_batch(native_items, max_workers=max_workers)
        if domain == "residue_sign":
            return navier.verify_residue_sign_batch(native_items, max_workers=max_workers)
        if domain == "barrier":
            return navier.evaluate_barrier_batch(native_items, max_workers=max_workers)
        raise ValueError(f"unsupported benchmark domain {domain!r}")

    # Warm up and assert native vs end-to-end settlement parity before timing.
    native_1_res = _run_native(1)
    native_w_res = _run_native(workers)
    e2e_res = score_group_rollouts(groups, budget=domain_budget, max_workers=workers)

    native_1_settled = sum(1 for r in native_1_res if r["status"] == "settled")
    native_w_settled = sum(1 for r in native_w_res if r["status"] == "settled")
    settled = sum(1 for g in e2e_res for c in g.candidates if c.settled)
    if not (native_1_settled == native_w_settled == settled == total):
        raise RuntimeError(
            f"{domain} parity mismatch: native_1={native_1_settled}, "
            f"native_w={native_w_settled}, e2e={settled}, total={total}"
        )

    n1_samples: list[float] = []
    nw_samples: list[float] = []
    e2e_samples: list[float] = []
    for _ in range(trials):
        t0 = time.perf_counter()
        _run_native(1)
        n1_samples.append(time.perf_counter() - t0)

        t0 = time.perf_counter()
        _run_native(workers)
        nw_samples.append(time.perf_counter() - t0)

        t0 = time.perf_counter()
        score_group_rollouts(groups, budget=domain_budget, max_workers=workers)
        e2e_samples.append(time.perf_counter() - t0)

    med_n1 = statistics.median(n1_samples)
    med_nw = statistics.median(nw_samples)
    med_e2e = statistics.median(e2e_samples)
    return {
        "domain": domain,
        "total": total,
        "settled": settled,
        "native_settled": native_w_settled,
        "native_1w": total / med_n1,
        "native_nw": total / med_nw,
        "speedup": med_n1 / med_nw,
        "e2e_nw": total / med_e2e,
    }


def _bench_fork(label: str, env: Any, count: int, trials: int) -> float:
    samples: list[float] = []
    for _ in range(trials):
        t0 = time.perf_counter()
        for _ in range(count):
            _ = env.fork()
        samples.append(time.perf_counter() - t0)
    return count / statistics.median(samples)


def main() -> None:
    parser = argparse.ArgumentParser(description="Benchmark Navier RLVR batching and env.fork().")
    parser.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 4))
    parser.add_argument("--trials", type=int, default=3)
    args = parser.parse_args()

    workers = max(1, args.workers)
    trials = max(1, args.trials)
    print(f"Host logical CPUs: {os.cpu_count() or 'unknown'} | workers={workers} | trials={trials}")
    print()
    print(
        f"| Domain | Batch | Settled | Native 1w (verif/s) | Native {workers}w (verif/s) "
        f"| Native Speedup | End-to-End {workers}w (verif/s) |"
    )
    print("| --- | ---: | ---: | ---: | ---: | ---: | ---: |")
    for domain, n_tasks, n_cands in (
        ("unit_sign", 32, 8),
        ("film", 32, 8),
        ("residue_sign", 32, 8),
        ("barrier", 12, 4),
    ):
        row = _bench_batch(domain, n_tasks, n_cands, workers, trials)
        print(
            f"| `{row['domain']}` | {row['total']} | {row['settled']} | "
            f"{row['native_1w']:,.1f} | {row['native_nw']:,.1f} | {row['speedup']:.2f}x | "
            f"{row['e2e_nw']:,.1f} |"
        )

    print()
    film_env = navier.FilmEnv(generate_task_spec("film", "test", "easy", 0).task)
    barrier_env = navier.BarrierEnv(generate_task_spec("barrier", "test", "easy", 0).task)
    unit_env = navier.UnitSignEnv(generate_task_spec("unit_sign", "test", "easy", 0).task)
    print("| Environment | `env.fork()` throughput |")
    print("| --- | ---: |")
    for label, env in (
        ("UnitSignEnv", unit_env),
        ("FilmEnv", film_env),
        ("BarrierEnv", barrier_env),
    ):
        rate = _bench_fork(label, env, 20_000, trials)
        print(f"| `{label}` | {rate:,.0f} forks/s |")


if __name__ == "__main__":
    main()
