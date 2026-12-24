"""Command-line interface for `navier.rlvr` dataset export, baseline evaluation, and auditing.

Usage:
    python -m navier.rlvr export-splits --output-dir ./ds --train 60 --val 18 --test 18
    python -m navier.rlvr eval-baseline --split test --domains unit_sign residue_sign --ledger ./eval.jsonl
    python -m navier.rlvr audit ./eval.jsonl
"""

from __future__ import annotations

import argparse
from collections.abc import Mapping, Sequence
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import re
import sys
from typing import Any

from navier import ActionGapGrader, BarrierWidthGrader, BinaryVerdictGrader, WorkBudget
from navier.rlvr.audit import MAX_AUDIT_LINE_BYTES, audit_jsonl_file
from navier.rlvr.codec import ActionParseError, _parse_int_bounded
from navier.rlvr.curriculum import ALL_DIFFICULTIES, ALL_DOMAINS
from navier.rlvr.datasets import MAX_EXPORT_RECORDS, export_train_val_test_splits
from navier.rlvr.eval import evaluate_policy_suite

_CRT_PRIMES: tuple[int, int] = (4_611_686_018_427_387_847, 4_611_686_018_427_387_817)
_MAX_EXCLUDE_LINES: int = MAX_EXPORT_RECORDS * 2
_MAX_EXCLUDE_IDS: int = MAX_EXPORT_RECORDS
_MAX_EXCLUDE_ID_LEN: int = 65_536
_MAX_EXCLUDE_BYTES: int = 64 * 1024 * 1024
_CANONICAL_HEX_ID_RE = re.compile(r"\A(?:[0-9a-f]{2})+\Z")


def _crt_schedule(moduli: Sequence[int]) -> list[list[int]]:
    out: list[list[int]] = []
    for i, m in enumerate(moduli):
        cof = 1
        for j, other in enumerate(moduli):
            if i != j:
                cof = (cof * (other % m)) % m
        out.append([m, pow(cof, -1, m)])
    return out


def _eval_poly_rational(coeffs: Sequence[int], num: int, den: int) -> Fraction:
    u = Fraction(num, den)
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * u + c
    return acc


def _deflate_unit_boundary_roots(coeffs: Sequence[int]) -> tuple[int, int, list[int]]:
    """Factor out exact `u^left_order * (1 - u)^right_order` boundary roots."""
    factor = list(coeffs)
    left_order = 0
    while len(factor) > 1 and factor[0] == 0:
        left_order += 1
        factor = factor[1:]
    right_order = 0
    while len(factor) > 1 and sum(factor) == 0:
        q: list[int] = []
        acc = 0
        for c in factor[:-1]:
            acc += c
            q.append(acc)
        if acc + factor[-1] != 0:
            break
        right_order += 1
        factor = q
    return (left_order, right_order, factor)


def baseline_prompt_policy(prompt: str, history: tuple[str, ...]) -> str:
    """Zero-cheat deterministic baseline policy operating strictly on prompt and feedback text.

    Implements prompt-only solvers/heuristics for `residue_sign`, `unit_sign`,
    `film`, and probe-enabled `barrier`; emits `{}` for `action`, `observation`,
    and probe-disabled `barrier`.
    """
    if prompt.startswith("Domain: residue_sign"):
        terms_line = next(ln for ln in prompt.splitlines() if ln.startswith("Terms ("))
        cand_line = next(ln for ln in prompt.splitlines() if ln.startswith("Candidate: "))
        terms_str = terms_line.split("[", 1)[1].rsplit("]", 1)[0]
        cand_str = cand_line.split(": ", 1)[1].strip()
        term_tokens = [tok.strip() for tok in terms_str.split(",") if tok.strip()]
        term_fracs = [Fraction(tok) for tok in term_tokens]
        cand_frac = Fraction(cand_str)
        total = sum(term_fracs, Fraction(0))
        diff = total - cand_frac
        sign = "positive" if diff > 0 else ("negative" if diff < 0 else "zero")
        raw_dens = [
            int(tok.split("/", 1)[1]) if "/" in tok else 1
            for tok in (*term_tokens, cand_str)
        ]
        common_scale = math.lcm(*raw_dens)
        scale_val: int | str = common_scale if common_scale <= (1 << 64) - 1 else "product"
        return json.dumps(
            {
                "claimed_sign": sign,
                "scale": scale_val,
                "schedule": _crt_schedule(_CRT_PRIMES),
            }
        )

    if prompt.startswith("Domain: unit_sign"):
        claim_line = next(ln for ln in prompt.splitlines() if ln.startswith("Claim: "))
        coeffs_line = next(ln for ln in prompt.splitlines() if ln.startswith("Ascending integer"))
        claim = claim_line.split("Claim: ", 1)[1].split(" ", 1)[0].strip()
        coeffs: list[int] = json.loads(coeffs_line.split(": ", 1)[1].strip())
        left_order, right_order, factor = _deflate_unit_boundary_roots(coeffs)

        if not history:
            # First scan small reduced rationals in [0, 1] for an exact point refutation.
            for den in (*range(1, 17), 32):
                for num in range(den + 1):
                    if math.gcd(num, den) != 1:
                        continue
                    val = _eval_poly_rational(coeffs, num, den)
                    violates = (val <= 0) if claim == "positive" else (val < 0)
                    if violates:
                        return json.dumps(
                            {
                                "kind": "point_refutation",
                                "numerator": num,
                                "denominator": den,
                            }
                        )
            if "probe_leaves" in prompt:
                return json.dumps(
                    {
                        "kind": "probe_leaves",
                        "factor": factor,
                        "max_depth": 16,
                        "max_leaves": 256,
                    }
                )
            return json.dumps(
                {
                    "kind": "subdivision",
                    "scale": 1,
                    "left_order": left_order,
                    "right_order": right_order,
                    "root": [1],
                    "factor": factor,
                    "leaves": [[0, 0]],
                }
            )

        fb = history[-1]
        if "probe_leaves=" in fb:
            leaves_json = fb.split("probe_leaves=", 1)[1].split(" remaining(", 1)[0]
            leaves = json.loads(leaves_json)
            return json.dumps(
                {
                    "kind": "subdivision",
                    "scale": 1,
                    "left_order": left_order,
                    "right_order": right_order,
                    "root": [1],
                    "factor": factor,
                    "leaves": leaves,
                }
            )
        return "{}"

    if prompt.startswith("Domain: barrier"):
        if not history and "propose_startup" in prompt:
            h_line = next(ln for ln in prompt.splitlines() if ln.startswith("Horizon: "))
            horizon_str = h_line.split("Horizon: ", 1)[1].split(",", 1)[0].strip()
            return json.dumps(
                {
                    "kind": "propose_startup",
                    "smoothing": "1/8",
                    "durations": [horizon_str],
                }
            )
        if history and "startup_pair=" in history[-1]:
            probe_json = history[-1].split("startup_pair=", 1)[1].split(" remaining(", 1)[0]
            pair = json.loads(probe_json)
            return json.dumps(
                {
                    "kind": "submit_pair",
                    "upper_deficit": pair["upper_deficit"],
                    "lower_deficit": pair["lower_deficit"],
                }
            )
        if history and "best_width=" in history[-1]:
            return json.dumps({"kind": "finish"})
        return "{}"

    if prompt.startswith("Domain: film"):
        h_line = next(ln for ln in prompt.splitlines() if "Horizon ticks: " in ln)
        horizon = int(h_line.split("Horizon ticks: ", 1)[1].strip())
        b_line = next(ln for ln in prompt.splitlines() if ln.startswith("Allowed wind_drift bounds: "))
        raw_bounds = b_line.split(": ", 1)[1].strip().strip("()[]")
        lo_s, hi_s = raw_bounds.split(",", 1)
        lo, hi = int(lo_s.strip()), int(hi_s.strip())
        drift = max(lo, min(0, hi))
        return json.dumps({"wind_drifts": [drift] * horizon})

    return "{}"


def _reject_duplicate_json_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"duplicate JSON object key {k!r}")
        out[k] = v
    return out


def _validate_exclude_id(tid: Any, where: str) -> str:
    if type(tid) is not str or not tid:
        raise ValueError(f"{where}: invalid task_id_hex")
    if len(tid) > _MAX_EXCLUDE_ID_LEN:
        raise ValueError(f"{where}: task_id_hex exceeds {_MAX_EXCLUDE_ID_LEN} chars")
    if not _CANONICAL_HEX_ID_RE.match(tid):
        raise ValueError(f"{where}: task_id_hex must be canonical even-length lowercase hex")
    return tid


def _paths_collide(a: Path, b: Path) -> bool:
    if a.resolve() == b.resolve():
        return True
    try:
        if a.exists() and b.exists() and os.path.samefile(a, b):
            return True
    except OSError:
        pass
    return False


def _load_excluded_task_ids(paths: Sequence[str]) -> frozenset[str]:
    excluded: set[str] = set()
    total_lines = 0
    total_bytes = 0
    for raw_path in paths:
        p = Path(raw_path)
        line_no = 0
        with p.open("rb") as fh:
            while True:
                raw_line = fh.readline(MAX_AUDIT_LINE_BYTES + 1)
                if not raw_line:
                    break
                line_no += 1
                total_lines += 1
                if total_lines > _MAX_EXCLUDE_LINES:
                    raise ValueError(
                        f"{p}: aggregate exclusion lines exceed cap ({_MAX_EXCLUDE_LINES})"
                    )
                if len(raw_line) > MAX_AUDIT_LINE_BYTES:
                    raise ValueError(
                        f"{p}:{line_no}: line exceeds {MAX_AUDIT_LINE_BYTES} byte cap"
                    )
                if not raw_line.strip():
                    continue
                try:
                    obj = json.loads(
                        raw_line.decode("utf-8"),
                        parse_int=_parse_int_bounded,
                        parse_constant=lambda _c: (_ for _ in ()).throw(
                            ValueError("NaN/Infinity forbidden")
                        ),
                        object_pairs_hook=_reject_duplicate_json_keys,
                    )
                except (UnicodeDecodeError, json.JSONDecodeError, ActionParseError, RecursionError) as exc:
                    raise ValueError(f"{p}:{line_no}: invalid JSON: {exc}") from exc
                if not isinstance(obj, Mapping):
                    raise ValueError(f"{p}:{line_no}: expected JSON object")

                found: set[str] = set()
                if "task_id_hex" in obj:
                    found.add(_validate_exclude_id(obj["task_id_hex"], f"{p}:{line_no} top-level"))
                if "ground_truth" in obj:
                    gt = obj["ground_truth"]
                    if not isinstance(gt, Mapping):
                        raise ValueError(f"{p}:{line_no}: ground_truth must be a mapping")
                    found.add(
                        _validate_exclude_id(gt.get("task_id_hex"), f"{p}:{line_no} ground_truth")
                    )
                if "reward_model" in obj:
                    rm = obj["reward_model"]
                    if not isinstance(rm, Mapping):
                        raise ValueError(f"{p}:{line_no}: reward_model must be a mapping")
                    if "ground_truth" in rm:
                        rm_gt = rm["ground_truth"]
                        if not isinstance(rm_gt, Mapping):
                            raise ValueError(
                                f"{p}:{line_no}: reward_model.ground_truth must be a mapping"
                            )
                        found.add(
                            _validate_exclude_id(
                                rm_gt.get("task_id_hex"),
                                f"{p}:{line_no} reward_model.ground_truth",
                            )
                        )
                if "extra_info" in obj and obj["extra_info"] is not None:
                    ex = obj["extra_info"]
                    if not isinstance(ex, Mapping):
                        raise ValueError(f"{p}:{line_no}: extra_info must be a mapping")
                    if "task_id_hex" in ex:
                        found.add(
                            _validate_exclude_id(ex["task_id_hex"], f"{p}:{line_no} extra_info")
                        )

                if not found:
                    raise ValueError(f"{p}:{line_no}: missing task_id_hex")
                if len(found) > 1:
                    raise ValueError(f"{p}:{line_no}: conflicting task_id_hex across fields")
                tid = next(iter(found))
                if tid not in excluded:
                    if len(excluded) >= _MAX_EXCLUDE_IDS:
                        raise ValueError(
                            f"{p}:{line_no}: aggregate excluded IDs exceed cap ({_MAX_EXCLUDE_IDS})"
                        )
                    total_bytes += len(tid)
                    if total_bytes > _MAX_EXCLUDE_BYTES:
                        raise ValueError(
                            f"{p}:{line_no}: aggregate excluded ID bytes exceed cap ({_MAX_EXCLUDE_BYTES})"
                        )
                    excluded.add(tid)
    return frozenset(excluded)


def _u64(text: str) -> int:
    value = int(text)
    if not 0 <= value < 1 << 64:
        raise ValueError(text)
    return value


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="python -m navier.rlvr",
        description="Navier RLVR dataset exporter, prompt-only baseline evaluator, and trajectory auditor.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_exp = sub.add_parser(
        "export-splits",
        help="Atomically export strictly disjoint train/validation/test JSONL splits and manifest.json.",
    )
    p_exp.add_argument("--output-dir", required=True, help="Target dataset output directory.")
    p_exp.add_argument("--train", type=int, default=60, help="Number of training tasks.")
    p_exp.add_argument("--val", type=int, default=18, help="Number of validation tasks.")
    p_exp.add_argument("--test", type=int, default=18, help="Number of held-out test tasks.")
    p_exp.add_argument(
        "--format",
        choices=("trl", "verl"),
        default="trl",
        help="Exported JSONL record schema ('trl' or 'verl').",
    )
    p_exp.add_argument(
        "--domains",
        nargs="+",
        choices=ALL_DOMAINS,
        default=list(ALL_DOMAINS),
        help="Subset of RLVR domains to include.",
    )
    p_exp.add_argument(
        "--difficulties",
        nargs="+",
        choices=ALL_DIFFICULTIES,
        default=list(ALL_DIFFICULTIES),
        help="Subset of difficulty tiers to include.",
    )
    p_exp.add_argument(
        "--interactive",
        action="store_true",
        help="Render multi-turn interactive prompts instead of single-turn prompts.",
    )
    p_exp.add_argument(
        "--no-probe",
        action="store_true",
        help="Disable interactive probe hints in rendered prompts.",
    )

    p_aud = sub.add_parser(
        "audit",
        help="Independently replay and zero-trust audit a JSONL trajectory ledger.",
    )
    p_aud.add_argument("ledger", help="Path to JSONL trajectory ledger.")
    p_aud.add_argument(
        "--relaxed-parse-errors",
        action="store_true",
        help=(
            "Allow omitted raw_action on parse-error turns that cannot be independently "
            "reparsed (retained raw_action inputs are still always strictly reparsed)."
        ),
    )
    p_aud.add_argument(
        "--expect-allow-probe",
        choices=("true", "false"),
        default=None,
        help="Require every trajectory in the ledger to have this allow_probe setting.",
    )
    p_aud.add_argument(
        "--expect-budget",
        nargs=3,
        type=_u64,
        metavar=("READ_WORDS", "ROUNDS", "ACTIONS"),
        default=None,
        help="Work budget every trajectory must have run under (default: its domain's default).",
    )
    p_aud.add_argument("--json", action="store_true", help="Emit structured JSON output.")

    p_eval = sub.add_parser(
        "eval-baseline",
        help=(
            "Run the zero-cheat prompt-only deterministic baseline policy (solves/probes "
            "residue_sign, unit_sign, film, and probe-enabled barrier; emits '{}' for "
            "action, observation, and probe-disabled barrier) with optional audited ledger."
        ),
    )
    p_eval.add_argument(
        "--split",
        choices=("train", "validation", "test"),
        default="test",
        help="Dataset split to evaluate.",
    )
    p_eval.add_argument(
        "--domains",
        nargs="+",
        choices=ALL_DOMAINS,
        default=None,
        help="Domains to evaluate (defaults to all 6 with --dataset-path, else unit_sign residue_sign).",
    )
    p_eval.add_argument(
        "--difficulties",
        nargs="+",
        choices=ALL_DIFFICULTIES,
        default=None,
        help="Difficulty tiers to evaluate (defaults to all 3 with --dataset-path, else easy).",
    )
    p_eval.add_argument(
        "--tasks-per-slot",
        type=int,
        default=2,
        help="Tasks per (domain, difficulty) slot when sampling fresh tasks.",
    )
    p_eval.add_argument(
        "--dataset-path",
        default=None,
        help="Optional exported held-out JSONL file to evaluate directly.",
    )
    p_eval.add_argument(
        "--exclude-jsonl",
        action="append",
        default=[],
        help="Repeatable JSONL file whose task_id_hex values must be excluded from evaluation.",
    )
    p_eval.add_argument("--max-turns", type=int, default=4, help="Maximum turns per episode.")
    p_eval.add_argument("--no-probe", action="store_true", help="Disable interactive probes.")
    p_eval.add_argument("--ledger", default=None, help="Optional JSONL trajectory ledger path.")
    p_eval.add_argument("--json", action="store_true", help="Emit JSON summary instead of Markdown.")

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    """Entry point for `python -m navier.rlvr`."""
    parser = _build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)

    try:
        if args.command == "export-splits":
            manifest = export_train_val_test_splits(
                args.output_dir,
                train_count=args.train,
                val_count=args.val,
                test_count=args.test,
                domains=tuple(args.domains),
                difficulties=tuple(args.difficulties),
                interactive=bool(args.interactive),
                allow_probe=not bool(args.no_probe),
                record_format=args.format,
            )
            print(json.dumps(manifest, indent=2, sort_keys=True))
            return 0

        if args.command == "audit":
            expected_probe: bool | None = None
            if args.expect_allow_probe is not None:
                expected_probe = args.expect_allow_probe == "true"
            results = audit_jsonl_file(
                args.ledger,
                expected_budget=WorkBudget(*args.expect_budget) if args.expect_budget else None,
                expected_allow_probe=expected_probe,
                strict_parse_errors=not bool(args.relaxed_parse_errors),
            )
            passed = sum(1 for r in results if r.ok)
            failed = len(results) - passed
            payload = {
                "ledger": str(args.ledger),
                "total": len(results),
                "passed": passed,
                "failed": failed,
                "failures": [
                    {
                        "index": idx,
                        "task_id_hex": r.task_id_hex,
                        "mismatch_reason": r.mismatch_reason,
                    }
                    for idx, r in enumerate(results)
                    if not r.ok
                ],
            }
            if args.json:
                print(json.dumps(payload, indent=2, sort_keys=True))
            else:
                print(
                    f"Navier RLVR audit ({args.ledger}): "
                    f"{passed} passed, {failed} failed (total={len(results)})"
                )
                for failure in payload["failures"]:
                    safe_tid = json.dumps(str(failure["task_id_hex"]), ensure_ascii=True)
                    safe_reason = json.dumps(str(failure["mismatch_reason"]), ensure_ascii=True)
                    print(
                        f"  FAIL record {failure['index']} ({safe_tid}): {safe_reason}",
                        file=sys.stderr,
                    )
            return 0 if (len(results) > 0 and failed == 0) else 1

        if args.command == "eval-baseline":
            if args.ledger is not None:
                ledger_p = Path(args.ledger)
                if args.dataset_path is not None and _paths_collide(
                    ledger_p, Path(args.dataset_path)
                ):
                    raise ValueError(
                        "--ledger must not refer to the same file as --dataset-path"
                    )
                for ex_path in args.exclude_jsonl:
                    if _paths_collide(ledger_p, Path(ex_path)):
                        raise ValueError(
                            "--ledger must not refer to the same file as an --exclude-jsonl input"
                        )
            excluded = _load_excluded_task_ids(args.exclude_jsonl)
            domains = (
                tuple(args.domains)
                if args.domains is not None
                else (ALL_DOMAINS if args.dataset_path is not None else ("unit_sign", "residue_sign"))
            )
            difficulties = (
                tuple(args.difficulties)
                if args.difficulties is not None
                else (ALL_DIFFICULTIES if args.dataset_path is not None else ("easy",))
            )
            report = evaluate_policy_suite(
                baseline_prompt_policy,
                split=args.split,
                domains=domains,
                difficulties=difficulties,
                tasks_per_slot=args.tasks_per_slot,
                dataset_path=args.dataset_path,
                exclude_task_ids=excluded,
                max_turns=args.max_turns,
                grader=BinaryVerdictGrader(),
                action_grader=ActionGapGrader(),
                barrier_grader=BarrierWidthGrader(),
                allow_probe=not bool(args.no_probe),
                ledger_path=args.ledger,
                audit_ledger=args.ledger is not None,
            )
            if args.json:
                print(json.dumps(report.to_dict(), indent=2, sort_keys=True))
            else:
                print(report.to_markdown())
            if report.audit_failed is not None and report.audit_failed > 0:
                return 1
            return 0
    except (ValueError, TypeError, RuntimeError, OSError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
