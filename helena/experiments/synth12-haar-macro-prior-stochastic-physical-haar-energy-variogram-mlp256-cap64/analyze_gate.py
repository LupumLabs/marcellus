#!/usr/bin/env python3
"""Apply the closed one-step-before-feedback gate to the variogram arm."""

from __future__ import annotations

import argparse
import importlib.util
import json
import math
from pathlib import Path
from typing import Any


BASE_ANALYZER_PATH = (
    Path(__file__).parents[1]
    / "synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64"
    / "diagnose_regression.py"
)
BASE_SPEC = importlib.util.spec_from_file_location("cap64_regression_metrics", BASE_ANALYZER_PATH)
if BASE_SPEC is None or BASE_SPEC.loader is None:
    raise RuntimeError(f"cannot load shared regression metrics: {BASE_ANALYZER_PATH}")
BASE = importlib.util.module_from_spec(BASE_SPEC)
BASE_SPEC.loader.exec_module(BASE)

EXPECTED_OBJECTIVE = "physical_haar_energy_variogram_score_v1"
DENSE_INNOVATION_LEARNING_CONTRACT = (
    "stochastic_physical_haar_energy_variogram_mlp256_cap64"
)
LOCAL_INNOVATION_LEARNING_CONTRACT = (
    "stochastic_physical_haar_energy_variogram_local_innovation_mlp256_cap64"
)
SUPPORTED_LEARNING_CONTRACTS = frozenset(
    {DENSE_INNOVATION_LEARNING_CONTRACT, LOCAL_INNOVATION_LEARNING_CONTRACT}
)
FLATNESS_RATIO_MAXIMUM = 20.0
ZERO_CROSSING_RATIO_MAXIMUM = 1.75
AUTOCORRELATION_RATIO_MINIMUM = 0.80


def validate_arm_identity(
    report: dict[str, Any],
    population: str,
    learning_contract: str,
) -> None:
    if learning_contract not in SUPPORTED_LEARNING_CONTRACTS:
        raise ValueError(f"unsupported variogram learning contract: {learning_contract!r}")
    expected = {
        "objective": EXPECTED_OBJECTIVE,
        "training_learning_contract": learning_contract,
        "evaluation_population": population,
    }
    actual = {name: report.get(name) for name in expected}
    if actual != expected:
        raise ValueError(f"{population} variogram-arm identity mismatch: {actual!r}")


def anti_noise_gate(groups: dict[str, Any], generated: str) -> dict[str, Any]:
    identity = groups.get("identity")
    candidate = groups.get(generated)
    if not isinstance(identity, dict) or not isinstance(candidate, dict):
        raise ValueError(f"anti-noise groups do not contain {generated}")
    metric_directions = {
        "spectral_flatness": (FLATNESS_RATIO_MAXIMUM, "below"),
        "zero_crossing_rate": (ZERO_CROSSING_RATIO_MAXIMUM, "below"),
        "maximum_absolute_autocorrelation_lag_32_2048": (
            AUTOCORRELATION_RATIO_MINIMUM,
            "above",
        ),
    }
    degenerate_count = candidate.get("degenerate_preview_count", 0)
    if (
        not isinstance(degenerate_count, int)
        or isinstance(degenerate_count, bool)
        or degenerate_count < 0
    ):
        raise ValueError(f"anti-noise degenerate preview count is invalid: {generated}")
    if degenerate_count:
        return {
            "ratios_to_identity": None,
            "checks": {"generated_previews_non_degenerate": False},
            "diagnostic_failure": "effectively_silent_or_constant_generated_preview",
            "degenerate_preview_count": degenerate_count,
            "passes": False,
        }
    ratios: dict[str, float] = {}
    checks: dict[str, bool] = {}
    for metric, (threshold, direction) in metric_directions.items():
        identity_metric = identity.get(metric)
        candidate_metric = candidate.get(metric)
        if not isinstance(identity_metric, dict) or not isinstance(candidate_metric, dict):
            raise ValueError(f"anti-noise metric is missing: {metric}")
        denominator = identity_metric.get("median")
        numerator = candidate_metric.get("median")
        if (
            not isinstance(denominator, (int, float))
            or not isinstance(numerator, (int, float))
            or not math.isfinite(denominator)
            or not math.isfinite(numerator)
            or denominator <= 0.0
        ):
            raise ValueError(f"anti-noise metric is not ratio-safe: {metric}")
        ratio = float(numerator / denominator)
        ratios[metric] = ratio
        checks[metric] = ratio < threshold if direction == "below" else ratio > threshold
    return {
        "ratios_to_identity": ratios,
        "checks": checks,
        "passes": all(checks.values()),
    }


def sample_rms_gate(
    report: dict[str, Any],
    population: str,
    path: str,
) -> dict[str, Any]:
    energy = report.get("physical_energy_score")
    if not isinstance(energy, dict):
        raise ValueError(f"{population} report has no physical energy score")
    sample_rms = energy.get(f"{path}_sample_rms")
    if not isinstance(sample_rms, dict):
        raise ValueError(f"{population} report has no {path} sample RMS")
    rms = sample_rms.get("maximum_sampled_suffix_rms")
    rms_cap = energy.get("waveform_rms_cap")
    if not isinstance(rms, (int, float)) or not math.isfinite(rms) or rms < 0.0:
        raise ValueError(f"{population} sampled RMS is invalid")
    if not isinstance(rms_cap, (int, float)) or not math.isfinite(rms_cap) or rms_cap <= 0.0:
        raise ValueError(f"{population} waveform RMS cap is invalid")
    checks = {
        "sampled_rms_within_cap": rms <= rms_cap * (1.0 + 1e-6),
    }
    return {
        "maximum_sampled_suffix_rms": rms,
        "waveform_rms_cap": rms_cap,
        "checks": checks,
        "passes": all(checks.values()),
    }


def held_out_distribution_gate(report: dict[str, Any]) -> dict[str, Any]:
    energy = report.get("physical_energy_score")
    if not isinstance(energy, dict):
        raise ValueError("held-out report has no physical energy score")
    teacher = energy.get("teacher_forced")
    if not isinstance(teacher, dict):
        raise ValueError("held-out report has no true-prefix energy score")
    difference = teacher.get("stochastic_minus_direct")
    if not isinstance(difference, dict):
        raise ValueError("held-out report has no paired energy-score interval")
    interval = [difference.get(name) for name in ("point", "lo", "hi")]
    if not all(isinstance(value, (int, float)) and math.isfinite(value) for value in interval):
        raise ValueError("held-out paired energy-score interval is incomplete")
    checks = {"energy_score_upper_bound_below_direct": interval[2] < 0.0}
    passes = all(checks.values())
    return {
        "stochastic_minus_direct": {
            "point": interval[0],
            "lo": interval[1],
            "hi": interval[2],
        },
        "checks": checks,
        "passes": passes,
    }


def analyze(
    training_report: dict[str, Any],
    training_previews: Path,
    held_out_report: dict[str, Any],
    held_out_previews: Path,
    learning_contract: str,
) -> dict[str, Any]:
    validate_arm_identity(training_report, "training", learning_contract)
    validate_arm_identity(held_out_report, "held_out", learning_contract)
    provenance = BASE.report_provenance(training_report)
    BASE.require_same_provenance(provenance, BASE.report_provenance(held_out_report))

    populations = (
        ("training", training_report, training_previews),
        ("held_out", held_out_report, held_out_previews),
    )
    one_step_populations = {
        name: {
            "groups": None,
            "anti_noise": None,
            "sample_rms": sample_rms_gate(report, name, "teacher_forced"),
        }
        for name, report, _ in populations
    }
    if all(
        population["sample_rms"]["passes"]
        for population in one_step_populations.values()
    ):
        for name, report, previews in populations:
            analysis = BASE.analyze_population(
                report,
                previews,
                name,
                include_true_prefix=True,
                include_autoregressive=False,
                reject_degenerate_generated=True,
            )
            one_step_populations[name]["groups"] = analysis["groups"]
            one_step_populations[name]["anti_noise"] = anti_noise_gate(
                analysis["groups"], "true_prefix_one_step"
            )
    distribution = held_out_distribution_gate(held_out_report)
    one_step_passes = distribution["passes"] and all(
        population["sample_rms"]["passes"]
        and population["anti_noise"] is not None
        and population["anti_noise"]["passes"]
        for population in one_step_populations.values()
    )

    feedback = None
    if one_step_passes:
        feedback_populations = {
            name: {
                "groups": None,
                "anti_noise": None,
                "sample_rms": sample_rms_gate(report, name, "autoregressive"),
            }
            for name, report, _ in populations
        }
        if all(
            population["sample_rms"]["passes"]
            for population in feedback_populations.values()
        ):
            for name, report, previews in populations:
                analysis = BASE.analyze_population(
                    report,
                    previews,
                    name,
                    include_true_prefix=False,
                    include_autoregressive=True,
                    reject_degenerate_generated=True,
                )
                feedback_populations[name]["groups"] = analysis["groups"]
                feedback_populations[name]["anti_noise"] = anti_noise_gate(
                    analysis["groups"], "autoregressive"
                )
        feedback_passes = all(
            population["sample_rms"]["passes"]
            and population["anti_noise"] is not None
            and population["anti_noise"]["passes"]
            for population in feedback_populations.values()
        )
        feedback = {
            "populations": feedback_populations,
            "passes": feedback_passes,
        }
        decision = "feedback_stable" if feedback_passes else "feedback_rejected"
    else:
        decision = "one_step_rejected"

    return {
        "schema_version": 1,
        "method": "variogram_one_step_before_feedback_gate_v1",
        "numpy_version": BASE.np.__version__,
        "thresholds": {
            "spectral_flatness_ratio_to_identity_maximum_exclusive": FLATNESS_RATIO_MAXIMUM,
            "zero_crossing_ratio_to_identity_maximum_exclusive": ZERO_CROSSING_RATIO_MAXIMUM,
            "maximum_absolute_autocorrelation_ratio_to_identity_minimum_exclusive": AUTOCORRELATION_RATIO_MINIMUM,
        },
        "matched_provenance": provenance,
        "one_step": {
            "populations": one_step_populations,
            "held_out_distribution": distribution,
            "passes": one_step_passes,
        },
        "feedback": feedback,
        "decision": decision,
        "passes": decision == "feedback_stable",
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--training-report", required=True, type=Path)
    parser.add_argument("--training-previews", required=True, type=Path)
    parser.add_argument("--held-out-report", required=True, type=Path)
    parser.add_argument("--held-out-previews", required=True, type=Path)
    parser.add_argument(
        "--learning-contract",
        required=True,
        choices=sorted(SUPPORTED_LEARNING_CONTRACTS),
    )
    args = parser.parse_args()
    if BASE.np.__version__ != "1.26.2":
        raise ValueError(f"gate requires numpy 1.26.2, got {BASE.np.__version__}")
    result = analyze(
        BASE.checked_json(args.training_report),
        args.training_previews,
        BASE.checked_json(args.held_out_report),
        args.held_out_previews,
        args.learning_contract,
    )
    json.dump(result, fp=__import__("sys").stdout, indent=2, sort_keys=True)
    print()


if __name__ == "__main__":
    main()
