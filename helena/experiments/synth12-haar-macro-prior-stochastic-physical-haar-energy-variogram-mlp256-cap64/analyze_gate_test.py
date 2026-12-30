#!/usr/bin/env python3
"""Invariant tests for the variogram one-step-before-feedback gate."""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import math
import tempfile
import unittest
import wave
from pathlib import Path
from unittest import mock


MODULE_PATH = Path(__file__).with_name("analyze_gate.py")
SPEC = importlib.util.spec_from_file_location("variogram_gate", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


def groups(generated: str, *, safe: bool) -> dict:
    identity = {
        "spectral_flatness": {"median": 1.0},
        "zero_crossing_rate": {"median": 1.0},
        "maximum_absolute_autocorrelation_lag_32_2048": {"median": 1.0},
    }
    candidate = {
        "spectral_flatness": {"median": 19.0 if safe else 20.0},
        "zero_crossing_rate": {"median": 1.7},
        "maximum_absolute_autocorrelation_lag_32_2048": {"median": 0.81},
    }
    return {"identity": identity, generated: candidate}


def report(population: str, *, qualifies: bool = True) -> dict:
    hi = -0.1 if qualifies else 0.0
    return {
        "objective": MODULE.EXPECTED_OBJECTIVE,
        "training_learning_contract": MODULE.DENSE_INNOVATION_LEARNING_CONTRACT,
        "evaluation_population": population,
        "physical_energy_score": {
            "direct_baseline": {"weights": "sha256:" + "a" * 64},
            "teacher_forced": {
                "stochastic_minus_direct": {
                    "point": -0.2,
                    "lo": -0.3,
                    "hi": hi,
                }
            },
            "teacher_forced_sample_rms": {
                "maximum_sampled_suffix_rms": 0.5,
            },
            "autoregressive_sample_rms": {
                "maximum_sampled_suffix_rms": 0.5,
            },
            "all_samples_finite": True,
            "maximum_sampled_suffix_rms": 0.5,
            "waveform_rms_cap": 1.0,
            "qualifies": qualifies,
        },
    }


def write_wav(path: Path, *, constant: bool) -> str:
    if constant:
        samples = MODULE.BASE.np.full(
            (MODULE.BASE.EXCERPT_FRAMES, MODULE.BASE.CHANNELS),
            32_767,
            dtype="<i2",
        )
    else:
        time = MODULE.BASE.np.arange(MODULE.BASE.EXCERPT_FRAMES) / MODULE.BASE.SAMPLE_RATE
        channels = (
            0.45 * MODULE.BASE.np.sin(2.0 * math.pi * 227.0 * time),
            0.45 * MODULE.BASE.np.sin(2.0 * math.pi * 359.0 * time),
        )
        samples = MODULE.BASE.np.column_stack(channels)
        samples = MODULE.BASE.np.rint(samples * 32_767.0).astype("<i2")
    with wave.open(str(path), "wb") as output:
        output.setparams(
            (
                MODULE.BASE.CHANNELS,
                2,
                MODULE.BASE.SAMPLE_RATE,
                0,
                "NONE",
                "not compressed",
            )
        )
        output.writeframes(samples.tobytes())
    return f"sha256:{hashlib.sha256(path.read_bytes()).hexdigest()}"


def wav_report(
    population: str,
    *,
    identity: tuple[Path, str],
    teacher_forced: tuple[Path, str],
    autoregressive: tuple[Path, str],
) -> dict:
    value = report(population)
    for field in MODULE.BASE.PROVENANCE_FIELDS:
        value.setdefault(field, f"fixed-{field}")
    value.update(
        {
            "excerpts": 1,
            "target_tokens": MODULE.BASE.TARGET_TOKENS,
            "sample_seeds": [101],
            "synthesis_path": "stochastic_physical_haar",
        }
    )
    value["physical_energy_score"]["qualification_eligible"] = population == "held_out"
    controls = {
        "original": identity,
        "four-channel-identity": identity,
        "macro-context": identity,
        "direct-baseline-teacher-forced": identity,
        "direct-baseline-autoregressive": identity,
        "teacher-forced-seed-101": teacher_forced,
        "prior-seed-101": autoregressive,
    }
    value["previews"] = [
        {
            "index": 0,
            "source_index": 0,
            "block_index": 0,
            "files": [
                {
                    "control": control,
                    "path": str(artifact[0]),
                    "sha256": artifact[1],
                }
                for control, artifact in controls.items()
            ]
        }
    ]
    return value


class AntiNoiseGateTests(unittest.TestCase):
    def test_requires_every_ratio_on_the_safe_side_of_strict_thresholds(self) -> None:
        result = MODULE.anti_noise_gate(groups("generated", safe=True), "generated")
        self.assertTrue(result["passes"])
        result = MODULE.anti_noise_gate(groups("generated", safe=False), "generated")
        self.assertFalse(result["passes"])
        self.assertFalse(result["checks"]["spectral_flatness"])

    def test_rejects_nonpositive_identity_denominator(self) -> None:
        values = groups("generated", safe=True)
        values["identity"]["zero_crossing_rate"]["median"] = 0.0
        with self.assertRaisesRegex(ValueError, "ratio-safe"):
            MODULE.anti_noise_gate(values, "generated")


class OrderedGateTests(unittest.TestCase):
    def run_gate(
        self,
        *,
        one_step_safe: bool,
        feedback_safe: bool = True,
        distribution_qualifies: bool = True,
        training_safe: bool = True,
        feedback_sample_safe: bool = True,
    ) -> tuple[dict, mock.Mock]:
        training = report("training")
        if not training_safe:
            training["physical_energy_score"]["teacher_forced_sample_rms"][
                "maximum_sampled_suffix_rms"
            ] = 2.0
        held_out = report("held_out", qualifies=distribution_qualifies)
        if not feedback_sample_safe:
            held_out["physical_energy_score"]["autoregressive_sample_rms"][
                "maximum_sampled_suffix_rms"
            ] = 2.0
            held_out["physical_energy_score"]["maximum_sampled_suffix_rms"] = 2.0
            held_out["physical_energy_score"]["qualifies"] = False

        def analyze_population(
            *_args,
            include_true_prefix: bool,
            include_autoregressive: bool,
            reject_degenerate_generated: bool,
        ):
            self.assertTrue(reject_degenerate_generated)
            if include_true_prefix:
                return {"groups": groups("true_prefix_one_step", safe=one_step_safe)}
            self.assertTrue(include_autoregressive)
            return {"groups": groups("autoregressive", safe=feedback_safe)}

        with (
            mock.patch.object(MODULE.BASE, "report_provenance", return_value={"same": True}),
            mock.patch.object(MODULE.BASE, "require_same_provenance"),
            mock.patch.object(
                MODULE.BASE,
                "analyze_population",
                side_effect=analyze_population,
            ) as population_analysis,
        ):
            result = MODULE.analyze(
                training,
                Path("training"),
                held_out,
                Path("held-out"),
                MODULE.DENSE_INNOVATION_LEARNING_CONTRACT,
            )
        return result, population_analysis

    def test_one_step_failure_does_not_inspect_feedback(self) -> None:
        result, population_analysis = self.run_gate(one_step_safe=False)

        self.assertEqual(result["decision"], "one_step_rejected")
        self.assertIsNone(result["feedback"])
        self.assertEqual(population_analysis.call_count, 2)
        self.assertTrue(
            all(
                call.kwargs == {
                    "include_true_prefix": True,
                    "include_autoregressive": False,
                    "reject_degenerate_generated": True,
                }
                for call in population_analysis.call_args_list
            )
        )

    def test_feedback_runs_only_after_both_one_step_populations_pass(self) -> None:
        result, population_analysis = self.run_gate(one_step_safe=True, feedback_safe=False)

        self.assertEqual(result["decision"], "feedback_rejected")
        self.assertFalse(result["passes"])
        self.assertEqual(population_analysis.call_count, 4)

    def test_unsafe_feedback_is_a_feedback_rejection_not_a_launcher_failure(self) -> None:
        result, population_analysis = self.run_gate(
            one_step_safe=True,
            feedback_sample_safe=False,
        )

        self.assertEqual(result["decision"], "feedback_rejected")
        self.assertFalse(result["feedback"]["populations"]["held_out"]["sample_rms"]["passes"])
        self.assertEqual(population_analysis.call_count, 2)

    def test_distribution_failure_also_prevents_feedback_analysis(self) -> None:
        result, population_analysis = self.run_gate(
            one_step_safe=True,
            distribution_qualifies=False,
        )

        self.assertEqual(result["decision"], "one_step_rejected")
        self.assertEqual(population_analysis.call_count, 2)

    def test_training_population_safety_failure_prevents_feedback_analysis(self) -> None:
        result, population_analysis = self.run_gate(
            one_step_safe=True,
            training_safe=False,
        )

        self.assertEqual(result["decision"], "one_step_rejected")
        self.assertEqual(population_analysis.call_count, 0)

    def test_stable_feedback_is_the_only_passing_decision(self) -> None:
        result, _ = self.run_gate(one_step_safe=True, feedback_safe=True)

        self.assertEqual(result["decision"], "feedback_stable")
        self.assertTrue(result["passes"])

    def test_path_specific_sample_rms_is_required(self) -> None:
        held_out = report("held_out")
        del held_out["physical_energy_score"]["autoregressive_sample_rms"]
        with self.assertRaisesRegex(ValueError, "autoregressive sample RMS"):
            MODULE.sample_rms_gate(held_out, "held_out", "autoregressive")

    def test_population_identity_is_closed(self) -> None:
        drifted = copy.deepcopy(report("held_out"))
        drifted["objective"] = "physical_haar_energy_score_v1"
        with self.assertRaisesRegex(ValueError, "identity mismatch"):
            MODULE.validate_arm_identity(
                drifted,
                "held_out",
                MODULE.DENSE_INNOVATION_LEARNING_CONTRACT,
            )

    def test_local_innovation_identity_is_accepted_only_when_selected(self) -> None:
        local = report("held_out")
        local["training_learning_contract"] = MODULE.LOCAL_INNOVATION_LEARNING_CONTRACT

        MODULE.validate_arm_identity(
            local,
            "held_out",
            MODULE.LOCAL_INNOVATION_LEARNING_CONTRACT,
        )
        with self.assertRaisesRegex(ValueError, "identity mismatch"):
            MODULE.validate_arm_identity(
                local,
                "held_out",
                MODULE.DENSE_INNOVATION_LEARNING_CONTRACT,
            )

    def test_unknown_learning_contract_is_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, "unsupported variogram learning contract"):
            MODULE.validate_arm_identity(
                report("held_out"),
                "held_out",
                "untracked_variogram_contract",
            )


class MaterializedPreviewGateTests(unittest.TestCase):
    def run_real_wav_gate(self, *, teacher_constant: bool, feedback_constant: bool) -> dict:
        with tempfile.TemporaryDirectory(prefix="helena-variogram-gate-") as temporary:
            root = Path(temporary)
            identity_path = root / "identity.wav"
            teacher_path = root / "teacher.wav"
            feedback_path = root / "feedback.wav"
            identity = (identity_path, write_wav(identity_path, constant=False))
            teacher = (teacher_path, write_wav(teacher_path, constant=teacher_constant))
            feedback = (feedback_path, write_wav(feedback_path, constant=feedback_constant))
            training = wav_report(
                "training",
                identity=identity,
                teacher_forced=teacher,
                autoregressive=feedback,
            )
            held_out = wav_report(
                "held_out",
                identity=identity,
                teacher_forced=teacher,
                autoregressive=feedback,
            )
            with (
                mock.patch.object(MODULE.BASE, "EXPECTED_EXCERPTS", 1),
                mock.patch.object(MODULE.BASE, "EXPECTED_SOURCES", 1),
                mock.patch.object(MODULE.BASE, "EXPECTED_BLOCKS", 1),
                mock.patch.object(MODULE.BASE, "EXPECTED_SEEDS", [101]),
            ):
                return MODULE.analyze(
                    training,
                    root,
                    held_out,
                    root,
                    MODULE.DENSE_INNOVATION_LEARNING_CONTRACT,
                )

    def test_constant_saturated_one_step_preview_is_a_closed_rejection(self) -> None:
        result = self.run_real_wav_gate(teacher_constant=True, feedback_constant=False)

        self.assertEqual(result["decision"], "one_step_rejected")
        failure = result["one_step"]["populations"]["training"]["anti_noise"]
        self.assertEqual(
            failure["diagnostic_failure"],
            "effectively_silent_or_constant_generated_preview",
        )
        self.assertFalse(failure["passes"])

    def test_constant_saturated_feedback_preview_is_a_closed_rejection(self) -> None:
        result = self.run_real_wav_gate(teacher_constant=False, feedback_constant=True)

        self.assertEqual(result["decision"], "feedback_rejected")
        failure = result["feedback"]["populations"]["held_out"]["anti_noise"]
        self.assertEqual(
            failure["diagnostic_failure"],
            "effectively_silent_or_constant_generated_preview",
        )
        self.assertFalse(failure["passes"])

    def test_constant_identity_preview_remains_a_hard_validation_failure(self) -> None:
        with tempfile.TemporaryDirectory(prefix="helena-variogram-gate-") as temporary:
            root = Path(temporary)
            constant_path = root / "constant.wav"
            signal_path = root / "signal.wav"
            constant = (constant_path, write_wav(constant_path, constant=True))
            signal = (signal_path, write_wav(signal_path, constant=False))
            training = wav_report(
                "training",
                identity=constant,
                teacher_forced=signal,
                autoregressive=signal,
            )
            held_out = wav_report(
                "held_out",
                identity=constant,
                teacher_forced=signal,
                autoregressive=signal,
            )
            with (
                mock.patch.object(MODULE.BASE, "EXPECTED_EXCERPTS", 1),
                mock.patch.object(MODULE.BASE, "EXPECTED_SOURCES", 1),
                mock.patch.object(MODULE.BASE, "EXPECTED_BLOCKS", 1),
                mock.patch.object(MODULE.BASE, "EXPECTED_SEEDS", [101]),
                self.assertRaisesRegex(MODULE.BASE.DegenerateAudioError, "effectively silent"),
            ):
                MODULE.analyze(
                    training,
                    root,
                    held_out,
                    root,
                    MODULE.DENSE_INNOVATION_LEARNING_CONTRACT,
                )


class TrackedDefinitionTests(unittest.TestCase):
    def test_definition_digest_and_shared_runner_variant_are_pinned(self) -> None:
        definition = MODULE_PATH.with_name("experiment.toml")
        digest = hashlib.sha256(definition.read_bytes()).hexdigest()
        self.assertEqual(
            digest,
            "1f47604a213735e1939b0fc5ba54341dc611201f368dfd456e5b17f1063f5862",
        )
        runner = (
            MODULE_PATH.parents[1]
            / "synth12-haar-macro-prior-location"
            / "run.command"
        ).read_text(encoding="utf-8")
        self.assertIn(f"expected_definition_sha256={digest}", runner)
        self.assertIn(
            "expected_objective=physical_haar_energy_variogram_score_v1",
            runner,
        )
        self.assertIn(
            '"physical_haar_energy_variogram_score_v1",',
            runner,
        )
        self.assertIn('if (( ordered_stochastic_gate )); then', runner)
        self.assertIn('gate_analyzer_args=()', runner)
        self.assertIn(
            '"${gate_analyzer_args[@]}"',
            runner,
        )
        self.assertIn(
            'if [[ "$expected_objective" == physical_haar_energy_score_v1 ]]; then',
            runner,
        )

        dense_case = runner.split(
            "  stochastic_physical_haar_energy_variogram_mlp256_cap64)",
            maxsplit=1,
        )[1].split("    ;;", maxsplit=1)[0]
        self.assertIn(
            "gate_analyzer_args=(--learning-contract "
            + MODULE.DENSE_INNOVATION_LEARNING_CONTRACT
            + ")",
            dense_case,
        )

        first_difference_case = runner.split(
            "  stochastic_physical_haar_energy_first_difference_mlp256_cap64)",
            maxsplit=1,
        )[1].split("    ;;", maxsplit=1)[0]
        self.assertNotIn("gate_analyzer_args=", first_difference_case)

    def test_local_innovation_arm_reuses_the_closed_gate(self) -> None:
        arm = (
            MODULE_PATH.parents[1]
            / "synth12-haar-macro-prior-stochastic-physical-haar-energy-variogram-local-innovation-mlp256-cap64"
        )
        definition = arm / "experiment.toml"
        digest = hashlib.sha256(definition.read_bytes()).hexdigest()
        self.assertEqual(
            digest,
            "b7d67f3026866c2eac6aad3fe3be838fff3e6d2419664ce3abf178bb7fb49853",
        )
        wrapper = (arm / "run.command").read_text(encoding="utf-8")
        self.assertIn(
            "HELENA_MACRO_PRIOR_LOCATION_VARIANT=stochastic_physical_haar_energy_variogram_local_innovation_mlp256_cap64",
            wrapper,
        )
        runner = (
            MODULE_PATH.parents[1]
            / "synth12-haar-macro-prior-location"
            / "run.command"
        ).read_text(encoding="utf-8")
        self.assertIn(f"expected_definition_sha256={digest}", runner)
        self.assertIn(
            "expected_topology=stochastic_physical_haar_local_innovation_mlp256_cap64_v1",
            runner,
        )
        self.assertIn("expected_innovation_projection_parameter_delta=7840", runner)
        self.assertIn('gate_analyzer="$repo/' + str(MODULE_PATH.relative_to(MODULE_PATH.parents[2])) + '"', runner)
        self.assertIn(
            "gate_analyzer_args=(--learning-contract "
            + MODULE.LOCAL_INNOVATION_LEARNING_CONTRACT
            + ")",
            runner,
        )


if __name__ == "__main__":
    unittest.main()
