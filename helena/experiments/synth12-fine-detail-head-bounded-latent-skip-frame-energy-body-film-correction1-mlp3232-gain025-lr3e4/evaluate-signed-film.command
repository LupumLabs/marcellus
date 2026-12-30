#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
experiment="$repo/experiments/synth12-fine-detail-head-bounded-latent-skip-frame-energy-body-film-correction1-mlp3232-gain025-lr3e4"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-fine-detail-head-bounded-latent-skip-frame-energy-body-film-correction1-mlp3232-gain025-lr3e4"
checkpoint="$out/checkpoint/best"
checkpoint_sidecar="$checkpoint/vae-checkpoint.json"
checkpoint_weights="$checkpoint/weights-1152.helw"
claim="$out/.signed-film-evaluation-claim"
target_dir="$claim/cargo-target"
bin="$target_dir/debug/helena"
completed="$out/signed-film-evaluation-completed"
failed="$out/signed-film-evaluation-failed"
report="$out/signed-film-reconstruction-report.json"
run_completed="$out/completed"
run_failed="$out/failed"
train_report="$out/train-report.json"
training_source_revision_file="$out/source-revision"
expected_run_id=synth12-fine-detail-head-bounded-latent-skip-frame-energy-body-film-correction1-mlp3232-gain025-lr3e4
expected_step=1152
expected_recipe=sha256:48f38cd7f04bdf4ceac49caf760b69c3c5ed8a8c45d548d63c9cacbe42fc077a
expected_config=sha256:e975da64092f0badd7ce8ad8e1661324d214c92c7845062aa35f42c04f55bdad
expected_training_revision=5fa75a966b8f83c5bb93fc082f3e8647389c1792
expected_sidecar_sha256=cabd7ce72669ef468f9aadaf4ae7ee003ad521f3cf8b0555b448efc283da51f2
expected_weights_sha256=7430da3b082c5bd5563ad7119039ca48931e1d76feb8adab9ebda08cc19a2b21

require_checkpoint_digests() {
  local sidecar_digest
  local weights_digest
  if ! sidecar_digest=$(/usr/bin/shasum -a 256 "$checkpoint_sidecar"); then
    print -u2 "cannot hash checkpoint sidecar: $checkpoint_sidecar"
    return 2
  fi
  if ! weights_digest=$(/usr/bin/shasum -a 256 "$checkpoint_weights"); then
    print -u2 "cannot hash checkpoint weights: $checkpoint_weights"
    return 2
  fi
  sidecar_digest=${sidecar_digest%% *}
  weights_digest=${weights_digest%% *}
  if [[ "$sidecar_digest" != "$expected_sidecar_sha256" ]]; then
    print -u2 "checkpoint sidecar digest mismatch: $sidecar_digest"
    return 2
  fi
  if [[ "$weights_digest" != "$expected_weights_sha256" ]]; then
    print -u2 "checkpoint weights digest mismatch: $weights_digest"
    return 2
  fi
}

if [[ ! -f "$checkpoint_sidecar" ]]; then
  print -u2 "best checkpoint sidecar is missing: $checkpoint_sidecar"
  exit 2
fi
if [[ ! -f "$run_completed" ]]; then
  print -u2 "completed training marker is missing: $run_completed"
  exit 2
fi
if [[ -e "$run_failed" ]]; then
  print -u2 "completed training run has a failure marker: $run_failed"
  exit 2
fi
if [[ ! -f "$train_report" ]]; then
  print -u2 "completed train report is missing: $train_report"
  exit 2
fi
if [[ ! -f "$training_source_revision_file" ]] ||
   [[ $(<"$training_source_revision_file") != "$expected_training_revision" ]]; then
  print -u2 "training source revision is missing or mismatched"
  exit 2
fi
if ! /usr/bin/python3 -c '
import json
import pathlib
import sys

sidecar_path, report_path, run_id, step, recipe, config = sys.argv[1:]
step = int(step)
sidecar = json.load(open(sidecar_path))
report = json.load(open(report_path))
provenance = sidecar["meta"]["provenance"]
expected_sidecar = {
    "run_id": run_id,
    "step": step,
    "recipe": recipe,
    "weights_file": f"weights-{step}.helw",
}
if provenance != expected_sidecar:
    raise SystemExit(
        f"checkpoint provenance mismatch: expected {expected_sidecar!r}, got {provenance!r}"
    )
expected_report = {
    "experiment_name": run_id,
    "steps": step,
    "max_steps": step,
    "windows": 384,
    "max_windows": 384,
    "config_hash": config,
    "recipe_hash": recipe,
}
actual_report = {key: report.get(key) for key in expected_report}
if actual_report != expected_report:
    raise SystemExit(
        f"train report provenance mismatch: expected {expected_report!r}, got {actual_report!r}"
    )
best = report.get("best_checkpoint") or {}
if best.get("completed_steps") != step:
    raise SystemExit(
        f"best checkpoint step mismatch: expected {step}, got {best.get('"'"'completed_steps'"'"')!r}"
    )
weights = pathlib.Path(sidecar_path).parent / provenance["weights_file"]
if not weights.is_file():
    raise SystemExit(f"checkpoint weights are missing: {weights}")
' "$checkpoint_sidecar" "$train_report" "$expected_run_id" "$expected_step" \
  "$expected_recipe" "$expected_config"; then
  exit 2
fi
require_checkpoint_digests

source_revision=$(git -C "$repo" rev-parse HEAD)
require_unchanged_source() {
  if [[ $(git -C "$repo" rev-parse HEAD) != "$source_revision" ]] ||
     [[ -n $(git -C "$repo" status --porcelain=v1 --untracked-files=normal) ]]; then
    print -u2 "source revision or worktree changed during signed FiLM evaluation"
    return 2
  fi
}

require_unchanged_source
if [[ -e "$completed" ]]; then
  print -u2 "refusing to overwrite completed signed FiLM evaluation: $out"
  exit 2
fi
if ! mkdir "$claim" 2>/dev/null; then
  print -u2 "refusing concurrent or repeated signed FiLM evaluation: $claim"
  exit 2
fi

record_exit() {
  local exit_code=$?
  if (( exit_code != 0 )); then
    rm -f "$completed" "$claim/completed"
    print "exit_status=$exit_code" > "$failed"
    print "exit_status=$exit_code" > "$claim/failed"
  fi
}
trap record_exit EXIT

exec > >(tee -a "$out/signed-film-evaluation.log") 2>&1
print "started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "git_head=$source_revision"

cd "$repo"
CARGO_TARGET_DIR="$target_dir" cargo build --locked -p helena-cli
require_unchanged_source

"$bin" vae-reconstruct \
  --config "$experiment/experiment.toml" \
  --checkpoint "$checkpoint" \
  --recipe-hash "$expected_recipe" \
  --audio "$repo/corpus/000000.flac" \
  --audio "$repo/corpus/000001.flac" \
  --audio "$repo/corpus/000002.flac" \
  --out "$out/signed-film-reconstructions" \
  --max-windows 384 \
  --limit 6 \
  --backend wgpu \
  --batch-size 2 \
  > "$claim/reconstruction-report.json"

if ! /usr/bin/python3 -c '
import json
import math
import sys

report_path, repo, checkpoint, run_id, step, recipe, config = sys.argv[1:]
step = int(step)
report = json.load(open(report_path))
expected = {
    "checkpoint": checkpoint,
    "checkpoint_run_id": run_id,
    "checkpoint_step": step,
    "recipe_hash": recipe,
    "config_hash": config,
    "backend": "wgpu",
    "batch_size": 2,
    "audio_files": 3,
    "windows": 384,
    "max_windows": 384,
    "exported_pairs": 6,
}
actual = {key: report.get(key) for key in expected}
if actual != expected:
    raise SystemExit(
        f"signed FiLM report denominator mismatch: expected {expected!r}, got {actual!r}"
    )
expected_inputs = [
    {
        "path": f"{repo}/corpus/000000.flac",
        "sha256": "sha256:1c0ff58dd0fe7864250d2cb0e8d71eef399a10141c473fb930b2d20e4ae1c9eb",
    },
    {
        "path": f"{repo}/corpus/000001.flac",
        "sha256": "sha256:808dc902cce2340106ec5baac9bf041b1e2edad5299eaf6564ddeeadfe1109cf",
    },
    {
        "path": f"{repo}/corpus/000002.flac",
        "sha256": "sha256:7dac2a1e8b8dfb2bdfca0dabce25a9f5cd1ebfdf64ee0cec12489c0b7b51c58d",
    },
]
if report.get("input_audio") != expected_inputs:
    raise SystemExit(
        f"signed FiLM report input mismatch: expected {expected_inputs!r}, "
        f"got {report.get('"'"'input_audio'"'"')!r}"
    )

axis_keys = {"tracking", "response"}
def validate_responsiveness(name, value):
    if not isinstance(value, dict) or set(value) != {"energy", "spectral"}:
        raise SystemExit(f"{name} responsiveness is incomplete: {value!r}")
    for axis_name in ("energy", "spectral"):
        axis = value[axis_name]
        if not isinstance(axis, dict) or set(axis) != axis_keys:
            raise SystemExit(f"{name} {axis_name} axis is incomplete: {axis!r}")
        tracking = axis["tracking"]
        response = axis["response"]
        if (
            type(tracking) not in (int, float)
            or not math.isfinite(tracking)
            or not -1 <= tracking <= 1
        ):
            raise SystemExit(f"{name} {axis_name} tracking is invalid: {tracking!r}")
        if type(response) not in (int, float) or not math.isfinite(response) or response < 0:
            raise SystemExit(f"{name} {axis_name} response is invalid: {response!r}")

validate_responsiveness("trained", report.get("responsiveness"))
counterfactual = report.get("film_counterfactual_responsiveness")
if not isinstance(counterfactual, dict) or set(counterfactual) != {
    "placement",
    "identity",
    "zero_conditioning",
}:
    raise SystemExit(f"signed FiLM counterfactual state is incomplete: {counterfactual!r}")
if counterfactual["placement"] != "body_film":
    raise SystemExit(f"wrong signed FiLM placement: {counterfactual['"'"'placement'"'"']!r}")
validate_responsiveness("identity", counterfactual["identity"])
validate_responsiveness("zero conditioning", counterfactual["zero_conditioning"])

pairs = report.get("pairs")
if not isinstance(pairs, list) or len(pairs) != 6:
    raise SystemExit(f"signed FiLM report needs exactly six pairs, got {pairs!r}")
expected_film_keys = {
    "waveform_without_body_film_rms",
    "waveform_without_body_film_to_waveform_rms_ratio",
    "waveform_with_zero_conditioning_rms",
    "waveform_with_zero_conditioning_to_waveform_rms_ratio",
    "total_effect_rms",
    "total_effect_to_waveform_rms_ratio",
    "zero_conditioning_effect_rms",
    "zero_conditioning_effect_to_waveform_rms_ratio",
    "zero_conditioning_effect_to_total_effect_rms_ratio",
    "feature_effect_rms",
    "feature_effect_to_waveform_rms_ratio",
    "feature_effect_to_total_effect_rms_ratio",
    "effect_additive_residual_rms",
    "modulation",
}
rms_keys = {
    "waveform_without_body_film_rms",
    "waveform_with_zero_conditioning_rms",
    "total_effect_rms",
    "zero_conditioning_effect_rms",
    "feature_effect_rms",
    "effect_additive_residual_rms",
}
ratio_denominators = {
    "waveform_without_body_film_to_waveform_rms_ratio": "waveform_rms",
    "waveform_with_zero_conditioning_to_waveform_rms_ratio": "waveform_rms",
    "total_effect_to_waveform_rms_ratio": "waveform_rms",
    "zero_conditioning_effect_to_waveform_rms_ratio": "waveform_rms",
    "zero_conditioning_effect_to_total_effect_rms_ratio": "total_effect_rms",
    "feature_effect_to_waveform_rms_ratio": "waveform_rms",
    "feature_effect_to_total_effect_rms_ratio": "total_effect_rms",
}
expected_modulation_keys = {
    "body_channels",
    "frames",
    "scale_delta",
    "shift",
    "zero_conditioning_scale_delta",
    "zero_conditioning_shift",
    "feature_scale_delta",
    "feature_shift",
}
stats_keys = {"min", "mean", "max", "rms"}
for index, pair in enumerate(pairs):
    attribution = pair.get("decoder_attribution", {})
    if attribution.get("input_film") is not None:
        raise SystemExit(f"pair {index} unexpectedly contains input FiLM attribution")
    film = attribution.get("body_film")
    if not isinstance(film, dict) or set(film) != expected_film_keys:
        raise SystemExit(f"pair {index} has incomplete body FiLM attribution: {film!r}")
    for key in rms_keys:
        value = film.get(key)
        if type(value) not in (int, float) or not math.isfinite(value) or value < 0:
            raise SystemExit(f"pair {index} body FiLM metric {key} is invalid: {value!r}")
    waveform_rms = attribution.get("waveform_rms")
    if type(waveform_rms) not in (int, float) or not math.isfinite(waveform_rms) or waveform_rms < 0:
        raise SystemExit(f"pair {index} waveform RMS is invalid: {waveform_rms!r}")
    denominators = {
        "waveform_rms": waveform_rms,
        "total_effect_rms": film["total_effect_rms"],
    }
    for key, denominator_name in ratio_denominators.items():
        value = film.get(key)
        denominator = denominators[denominator_name]
        if denominator == 0:
            if value is not None:
                raise SystemExit(
                    f"pair {index} body FiLM ratio {key} must be null for zero denominator"
                )
        elif type(value) not in (int, float) or not math.isfinite(value) or value < 0:
            raise SystemExit(f"pair {index} body FiLM ratio {key} is invalid: {value!r}")
    if film["effect_additive_residual_rms"] > 1e-6:
        raise SystemExit(f"pair {index} body FiLM effects do not telescope")
    modulation = film["modulation"]
    if not isinstance(modulation, dict) or set(modulation) != expected_modulation_keys:
        raise SystemExit(f"pair {index} has incomplete body FiLM modulation: {modulation!r}")
    if modulation["body_channels"] != 64 or modulation["frames"] != 1500:
        raise SystemExit(f"pair {index} has wrong body FiLM modulation shape: {modulation!r}")
    for component_name in expected_modulation_keys - {"body_channels", "frames"}:
        stats = modulation[component_name]
        if not isinstance(stats, dict) or set(stats) != stats_keys:
            raise SystemExit(
                f"pair {index} body FiLM component {component_name} is incomplete: {stats!r}"
            )
        values = [stats[key] for key in ("min", "mean", "max", "rms")]
        if not all(type(value) in (int, float) and math.isfinite(value) for value in values):
            raise SystemExit(
                f"pair {index} body FiLM component {component_name} is non-finite: {stats!r}"
            )
        if stats["min"] > stats["mean"] or stats["mean"] > stats["max"] or stats["rms"] < 0:
            raise SystemExit(
                f"pair {index} body FiLM component {component_name} has invalid ordering: {stats!r}"
            )
' "$claim/reconstruction-report.json" "$repo" "$checkpoint" "$expected_run_id" \
  "$expected_step" "$expected_recipe" "$expected_config"; then
  exit 2
fi

require_checkpoint_digests
require_unchanged_source
mv "$claim/reconstruction-report.json" "$report"
rm -f "$failed"
require_checkpoint_digests
require_unchanged_source
touch "$claim/completed"
require_checkpoint_digests
require_unchanged_source
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
touch "$completed"
