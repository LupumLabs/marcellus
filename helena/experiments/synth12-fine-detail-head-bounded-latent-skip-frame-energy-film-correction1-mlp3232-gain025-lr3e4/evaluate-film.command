#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
experiment="$repo/experiments/synth12-fine-detail-head-bounded-latent-skip-frame-energy-film-correction1-mlp3232-gain025-lr3e4"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-fine-detail-head-bounded-latent-skip-frame-energy-film-correction1-mlp3232-gain025-lr3e4"
checkpoint="$out/checkpoint/best"
target_dir="${CARGO_TARGET_DIR:-target}"
bin="$target_dir/debug/helena"
claim="$out/.film-attribution-evaluation-claim"
completed="$out/film-attribution-evaluation-completed"
failed="$out/film-attribution-evaluation-failed"
report="$out/film-attribution-reconstruction-report.json"
run_completed="$out/completed"
train_report="$out/train-report.json"
expected_run_id=synth12-fine-detail-head-bounded-latent-skip-frame-energy-film-correction1-mlp3232-gain025-lr3e4
expected_step=1152
expected_recipe=sha256:78bb3b2cf60216830c7434f732cad626420a4ecd4574f57c161cb6215949be9b
expected_config=sha256:8955c6b5be918fc2172deda9b1025b848bd26a9261191069c837f4e9ca95dea3

if [[ ! -f "$checkpoint/vae-checkpoint.json" ]]; then
  print -u2 "best checkpoint is missing: $checkpoint"
  exit 2
fi
if [[ ! -f "$run_completed" ]]; then
  print -u2 "completed training marker is missing: $run_completed"
  exit 2
fi
if [[ ! -f "$train_report" ]]; then
  print -u2 "completed train report is missing: $train_report"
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
' "$checkpoint/vae-checkpoint.json" "$train_report" "$expected_run_id" "$expected_step" \
  "$expected_recipe" "$expected_config"; then
  exit 2
fi
source_revision=$(git -C "$repo" rev-parse HEAD)
if [[ -n "$(git -C "$repo" status --porcelain --untracked-files=all)" ]]; then
  print -u2 "refusing FiLM attribution evaluation from a dirty source tree"
  exit 2
fi
if [[ -e "$completed" ]]; then
  print -u2 "refusing to overwrite completed FiLM attribution evaluation: $out"
  exit 2
fi
if ! mkdir "$claim" 2>/dev/null; then
  print -u2 "refusing concurrent or repeated FiLM attribution evaluation: $claim"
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

exec >> "$out/film-attribution-evaluation.log" 2>&1
print "started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "git_head=$source_revision"

cd "$repo"
cargo build -p helena-cli --locked --target-dir "$target_dir"

print "recipe_hash=$expected_recipe"

"$bin" vae-reconstruct \
  --config "$experiment/experiment.toml" \
  --checkpoint "$checkpoint" \
  --recipe-hash "$expected_recipe" \
  --audio "$repo/corpus/000000.flac" \
  --audio "$repo/corpus/000001.flac" \
  --audio "$repo/corpus/000002.flac" \
  --out "$out/film-attribution-reconstructions" \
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
        f"FiLM report denominator mismatch: expected {expected!r}, got {actual!r}"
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
        f"FiLM report input mismatch: expected {expected_inputs!r}, "
        f"got {report.get('"'"'input_audio'"'"')!r}"
    )
pairs = report.get("pairs")
if not isinstance(pairs, list) or len(pairs) != 6:
    raise SystemExit(f"FiLM report needs exactly six pairs, got {pairs!r}")
expected_film_keys = {
    "waveform_without_input_film_rms",
    "waveform_without_input_film_to_waveform_rms_ratio",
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
    "waveform_without_input_film_rms",
    "total_effect_rms",
    "zero_conditioning_effect_rms",
    "feature_effect_rms",
    "effect_additive_residual_rms",
}
ratio_denominators = {
    "waveform_without_input_film_to_waveform_rms_ratio": "waveform_rms",
    "total_effect_to_waveform_rms_ratio": "waveform_rms",
    "zero_conditioning_effect_to_waveform_rms_ratio": "waveform_rms",
    "zero_conditioning_effect_to_total_effect_rms_ratio": "total_effect_rms",
    "feature_effect_to_waveform_rms_ratio": "waveform_rms",
    "feature_effect_to_total_effect_rms_ratio": "total_effect_rms",
}
expected_modulation_keys = {
    "latent_dim",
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
    film = pair.get("decoder_attribution", {}).get("input_film")
    if not isinstance(film, dict) or set(film) != expected_film_keys:
        raise SystemExit(f"pair {index} has incomplete FiLM attribution: {film!r}")
    for key in rms_keys:
        value = film.get(key)
        if type(value) not in (int, float) or not math.isfinite(value) or value < 0:
            raise SystemExit(f"pair {index} FiLM metric {key} is invalid: {value!r}")
    waveform_rms = pair.get("decoder_attribution", {}).get("waveform_rms")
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
                    f"pair {index} FiLM ratio {key} must be null for zero denominator"
                )
        elif type(value) not in (int, float) or not math.isfinite(value) or value < 0:
            raise SystemExit(f"pair {index} FiLM ratio {key} is invalid: {value!r}")
    if film["effect_additive_residual_rms"] > 1e-6:
        raise SystemExit(f"pair {index} FiLM effects do not telescope")
    modulation = film["modulation"]
    if not isinstance(modulation, dict) or set(modulation) != expected_modulation_keys:
        raise SystemExit(f"pair {index} has incomplete FiLM modulation: {modulation!r}")
    if modulation["latent_dim"] != 16 or modulation["frames"] != 375:
        raise SystemExit(f"pair {index} has wrong FiLM modulation shape: {modulation!r}")
    for component_name in expected_modulation_keys - {"latent_dim", "frames"}:
        stats = modulation[component_name]
        if not isinstance(stats, dict) or set(stats) != stats_keys:
            raise SystemExit(
                f"pair {index} FiLM component {component_name} is incomplete: {stats!r}"
            )
        values = [stats[key] for key in ("min", "mean", "max", "rms")]
        if not all(type(value) in (int, float) and math.isfinite(value) for value in values):
            raise SystemExit(
                f"pair {index} FiLM component {component_name} is non-finite: {stats!r}"
            )
        if stats["min"] > stats["mean"] or stats["mean"] > stats["max"] or stats["rms"] < 0:
            raise SystemExit(
                f"pair {index} FiLM component {component_name} has invalid ordering: {stats!r}"
            )
' "$claim/reconstruction-report.json" "$repo" "$checkpoint" "$expected_run_id" \
  "$expected_step" "$expected_recipe" "$expected_config"; then
  exit 2
fi

if [[ $(git -C "$repo" rev-parse HEAD) != "$source_revision" ]]; then
  print -u2 "source revision changed during FiLM attribution evaluation"
  exit 2
fi
if [[ -n "$(git -C "$repo" status --porcelain --untracked-files=all)" ]]; then
  print -u2 "source tree became dirty during FiLM attribution evaluation"
  exit 2
fi
mv "$claim/reconstruction-report.json" "$report"
rm -f "$failed"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
touch "$claim/completed"
touch "$completed"
