#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
experiment="$repo/experiments/synth12-fine-detail-head-bounded-latent-skip-frame-energy-film-correction1-mlp3232-gain025-lr3e4"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-fine-detail-head-bounded-latent-skip-frame-energy-film-correction1-mlp3232-gain025-lr3e4"
checkpoint="$out/checkpoint/best"
bin="${HELENA_BIN:-target/release/helena}"
claim="$out/.centered-projection-evaluation-claim"
completed="$out/centered-projection-evaluation-completed"
failed="$out/centered-projection-evaluation-failed"
report="$out/centered-projection-reconstruction-report.json"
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
if [[ -e "$completed" ]]; then
  print -u2 "refusing to overwrite completed centered projection evaluation: $out"
  exit 2
fi
if ! mkdir "$claim" 2>/dev/null; then
  print -u2 "refusing concurrent or repeated centered projection evaluation: $claim"
  exit 2
fi

record_exit() {
  local exit_code=$?
  if (( exit_code != 0 )); then
    print "exit_status=$exit_code" > "$failed"
    print "exit_status=$exit_code" > "$claim/failed"
  fi
}
trap record_exit EXIT

exec > >(tee -a "$out/centered-projection-evaluation.log") 2>&1
print "started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "git_head=$(git -C "$repo" rev-parse HEAD)"

cd "$repo"
cargo build -p helena-cli

print "recipe_hash=$expected_recipe"

"$bin" vae-reconstruct \
  --config "$experiment/experiment.toml" \
  --checkpoint "$checkpoint" \
  --recipe-hash "$expected_recipe" \
  --audio "$repo/corpus/000000.flac" \
  --audio "$repo/corpus/000001.flac" \
  --audio "$repo/corpus/000002.flac" \
  --out "$out/centered-projection-reconstructions" \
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
        f"projection report denominator mismatch: expected {expected!r}, got {actual!r}"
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
        f"projection report input mismatch: expected {expected_inputs!r}, "
        f"got {report.get('"'"'input_audio'"'"')!r}"
    )
pairs = report.get("pairs")
if not isinstance(pairs, list) or len(pairs) != 6:
    raise SystemExit(f"projection report needs exactly six pairs, got {pairs!r}")
for index, pair in enumerate(pairs):
    latent_skip = pair.get("decoder_attribution", {}).get("latent_skip")
    bounded = latent_skip.get("bounded") if isinstance(latent_skip, dict) else None
    gain = bounded.get("gain") if isinstance(bounded, dict) else None
    if not isinstance(gain, dict) or gain.get("maximum_absolute") != 0.25:
        raise SystemExit(f"pair {index} is missing the bounded gain diagnostic")
    for key in (
        "effective",
        "absolute_fraction_of_maximum",
    ):
        value = gain.get(key)
        if not isinstance(value, (int, float)) or not math.isfinite(value):
            raise SystemExit(f"pair {index} bounded gain {key} is not finite")
    for key in (
        "positive_maximum_effect_rms",
        "positive_maximum_effect_to_effect_rms_ratio",
        "negative_maximum_effect_rms",
        "negative_maximum_effect_to_effect_rms_ratio",
    ):
        value = bounded.get(key)
        if not isinstance(value, (int, float)) or not math.isfinite(value) or value < 0:
            raise SystemExit(f"pair {index} bounded diagnostic {key} is invalid")
    decomposition = bounded.get("projection_decomposition")
    if not isinstance(decomposition, dict) or set(decomposition) != {
        "weight_only",
        "temporally_centered_weight_only",
        "bias_only",
    }:
        raise SystemExit(f"pair {index} has invalid projection decomposition")
    for component_name, component in decomposition.items():
        if not isinstance(component, dict):
            raise SystemExit(
                f"pair {index} projection component {component_name} is invalid"
            )
        for key in (
            "positive_maximum_effect_rms",
            "positive_maximum_effect_to_effect_rms_ratio",
            "negative_maximum_effect_rms",
            "negative_maximum_effect_to_effect_rms_ratio",
        ):
            value = component.get(key)
            if not isinstance(value, (int, float)) or not math.isfinite(value) or value < 0:
                raise SystemExit(
                    f"pair {index} projection component {component_name} {key} is invalid"
                )
' "$claim/reconstruction-report.json" "$repo" "$checkpoint" "$expected_run_id" \
  "$expected_step" "$expected_recipe" "$expected_config"; then
  exit 2
fi

mv "$claim/reconstruction-report.json" "$report"
rm -f "$failed"
touch "$claim/completed"
touch "$completed"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
