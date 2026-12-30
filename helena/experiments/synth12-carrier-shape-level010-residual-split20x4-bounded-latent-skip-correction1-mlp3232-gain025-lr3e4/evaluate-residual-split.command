#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
arm=synth12-carrier-shape-level010-residual-split20x4-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4
experiment="$repo/experiments/$arm"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/$arm"
evaluation="$out/residual-split-evaluation"
target_dir="$out/cargo-target"
bin="$target_dir/release/helena"
checkpoint="$out/checkpoint"
weights="$checkpoint/vae-weights-1152-a8dd08d0f6041d0de2721a0298d6e943f82d3b72a9aea64c648341398a91b9bf.helw"

expected_training_revision=d3bc9aa706c8c58b873f55ef82ff0c3b20d1a454
expected_recipe=sha256:d8e827fe116e4971050d01033bad6966340aeccd8e7eaf3a5bd825b54e406bab
expected_config=sha256:6261416a206e167f4e50b71eac86f521f6b527e58dd192b69595db39cb614568
expected_audio_sha256=7dac2a1e8b8dfb2bdfca0dabce25a9f5cd1ebfdf64ee0cec12489c0b7b51c58d

require_digest() {
  local evidence_path=$1
  local expected=$2
  if [[ ! -f "$evidence_path" ]]; then
    print -u2 "required evidence is missing: $evidence_path"
    return 2
  fi
  local actual
  actual=$(shasum -a 256 "$evidence_path" | awk '{print $1}')
  if [[ "$actual" != "$expected" ]]; then
    print -u2 "evidence digest mismatch: $evidence_path"
    return 2
  fi
}

require_source_evidence() {
  [[ $(<"$out/source-revision") == "$expected_training_revision" ]] || {
    print -u2 "training revision mismatch: $out/source-revision"
    return 2
  }
  require_digest "$repo/corpus/000002.flac" "$expected_audio_sha256"
  require_digest "$checkpoint/vae-checkpoint.json" dd80a5e7291ac04732151d64bc887193cc166bdd5bb855e6dbd5fb0a3eafdd03
  require_digest "$weights" a8dd08d0f6041d0de2721a0298d6e943f82d3b72a9aea64c648341398a91b9bf
  require_digest "$out/train-report.json" 13561c6c6677d68cb502cda49d5c4b9ca689bf1a5d633c5d1bbaab0dc9deb458
  require_digest "$out/active-rank-report.json" 23a114777f7390d9f4ab5223aab2447c7433d24ccd40a0e85ac43a903917c7c6
  require_digest "$out/reconstruction-report.json" c2eb6b64cd285aa78db74e4ce635cb48b480a0cffc1b4cea2c38bbb999d7d3c1
}

source_revision=$(git -C "$repo" rev-parse HEAD)
require_unchanged_source() {
  if [[ $(git -C "$repo" rev-parse HEAD) != "$source_revision" ]] ||
     [[ -n $(git -C "$repo" status --porcelain=v1 --untracked-files=normal) ]]; then
    print -u2 "source revision or worktree changed: $repo"
    return 2
  fi
}

require_unchanged_source
require_source_evidence
if ! mkdir "$evaluation" 2>/dev/null; then
  print -u2 "refusing to overwrite existing evaluation: $evaluation"
  exit 2
fi

record_exit() {
  local exit_code=$?
  if (( exit_code != 0 )); then
    print "exit_status=$exit_code" > "$evaluation/failed"
  fi
}
trap record_exit EXIT

exec > >(tee -a "$evaluation/evaluate.log") 2>&1
print "started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "git_head=$source_revision"
print -r -- "$source_revision" > "$evaluation/source-revision"

cd "$repo"
CARGO_TARGET_DIR="$target_dir" cargo build --locked --release -p helena-cli
require_unchanged_source
require_source_evidence

"$bin" evaluate-vae-residual-split \
  --config "$experiment/experiment.toml" \
  --checkpoint "$checkpoint" \
  --recipe-hash "$expected_recipe" \
  --audio "$repo/corpus/000002.flac" \
  --max-windows 6 \
  --backend cpu \
  --batch-size 6 \
  > "$evaluation/report.json"

/usr/bin/python3 - "$evaluation/report.json" "$arm" "$checkpoint" \
  "$expected_recipe" "$expected_config" "$expected_audio_sha256" <<'PY'
import json
import math
import sys

report_path, arm, checkpoint, recipe, config, audio = sys.argv[1:]
with open(report_path, encoding="utf-8") as stream:
    report = json.load(stream)

expected = {
    "project": "helena",
    "experiment_name": arm,
    "backend": "cpu",
    "batch_size": 6,
    "audio_files": 1,
    "windows": 6,
    "max_windows": 6,
    "sample_rate": 48000,
    "channels": 2,
    "checkpoint_dir": checkpoint,
    "recipe_hash": recipe,
    "checkpoint_run_id": arm,
    "checkpoint_step": 1152,
    "checkpoint_weights": "sha256:a8dd08d0f6041d0de2721a0298d6e943f82d3b72a9aea64c648341398a91b9bf",
    "config_hash": config,
    "latent_dim": 20,
    "body_latent_dim": 16,
    "residual_latent_dim": 4,
}
for key, value in expected.items():
    if report.get(key) != value:
        raise SystemExit(f"report {key} mismatch: {report.get(key)!r}")

if [item["sha256"] for item in report["input_audio"]] != ["sha256:" + audio]:
    raise SystemExit("report input digest mismatch")
control_names = [item["control"] for item in report["controls"]]
if control_names != [
    "identity",
    "zero_residual_suffix",
    "temporal_mean_residual_suffix",
    "rotated_residual_dimensions",
    "mismatched_next_window_residual_suffix",
]:
    raise SystemExit(f"report control order mismatch: {control_names!r}")
if any(len(item["pairs"]) != 6 for item in report["controls"]):
    raise SystemExit("report control denominator mismatch")
if set(report["attribution"]) != {
    "fine_detail_without_latent_skip",
    "latent_skip_effect",
}:
    raise SystemExit("report attribution mismatch")
if report["carrier_invariance"] != {
    "max_abs_difference": 0.0,
    "rms_difference": 0.0,
}:
    raise SystemExit(f"carrier invariance failed: {report['carrier_invariance']!r}")

def finite(value):
    if isinstance(value, float) and not math.isfinite(value):
        raise SystemExit("report contains a non-finite value")
    if isinstance(value, dict):
        for child in value.values():
            finite(child)
    elif isinstance(value, list):
        for child in value:
            finite(child)

finite(report)
PY

require_unchanged_source
require_source_evidence
report_digest=$(shasum -a 256 "$evaluation/report.json" | awk '{print $1}')
print "report_sha256=$report_digest"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')" > "$evaluation/completed"
