#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
arm=synth12-carrier-shape-level010-residual-split20x4-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4
experiment="$repo/experiments/$arm"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/$arm"
evaluation="$out/posterior-diagnostics"
target_dir="$out/cargo-target"
bin="$target_dir/release/helena"
checkpoint="$out/checkpoint"
weights="$checkpoint/vae-weights-1152-a8dd08d0f6041d0de2721a0298d6e943f82d3b72a9aea64c648341398a91b9bf.helw"

expected_training_revision=d3bc9aa706c8c58b873f55ef82ff0c3b20d1a454
expected_recipe=sha256:d8e827fe116e4971050d01033bad6966340aeccd8e7eaf3a5bd825b54e406bab
expected_config=sha256:6261416a206e167f4e50b71eac86f521f6b527e58dd192b69595db39cb614568
expected_audio_000000_sha256=1c0ff58dd0fe7864250d2cb0e8d71eef399a10141c473fb930b2d20e4ae1c9eb
expected_audio_000001_sha256=808dc902cce2340106ec5baac9bf041b1e2edad5299eaf6564ddeeadfe1109cf
expected_audio_000002_sha256=7dac2a1e8b8dfb2bdfca0dabce25a9f5cd1ebfdf64ee0cec12489c0b7b51c58d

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
  require_digest "$repo/corpus/000000.flac" "$expected_audio_000000_sha256"
  require_digest "$repo/corpus/000001.flac" "$expected_audio_000001_sha256"
  require_digest "$repo/corpus/000002.flac" "$expected_audio_000002_sha256"
  require_digest "$checkpoint/vae-checkpoint.json" dd80a5e7291ac04732151d64bc887193cc166bdd5bb855e6dbd5fb0a3eafdd03
  require_digest "$weights" a8dd08d0f6041d0de2721a0298d6e943f82d3b72a9aea64c648341398a91b9bf
  require_digest "$out/train-report.json" 13561c6c6677d68cb502cda49d5c4b9ca689bf1a5d633c5d1bbaab0dc9deb458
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

common_audio=(
  --audio "$repo/corpus/000000.flac"
  --audio "$repo/corpus/000001.flac"
  --audio "$repo/corpus/000002.flac"
)

"$bin" active-rank \
  --config "$experiment/experiment.toml" \
  --checkpoint "$checkpoint" \
  --recipe-hash "$expected_recipe" \
  "${common_audio[@]}" \
  --out "$evaluation/active-rank.json" \
  --max-windows 384 \
  --backend cpu \
  --batch-size 64 \
  > "$evaluation/report.json"

/usr/bin/python3 - "$evaluation/report.json" "$evaluation/active-rank.json" \
  "$arm" "$expected_recipe" "$expected_config" \
  "$expected_audio_000000_sha256" "$expected_audio_000001_sha256" \
  "$expected_audio_000002_sha256" <<'PY'
import json
import math
import sys

report_path, artifact_path, arm, recipe, config, audio_0, audio_1, audio_2 = sys.argv[1:]
with open(report_path, encoding="utf-8") as stream:
    report = json.load(stream)
with open(artifact_path, encoding="utf-8") as stream:
    artifact = json.load(stream)

expected = {
    "project": "helena",
    "experiment_name": arm,
    "backend": "cpu",
    "batch_size": 64,
    "audio_files": 3,
    "windows": 384,
    "max_windows": 384,
    "sample_rate": 48000,
    "channels": 2,
    "recipe_hash": recipe,
    "checkpoint_run_id": arm,
    "checkpoint_step": 1152,
    "config_hash": config,
    "latent_dim": 20,
    "observation_count": 144000,
}
for key, value in expected.items():
    if report.get(key) != value:
        raise SystemExit(f"report {key} mismatch: {report.get(key)!r}")
expected_audio = ["sha256:" + value for value in (audio_0, audio_1, audio_2)]
if [item["sha256"] for item in report["input_audio"]] != expected_audio:
    raise SystemExit("report input digest mismatch")

if artifact.get("checkpoint") != {
    "run_id": arm,
    "step": 1152,
    "recipe_hash": recipe,
}:
    raise SystemExit("artifact checkpoint provenance mismatch")
if artifact.get("observation_count") != 144000 or artifact.get("latent_dim") != 20:
    raise SystemExit("artifact latent shape mismatch")

signal = artifact.get("posterior_mean_variance")
noise = artifact.get("mean_posterior_variance")
mean_kl = artifact.get("mean_kl")
if not all(isinstance(values, list) and len(values) == 20 for values in (signal, noise, mean_kl)):
    raise SystemExit("artifact posterior diagnostic width mismatch")
if not all(math.isfinite(v) and v >= 0.0 for v in (signal + noise + mean_kl)):
    raise SystemExit("artifact posterior diagnostics must be finite and non-negative")

layout = artifact.get("latent_layout")
if layout != report.get("latent_layout"):
    raise SystemExit("artifact and CLI latent layouts differ")
if layout.get("type") != "residual_split":
    raise SystemExit("artifact latent layout is not residual_split")
body = layout.get("body", {})
residual = layout.get("residual", {})
for partition, start, width in ((body, 0, 16), (residual, 16, 4)):
    if partition.get("start_dim") != start or partition.get("latent_dim") != width:
        raise SystemExit("artifact latent partition shape mismatch")
    if not 0 <= partition.get("active_rank", -1) <= width:
        raise SystemExit("artifact local active rank is out of range")
    for key in ("posterior_mean_variance", "mean_posterior_variance", "signal_to_noise_ratio", "mean_kl"):
        value = partition.get(key)
        if not isinstance(value, (int, float)) or not math.isfinite(value) or value < 0.0:
            raise SystemExit(f"artifact partition {key} is invalid")

def close(actual, expected):
    return math.isclose(actual, expected, rel_tol=1e-9, abs_tol=1e-12)

for partition, start, end in ((body, 0, 16), (residual, 16, 20)):
    if not close(partition["posterior_mean_variance"], sum(signal[start:end])):
        raise SystemExit("partition posterior-mean variance does not match coordinates")
    if not close(partition["mean_posterior_variance"], sum(noise[start:end])):
        raise SystemExit("partition posterior noise does not match coordinates")
    if not close(partition["mean_kl"], sum(mean_kl[start:end])):
        raise SystemExit("partition mean KL does not match coordinates")
if not close(body["variance_fraction"] + residual["variance_fraction"], 1.0):
    raise SystemExit("partition variance fractions do not sum to one")
if not close(body["dominant_component_mass"] + residual["dominant_component_mass"], 1.0):
    raise SystemExit("partition dominant-component masses do not sum to one")
PY

require_unchanged_source
require_source_evidence
artifact_digest=$(shasum -a 256 "$evaluation/active-rank.json" | awk '{print $1}')
print "active_rank_sha256=$artifact_digest"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')" > "$evaluation/completed"
