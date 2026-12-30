#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
experiment="$repo/experiments/synth12-fine-detail-head-bounded-latent-skip-frame-energy-variation005-correction1-mlp3232-gain025-lr3e4"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-fine-detail-head-bounded-latent-skip-frame-energy-variation005-correction1-mlp3232-gain025-lr3e4"
bin="${HELENA_BIN:-target/release/helena}"

mkdir -p "$run_root"
if ! mkdir "$out" 2>/dev/null; then
  print -u2 "refusing to overwrite existing run: $out"
  exit 2
fi

record_exit() {
  local exit_code=$?
  if (( exit_code != 0 )); then
    print "exit_status=$exit_code" > "$out/failed"
  fi
}
trap record_exit EXIT

exec > >(tee -a "$out/run.log") 2>&1
print "started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "git_head=$(git -C "$repo" rev-parse HEAD)"

cd "$repo"
cargo build -p helena-cli
export HELENA_TRAIN_PROGRESS=1

common_audio=(
  --audio "$repo/corpus/000000.flac"
  --audio "$repo/corpus/000001.flac"
  --audio "$repo/corpus/000002.flac"
)

"$bin" train-vae \
  --config "$experiment/experiment.toml" \
  --vae-config "$experiment/vae.toml" \
  "${common_audio[@]}" \
  --out "$out/checkpoint" \
  --max-windows 384 \
  --backend wgpu \
  > "$out/train-report.json"

recipe_hash=$(/usr/bin/python3 -c \
  'import json,sys; print(json.load(open(sys.argv[1]))["recipe_hash"])' \
  "$out/train-report.json")
print "recipe_hash=$recipe_hash"

"$bin" active-rank \
  --config "$experiment/experiment.toml" \
  --checkpoint "$out/checkpoint" \
  --recipe-hash "$recipe_hash" \
  "${common_audio[@]}" \
  --out "$out/active-rank.json" \
  --max-windows 384 \
  --backend wgpu \
  --batch-size 64 \
  > "$out/active-rank-report.json"

"$bin" vae-reconstruct \
  --config "$experiment/experiment.toml" \
  --checkpoint "$out/checkpoint" \
  --recipe-hash "$recipe_hash" \
  "${common_audio[@]}" \
  --out "$out/reconstructions" \
  --max-windows 384 \
  --limit 6 \
  --backend wgpu \
  --batch-size 2 \
  > "$out/reconstruction-report.json"

touch "$out/completed"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
