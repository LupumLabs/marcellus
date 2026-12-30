#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
experiment="$repo/experiments/synth12-fine-detail-head-bounded-latent-skip-frame-energy-body-film-correction1-mlp3232-gain025-lr3e4"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-fine-detail-head-bounded-latent-skip-frame-energy-body-film-correction1-mlp3232-gain025-lr3e4"
target_dir="$out/cargo-target"
bin="$target_dir/debug/helena"

source_revision=$(git -C "$repo" rev-parse HEAD)

require_unchanged_source() {
  if [[ $(git -C "$repo" rev-parse HEAD) != "$source_revision" ]] ||
     [[ -n $(git -C "$repo" status --porcelain=v1 --untracked-files=normal) ]]; then
    print -u2 "source revision or worktree changed: $repo"
    return 2
  fi
}

require_unchanged_source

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
print "git_head=$source_revision"
print -r -- "$source_revision" > "$out/source-revision"

cd "$repo"
CARGO_TARGET_DIR="$target_dir" cargo build --locked -p helena-cli
require_unchanged_source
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

require_unchanged_source
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
touch "$out/completed"
