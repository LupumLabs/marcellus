#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
experiment="$repo/experiments/synth12-fine-detail-head-bounded-latent-skip-frame-energy-body-film-correction1-mlp3232-gain025-lr3e4"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-fine-detail-head-bounded-latent-skip-frame-energy-body-film-correction1-mlp3232-gain025-lr3e4"
checkpoint="$out/checkpoint/best"
claim="$out/.best-evaluation-claim"
target_dir="$claim/cargo-target"
bin="$target_dir/debug/helena"
training_failed="$out/failed"
training_completed="$out/completed"
run_source_revision_file="$out/source-revision"

source_revision=$(git -C "$repo" rev-parse HEAD)

require_unchanged_source() {
  if [[ $(git -C "$repo" rev-parse HEAD) != "$source_revision" ]] ||
     [[ -n $(git -C "$repo" status --porcelain=v1 --untracked-files=normal) ]]; then
    print -u2 "source revision or worktree changed: $repo"
    return 2
  fi
}

require_unchanged_source
if [[ ! -f "$run_source_revision_file" ]]; then
  print -u2 "run source revision is missing: $run_source_revision_file"
  exit 2
fi
run_source_revision=$(<"$run_source_revision_file")
if [[ "$run_source_revision" != "$source_revision" ]]; then
  print -u2 "run source revision does not match HEAD: $run_source_revision"
  exit 2
fi
if [[ ! -f "$checkpoint/vae-checkpoint.json" ]]; then
  print -u2 "best checkpoint is missing: $checkpoint"
  exit 2
fi
if [[ ! -f "$training_failed" ]]; then
  print -u2 "failed training marker is missing: $training_failed"
  exit 2
fi
if [[ -e "$training_completed" ]]; then
  print -u2 "best-checkpoint recovery is invalid for a completed run: $training_completed"
  exit 2
fi
if [[ -e "$out/best-evaluation-completed" ]]; then
  print -u2 "refusing to overwrite completed best-checkpoint evaluation: $out"
  exit 2
fi
if ! mkdir "$claim" 2>/dev/null; then
  print -u2 "refusing concurrent or repeated best-checkpoint evaluation: $claim"
  exit 2
fi

record_exit() {
  local exit_code=$?
  if (( exit_code != 0 )); then
    print "exit_status=$exit_code" > "$out/best-evaluation-failed"
    print "exit_status=$exit_code" > "$claim/failed"
  fi
}
trap record_exit EXIT

exec > >(tee -a "$out/best-evaluation.log") 2>&1
print "started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "git_head=$source_revision"

cd "$repo"
CARGO_TARGET_DIR="$target_dir" cargo build --locked -p helena-cli
require_unchanged_source

recipe_hash=$(/usr/bin/python3 -c \
  'import json,sys; print(json.load(open(sys.argv[1]))["meta"]["provenance"]["recipe"])' \
  "$checkpoint/vae-checkpoint.json")
print "recipe_hash=$recipe_hash"

common_audio=(
  --audio "$repo/corpus/000000.flac"
  --audio "$repo/corpus/000001.flac"
  --audio "$repo/corpus/000002.flac"
)

"$bin" active-rank \
  --config "$experiment/experiment.toml" \
  --checkpoint "$checkpoint" \
  --recipe-hash "$recipe_hash" \
  "${common_audio[@]}" \
  --out "$out/best-active-rank.json" \
  --max-windows 384 \
  --backend wgpu \
  --batch-size 64 \
  > "$out/best-active-rank-report.json"

"$bin" vae-reconstruct \
  --config "$experiment/experiment.toml" \
  --checkpoint "$checkpoint" \
  --recipe-hash "$recipe_hash" \
  "${common_audio[@]}" \
  --out "$out/best-reconstructions" \
  --max-windows 384 \
  --limit 6 \
  --backend wgpu \
  --batch-size 2 \
  > "$out/best-reconstruction-report.json"

rm -f "$out/best-evaluation-failed"
require_unchanged_source
touch "$claim/completed"
require_unchanged_source
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
touch "$out/best-evaluation-completed"
