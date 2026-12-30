#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
experiment="$repo/experiments/synth12-carrier-shape-level010-phase-expanded-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-carrier-shape-level010-phase-expanded-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
checkpoint="$out/checkpoint/best"
bin="${HELENA_BIN:-target/release/helena}"
claim="$out/.best-evaluation-claim"
training_failed="$out/failed"
training_completed="$out/completed"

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
print "git_head=$(git -C "$repo" rev-parse HEAD)"

cd "$repo"
cargo build -p helena-cli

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
touch "$claim/completed"
touch "$out/best-evaluation-completed"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
