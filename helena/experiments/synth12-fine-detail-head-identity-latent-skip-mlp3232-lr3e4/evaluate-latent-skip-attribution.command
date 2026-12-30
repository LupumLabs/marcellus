#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
experiment="$repo/experiments/synth12-fine-detail-head-identity-latent-skip-mlp3232-lr3e4"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-fine-detail-head-identity-latent-skip-mlp3232-lr3e4"
checkpoint="$out/checkpoint/best"
bin="${HELENA_BIN:-target/release/helena}"
report="$out/latent-skip-attribution-reconstruction-report.json"
reconstructions="$out/latent-skip-attribution-reconstructions"
completed="$out/latent-skip-attribution-completed"
failed="$out/latent-skip-attribution-failed"

if [[ ! -f "$checkpoint/vae-checkpoint.json" ]]; then
  print -u2 "best checkpoint is missing: $checkpoint"
  exit 2
fi
if [[ -e "$report" || -e "$reconstructions" || -e "$completed" ]]; then
  print -u2 "refusing to overwrite latent-skip attribution outputs: $out"
  exit 2
fi

record_exit() {
  local exit_code=$?
  if (( exit_code != 0 )); then
    print "exit_status=$exit_code" > "$failed"
  fi
}
trap record_exit EXIT

exec > >(tee -a "$out/latent-skip-attribution.log") 2>&1
print "started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "git_head=$(git -C "$repo" rev-parse HEAD)"

cd "$repo"
cargo build -p helena-cli

recipe_hash=$(/usr/bin/python3 -c \
  'import json,sys; print(json.load(open(sys.argv[1]))["meta"]["provenance"]["recipe"])' \
  "$checkpoint/vae-checkpoint.json")
print "recipe_hash=$recipe_hash"

"$bin" vae-reconstruct \
  --config "$experiment/experiment.toml" \
  --checkpoint "$checkpoint" \
  --recipe-hash "$recipe_hash" \
  --audio "$repo/corpus/000000.flac" \
  --audio "$repo/corpus/000001.flac" \
  --audio "$repo/corpus/000002.flac" \
  --out "$reconstructions" \
  --max-windows 384 \
  --limit 6 \
  --backend wgpu \
  --batch-size 2 \
  > "$report"

rm -f "$failed"
touch "$completed"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
