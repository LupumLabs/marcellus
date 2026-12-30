#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
arm=synth12-carrier-shape-level010-residual-split20x4-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4
experiment="$repo/experiments/$arm"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/$arm"
checkpoint="$out/checkpoint/best"
claim="$out/.best-evaluation-claim"
target_dir="$claim/cargo-target"
bin="$target_dir/release/helena"
expected_audio_000000_sha256=1c0ff58dd0fe7864250d2cb0e8d71eef399a10141c473fb930b2d20e4ae1c9eb
expected_audio_000001_sha256=808dc902cce2340106ec5baac9bf041b1e2edad5299eaf6564ddeeadfe1109cf
expected_audio_000002_sha256=7dac2a1e8b8dfb2bdfca0dabce25a9f5cd1ebfdf64ee0cec12489c0b7b51c58d

if [[ ! -f "$checkpoint/vae-checkpoint.json" ]]; then
  print -u2 "best checkpoint is missing: $checkpoint"
  exit 2
fi
if [[ ! -f "$out/failed" ]]; then
  print -u2 "failed training marker is missing: $out/failed"
  exit 2
fi
if [[ -e "$out/completed" ]]; then
  print -u2 "best-checkpoint recovery is invalid for a completed run: $out/completed"
  exit 2
fi
if [[ ! -f "$out/source-revision" ]]; then
  print -u2 "training source revision is missing: $out/source-revision"
  exit 2
fi

source_revision=$(<"$out/source-revision")
require_unchanged_source() {
  if [[ $(git -C "$repo" rev-parse HEAD) != "$source_revision" ]] ||
     [[ -n $(git -C "$repo" status --porcelain=v1 --untracked-files=normal) ]]; then
    print -u2 "source revision or worktree changed: $repo"
    return 2
  fi
}

require_digest() {
  local evidence_path=$1
  local expected=$2
  if [[ ! -f "$evidence_path" ]]; then
    print -u2 "required input is missing: $evidence_path"
    return 2
  fi
  local actual
  actual=$(shasum -a 256 "$evidence_path" | awk '{print $1}')
  if [[ "$actual" != "$expected" ]]; then
    print -u2 "input digest mismatch: $evidence_path"
    return 2
  fi
}

require_inputs() {
  require_digest "$repo/corpus/000000.flac" "$expected_audio_000000_sha256"
  require_digest "$repo/corpus/000001.flac" "$expected_audio_000001_sha256"
  require_digest "$repo/corpus/000002.flac" "$expected_audio_000002_sha256"
}

require_unchanged_source
require_inputs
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
CARGO_TARGET_DIR="$target_dir" cargo build --locked --release -p helena-cli
require_unchanged_source
require_inputs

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

/usr/bin/python3 - "$out/best-active-rank-report.json" \
  "$out/best-reconstruction-report.json" "$recipe_hash" \
  "$expected_audio_000000_sha256" "$expected_audio_000001_sha256" \
  "$expected_audio_000002_sha256" <<'PY'
import json
import sys

rank_path, recon_path, recipe, audio_0, audio_1, audio_2 = sys.argv[1:]
rank = json.load(open(rank_path, encoding="utf-8"))
recon = json.load(open(recon_path, encoding="utf-8"))
expected_audio = ["sha256:" + value for value in (audio_0, audio_1, audio_2)]
for name, report in (("active-rank", rank), ("reconstruction", recon)):
    if report["backend"] != "wgpu" or report["recipe_hash"] != recipe:
        raise SystemExit(f"{name} execution identity mismatch")
    if report["max_windows"] != 384 or report["windows"] != 384:
        raise SystemExit(f"{name} denominator mismatch")
    if [item["sha256"] for item in report["input_audio"]] != expected_audio:
        raise SystemExit(f"{name} input digest mismatch")
if rank["config_hash"] != recon["config_hash"]:
    raise SystemExit("evaluation config identity mismatch")
if rank["checkpoint_step"] != recon["checkpoint_step"]:
    raise SystemExit("evaluation checkpoint step mismatch")
if rank["latent_dim"] != 20 or rank["observation_count"] != 144000:
    raise SystemExit("active-rank latent shape mismatch")
if recon["batch_size"] != 2 or recon["exported_pairs"] != 6 or len(recon["pairs"]) != 6:
    raise SystemExit("reconstruction evidence-set mismatch")
PY

require_unchanged_source
require_inputs
rm -f "$out/best-evaluation-failed"
touch "$claim/completed"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
touch "$out/best-evaluation-completed"
