#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
arm=synth12-carrier-shape-level010-residual-split20x4-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4
experiment="$repo/experiments/$arm"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/$arm"
target_dir="$out/cargo-target"
bin="$target_dir/release/helena"

expected_audio_000000_sha256=1c0ff58dd0fe7864250d2cb0e8d71eef399a10141c473fb930b2d20e4ae1c9eb
expected_audio_000001_sha256=808dc902cce2340106ec5baac9bf041b1e2edad5299eaf6564ddeeadfe1109cf
expected_audio_000002_sha256=7dac2a1e8b8dfb2bdfca0dabce25a9f5cd1ebfdf64ee0cec12489c0b7b51c58d

mkdir -p "$run_root"
source_revision=$(git -C "$repo" rev-parse HEAD)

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
CARGO_TARGET_DIR="$target_dir" cargo build --locked --release -p helena-cli
require_unchanged_source
require_inputs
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

recipe_hash=$(/usr/bin/python3 - "$out/train-report.json" "$arm" \
  "$expected_audio_000000_sha256" "$expected_audio_000001_sha256" \
  "$expected_audio_000002_sha256" <<'PY'
import json
import sys

report_path, arm, audio_0, audio_1, audio_2 = sys.argv[1:]
report = json.load(open(report_path, encoding="utf-8"))
if report["experiment_name"] != arm:
    raise SystemExit("train report experiment mismatch")
if report["backend"] != "wgpu":
    raise SystemExit("train report backend mismatch")
if report["max_steps"] != 1152 or report["steps"] != 1152:
    raise SystemExit("train report horizon mismatch")
if report["max_windows"] != 384 or report["windows"] != 384:
    raise SystemExit("train report denominator mismatch")
expected_audio = ["sha256:" + value for value in (audio_0, audio_1, audio_2)]
if [item["sha256"] for item in report["input_audio"]] != expected_audio:
    raise SystemExit("train report input digest mismatch")
vae = report["vae"]
if vae["latent_dim"] != 20:
    raise SystemExit("train report total latent width mismatch")
if vae["latent_layout"] != {"type": "residual_split", "residual_dim": 4}:
    raise SystemExit("train report latent layout mismatch")
print(report["recipe_hash"])
PY
)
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

/usr/bin/python3 - "$out/active-rank-report.json" "$out/reconstruction-report.json" \
  "$recipe_hash" "$expected_audio_000000_sha256" "$expected_audio_000001_sha256" \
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
if rank["latent_dim"] != 20 or rank["observation_count"] != 144000:
    raise SystemExit("active-rank latent shape mismatch")
if recon["batch_size"] != 2 or recon["exported_pairs"] != 6 or len(recon["pairs"]) != 6:
    raise SystemExit("reconstruction evidence-set mismatch")
PY

require_unchanged_source
require_inputs
rm -f "$out/failed"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
touch "$out/completed"
