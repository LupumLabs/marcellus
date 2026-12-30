#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
experiment="$repo/experiments/synth12-frozen-residual-probe-shape-level010-owned-causal-lr3e4"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
source_run_root="${HELENA_SOURCE_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-frozen-residual-probe-shape-level010-owned-causal-lr3e4"
target_dir="$out/cargo-target"
bin="$target_dir/release/helena"

source_run="$source_run_root/synth12-carrier-shape-level010-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
source_checkpoint="$source_run/checkpoint"
source_sidecar="$source_checkpoint/vae-checkpoint.json"
source_weights="$source_checkpoint/weights-1152.helw"
source_report="$source_run/train-report.json"
source_recipe=sha256:9acbe99aefb50216408a11277ea5698cdfd956763d289182eed3672080569cd6
expected_sidecar_sha256=8bf533661632405e00d8c9157dd62a295fc7899841a5f41009d4bbede6de5e08
expected_weights_sha256=94a41b969d5c30e0408d9fb38e08faa645e0856c5647129b071644b572eaf0ac
expected_report_sha256=26ae67a9a11e3a2cbb498028bfaeaaab6860423dbf73a989fab34c91b514fbc6
expected_audio_000000_sha256=1c0ff58dd0fe7864250d2cb0e8d71eef399a10141c473fb930b2d20e4ae1c9eb
expected_audio_000001_sha256=808dc902cce2340106ec5baac9bf041b1e2edad5299eaf6564ddeeadfe1109cf
expected_audio_000002_sha256=7dac2a1e8b8dfb2bdfca0dabce25a9f5cd1ebfdf64ee0cec12489c0b7b51c58d

mkdir -p "$run_root"
exec 3>&1 4>&2
launch_id="$(date -u '+%Y%m%dT%H%M%SZ')-$$"
launch_log="$run_root/.synth12-frozen-residual-probe-shape-level010-owned-causal-lr3e4-launch-$launch_id.log"
: > "$launch_log"
print "launch_log=$launch_log" >&3
exec > "$launch_log" 2>&1
print "launch_started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "launch_log=$launch_log"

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

require_source_checkpoint() {
  if [[ ! -f "$source_run/completed" || -e "$source_run/failed" ]]; then
    print -u2 "accepted source run is not in its completed state: $source_run"
    return 2
  fi
  require_digest "$source_sidecar" "$expected_sidecar_sha256"
  require_digest "$source_weights" "$expected_weights_sha256"
  require_digest "$source_report" "$expected_report_sha256"
  require_digest "$repo/corpus/000000.flac" "$expected_audio_000000_sha256"
  require_digest "$repo/corpus/000001.flac" "$expected_audio_000001_sha256"
  require_digest "$repo/corpus/000002.flac" "$expected_audio_000002_sha256"
  /usr/bin/python3 - "$source_sidecar" "$source_recipe" <<'PY'
import json
import sys

sidecar, expected_recipe = sys.argv[1:]
meta = json.load(open(sidecar, encoding="utf-8"))["meta"]["provenance"]
if meta["recipe"] != expected_recipe:
    raise SystemExit("source checkpoint recipe mismatch")
if meta["step"] != 1152:
    raise SystemExit("source checkpoint step mismatch")
if meta["weights_file"] != "weights-1152.helw":
    raise SystemExit("source checkpoint weights filename mismatch")
PY
}

require_unchanged_source
require_source_checkpoint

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

exec 1>&3 2>&4
exec > >(tee -a "$out/run.log" >&3) 2>&1
print "started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "git_head=$source_revision"
print "source_recipe=$source_recipe"
print "source_weights_sha256=$expected_weights_sha256"
print -r -- "$source_revision" > "$out/source-revision"

cd "$repo"
CARGO_TARGET_DIR="$target_dir" cargo build --locked --release -p helena-cli
require_unchanged_source
require_source_checkpoint
export HELENA_TRAIN_PROGRESS=1

train_audio=(
  --audio "$repo/corpus/000000.flac"
  --audio "$repo/corpus/000001.flac"
)

"$bin" train-residual-probe \
  --config "$experiment/experiment.toml" \
  --probe-config "$experiment/probe.toml" \
  --source-checkpoint "$source_checkpoint" \
  --source-recipe-hash "$source_recipe" \
  "${train_audio[@]}" \
  --out "$out/checkpoint" \
  --max-windows 384 \
  --backend wgpu \
  --freeze-batch-size 16 \
  > "$out/train-report.json"

/usr/bin/python3 - "$out/train-report.json" "$source_recipe" "$expected_weights_sha256" "$expected_audio_000000_sha256" "$expected_audio_000001_sha256" <<'PY'
import json
import sys

report_path, expected_recipe, expected_weights, audio_0, audio_1 = sys.argv[1:]
report = json.load(open(report_path, encoding="utf-8"))
if report["backend"] != "wgpu":
    raise SystemExit("probe report backend mismatch")
if report["corpus_freeze"]["strategy"] != "wgpu_batched":
    raise SystemExit("probe report corpus-freeze strategy mismatch")
if report["corpus_freeze"]["batch_size"] != 16:
    raise SystemExit("probe report corpus-freeze batch size mismatch")
if report["max_steps"] != 1152 or report["steps"] != 1152:
    raise SystemExit("probe report training horizon mismatch")
if report["max_windows"] != 384 or report["windows"] != 384:
    raise SystemExit("probe report corpus denominator mismatch")
if len(report["input_audio"]) != 2:
    raise SystemExit("probe report training-source count mismatch")
if [item["sha256"] for item in report["input_audio"]] != ["sha256:" + audio_0, "sha256:" + audio_1]:
    raise SystemExit("probe report training-source digest mismatch")
if report["source"]["recipe_hash"] != expected_recipe:
    raise SystemExit("probe report source recipe mismatch")
if report["source"]["weights_fingerprint"] != "sha256:" + expected_weights:
    raise SystemExit("probe report source weights mismatch")
if report["source"]["step"] != 1152:
    raise SystemExit("probe report source step mismatch")
PY

require_unchanged_source
require_source_checkpoint
if [[ ! -f "$out/checkpoint/residual-probe-checkpoint.json" ]]; then
  print -u2 "final residual-probe checkpoint is missing"
  exit 2
fi

print "probe_recipe=$(/usr/bin/python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["recipe_hash"])' "$out/train-report.json")"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
touch "$out/completed"
