#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
definition="$repo/experiments/synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64"
split="$repo/experiments/synth12-haar-macro-attention/frame-split.json"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64-regression-diagnostic-v1"
target_dir="$run_root/synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64-build-cache"
bin="$target_dir/release/helena"

source_run="$run_root/synth12-carrier-shape-level010-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
source_checkpoint="$source_run/checkpoint"
teacher_run="$run_root/synth12-haar-detail-probe-four-channel"
teacher_checkpoint="$teacher_run/checkpoint"
attention_run="$run_root/synth12-haar-macro-attention"
attention_checkpoint="$attention_run/checkpoint/best"
prior_run="$run_root/synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64"
prior_checkpoint="$prior_run/checkpoint/best"
prior_recipe=sha256:164ec137f48b12ee6eb6cf0633906631da25bc2b631bef5511e5c1e04c69e3ce
direct_run="$run_root/synth12-haar-macro-prior-direct-physical-haar-mlp256"
direct_checkpoint="$direct_run/checkpoint/best"
direct_recipe=sha256:e5714cc1764af42583dd69df638936b58b910266846edcf329f3858b39b11cc3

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

source_revision=$(git -C "$repo" rev-parse HEAD)

require_unchanged_source() {
  if [[ $(git -C "$repo" rev-parse HEAD) != "$source_revision" ]] ||
     [[ -n $(git -C "$repo" status --porcelain=v1 --untracked-files=normal) ]]; then
    print -u2 "source revision or worktree changed: $repo"
    return 2
  fi
}

require_evidence() {
  [[ -f "$prior_run/completed" && ! -e "$prior_run/failed" ]] || return 2
  [[ -f "$direct_run/completed" && ! -e "$direct_run/failed" ]] || return 2
  require_digest "$definition/experiment.toml" ea10b8d6bcc0edc019e10a613b8cf96afb3752b2fb0e4b47ea807c416a5a032c
  require_digest "$split" bf45371666adf5930d9b321346642d6155e85081192869578b4b26f48028279e
  require_digest "$prior_checkpoint/haar-macro-prior-checkpoint.json" f3f604a68ee1720f7040d88ca411ab5b4b9e6045fbe67562f89f02843dc6b7ff
  require_digest "$prior_checkpoint/haar-macro-prior-weights-3072-67530403695cf9e56602d8528e1668f694640925bd3b7c66daa1d419fce1c0c8.helw" 67530403695cf9e56602d8528e1668f694640925bd3b7c66daa1d419fce1c0c8
  require_digest "$direct_checkpoint/haar-macro-prior-checkpoint.json" 223ff9216b4f37563e206c1150e57e51843b0669c0e9c36cc7ff5ebd5246a00b
  require_digest "$direct_checkpoint/haar-macro-prior-weights-3072-ff0052333ad187ae207a145b0bb1d434e11ba57aa7778fe6653d9b238ff77c5b.helw" ff0052333ad187ae207a145b0bb1d434e11ba57aa7778fe6653d9b238ff77c5b
}

require_unchanged_source
require_evidence
/usr/bin/python3 -c 'import numpy; assert numpy.__version__ == "1.26.2", numpy.__version__'
if ! mkdir "$out" 2>/dev/null; then
  print -u2 "refusing to overwrite existing diagnostic: $out"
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
require_evidence

audio=(
  "$repo/corpus/000000.flac"
  "$repo/corpus/000001.flac"
  "$repo/corpus/000002.flac"
)
seeds=(101 211 307 401 503 601 701 809)

run_population() {
  local population=$1
  "$bin" evaluate-haar-macro-prior \
    --config "$definition/experiment.toml" \
    --checkpoint "$prior_checkpoint" \
    --recipe-hash "$prior_recipe" \
    --direct-baseline-checkpoint "$direct_checkpoint" \
    --direct-baseline-recipe-hash "$direct_recipe" \
    --attention-checkpoint "$attention_checkpoint" \
    --teacher-checkpoint "$teacher_checkpoint" \
    --source-checkpoint "$source_checkpoint" \
    --split "$split" \
    --training-max-windows 96 \
    --training-target-tokens 32 \
    --training-learning-contract stochastic-physical-haar-energy-mlp256-cap64 \
    --audio "${audio[@]}" \
    --evaluation-population "$population" \
    --max-windows 9 \
    --sample-seeds "${seeds[@]}" \
    --backend wgpu \
    --batch-size 1 \
    --preview-out "$out/${population}-previews" \
    > "$out/${population}-evaluation-report.json"
}

run_population training
run_population held-out

/usr/bin/python3 "$definition/diagnose_regression.py" \
  --training-report "$out/training-evaluation-report.json" \
  --training-previews "$out/training-previews" \
  --held-out-report "$out/held-out-evaluation-report.json" \
  --held-out-previews "$out/held-out-previews" \
  > "$out/diagnostic-report.json"

/usr/bin/python3 - "$out/diagnostic-report.json" <<'PY'
import json
import sys

report = json.load(open(sys.argv[1], encoding="utf-8"))
if report.get("schema_version") != 1:
    raise SystemExit("diagnostic schema mismatch")
if report.get("diagnosis") not in {
    "noise_signature_precedes_autoregressive_feedback",
    "held_out_generalization_gap",
    "noise_signature_emerges_under_autoregressive_feedback",
    "inconclusive",
}:
    raise SystemExit("diagnostic decision is outside the closed vocabulary")
PY

require_unchanged_source
require_evidence
shasum -a 256 \
  "$out/training-evaluation-report.json" \
  "$out/held-out-evaluation-report.json" \
  "$out/diagnostic-report.json"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')" | tee "$out/completed"
