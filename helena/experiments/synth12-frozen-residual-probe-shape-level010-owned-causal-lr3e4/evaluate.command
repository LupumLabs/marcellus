#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
experiment="$repo/experiments/synth12-frozen-residual-probe-shape-level010-owned-causal-lr3e4"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
source_run_root="${HELENA_SOURCE_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
probe_run="$run_root/synth12-frozen-residual-probe-shape-level010-owned-causal-lr3e4"
evaluation="$probe_run/held-out-evaluation"
target_dir="$evaluation/cargo-target"
bin="$target_dir/release/helena"
probe_checkpoint="$probe_run/checkpoint"
probe_sidecar="$probe_checkpoint/residual-probe-checkpoint.json"
probe_weights="$probe_checkpoint/residual-probe-weights-1152-556dbbe11a58f4e37b62653267314832219f459bda60f2184ed16649f6350147.helw"
probe_report="$probe_run/train-report.json"
probe_recipe=sha256:1f7b85655620203ff3b66ec6cdab632f729754a5cbdf953c3998fed5973ecfb0
expected_probe_sidecar_sha256=6e6eaaf5ccd70550193e3d1604b36886d62e18d99f859c428d0364b4f91570f3
expected_probe_weights_sha256=556dbbe11a58f4e37b62653267314832219f459bda60f2184ed16649f6350147
expected_probe_report_sha256=a32bda269d9c34ff2fdf05de04496740064dfb5c575df15c5ca22ea54af9ee5c

source_run="$source_run_root/synth12-carrier-shape-level010-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
source_checkpoint="$source_run/checkpoint"
source_sidecar="$source_checkpoint/vae-checkpoint.json"
source_weights="$source_checkpoint/weights-1152.helw"
source_report="$source_run/train-report.json"
source_recipe=sha256:9acbe99aefb50216408a11277ea5698cdfd956763d289182eed3672080569cd6
expected_source_sidecar_sha256=8bf533661632405e00d8c9157dd62a295fc7899841a5f41009d4bbede6de5e08
expected_source_weights_sha256=94a41b969d5c30e0408d9fb38e08faa645e0856c5647129b071644b572eaf0ac
expected_source_report_sha256=26ae67a9a11e3a2cbb498028bfaeaaab6860423dbf73a989fab34c91b514fbc6
expected_audio_sha256=7dac2a1e8b8dfb2bdfca0dabce25a9f5cd1ebfdf64ee0cec12489c0b7b51c58d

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

require_evidence() {
  if [[ ! -f "$probe_run/completed" || -e "$probe_run/failed" ]]; then
    print -u2 "residual-probe run is not completed: $probe_run"
    return 2
  fi
  if [[ ! -f "$source_run/completed" || -e "$source_run/failed" ]]; then
    print -u2 "source VAE run is not completed: $source_run"
    return 2
  fi
  require_digest "$probe_sidecar" "$expected_probe_sidecar_sha256"
  require_digest "$probe_weights" "$expected_probe_weights_sha256"
  require_digest "$probe_report" "$expected_probe_report_sha256"
  require_digest "$source_sidecar" "$expected_source_sidecar_sha256"
  require_digest "$source_weights" "$expected_source_weights_sha256"
  require_digest "$source_report" "$expected_source_report_sha256"
  require_digest "$repo/corpus/000002.flac" "$expected_audio_sha256"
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
require_evidence
if ! mkdir "$evaluation" 2>/dev/null; then
  print -u2 "refusing concurrent or repeated held-out evaluation: $evaluation"
  exit 2
fi

record_exit() {
  local exit_code=$?
  if (( exit_code != 0 )); then
    print "exit_status=$exit_code" > "$evaluation/failed"
  fi
}
trap record_exit EXIT

exec > >(tee -a "$evaluation/run.log") 2>&1
print "started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "git_head=$source_revision"
print "probe_recipe=$probe_recipe"
print "source_recipe=$source_recipe"
print -r -- "$source_revision" > "$evaluation/source-revision"

cd "$repo"
CARGO_TARGET_DIR="$target_dir" cargo build --locked --release -p helena-cli
require_unchanged_source
require_evidence
export HELENA_TRAIN_PROGRESS=1

report_tmp="$evaluation/report.json.tmp"
"$bin" evaluate-residual-probe \
  --config "$experiment/experiment.toml" \
  --checkpoint "$probe_checkpoint" \
  --recipe-hash "$probe_recipe" \
  --source-checkpoint "$source_checkpoint" \
  --audio "$repo/corpus/000002.flac" \
  --max-windows 6 \
  --backend wgpu \
  --batch-size 6 \
  --stream-block-frames 1 \
  > "$report_tmp"
mv "$report_tmp" "$evaluation/report.json"

/usr/bin/python3 - "$evaluation/report.json" "$probe_recipe" "$source_recipe" "$expected_probe_weights_sha256" "$expected_source_weights_sha256" "$expected_audio_sha256" <<'PY'
import json
import math
import sys

report_path, probe_recipe, source_recipe, probe_weights, source_weights, audio = sys.argv[1:]
report = json.load(open(report_path, encoding="utf-8"))

def require_finite(value, path="report"):
    if isinstance(value, bool) or value is None or isinstance(value, str):
        return
    if isinstance(value, (int, float)):
        if not math.isfinite(value):
            raise SystemExit(f"non-finite report value at {path}")
        return
    if isinstance(value, list):
        for index, item in enumerate(value):
            require_finite(item, f"{path}[{index}]")
        return
    if isinstance(value, dict):
        for key, item in value.items():
            require_finite(item, f"{path}.{key}")

require_finite(report)
if report["backend"] != "wgpu" or report["batch_size"] != 6:
    raise SystemExit("held-out report runtime mismatch")
if report["windows"] != 6 or report["max_windows"] != 6 or report["audio_files"] != 1:
    raise SystemExit("held-out report denominator mismatch")
if report["recipe_hash"] != probe_recipe:
    raise SystemExit("held-out report probe recipe mismatch")
if report["checkpoint_step"] != 1152:
    raise SystemExit("held-out report probe step mismatch")
if report["checkpoint_weights"] != "sha256:" + probe_weights:
    raise SystemExit("held-out report probe weights mismatch")
if report["source"]["recipe_hash"] != source_recipe or report["source"]["step"] != 1152:
    raise SystemExit("held-out report source identity mismatch")
if report["source"]["weights_fingerprint"] != "sha256:" + source_weights:
    raise SystemExit("held-out report source weights mismatch")
if [item["sha256"] for item in report["input_audio"]] != ["sha256:" + audio]:
    raise SystemExit("held-out report audio mismatch")
expected_controls = [
    "identity",
    "zero",
    "temporal_mean",
    "shuffled_latent_dimensions",
    "mismatched_next_window",
]
if [control["control"] for control in report["controls"]] != expected_controls:
    raise SystemExit("held-out report control order mismatch")
if any(len(control["pairs"]) != 6 for control in report["controls"]):
    raise SystemExit("held-out report pair denominator mismatch")
if set(report["attribution"]) != {"bias_only", "weight_conditioned_effect"}:
    raise SystemExit("held-out report attribution components mismatch")
if report["streaming"]["block_frames"] != 1:
    raise SystemExit("held-out report streaming block mismatch")
if report["streaming"]["max_abs_difference"] > 1e-5:
    raise SystemExit("held-out report streaming equivalence failed")
PY

require_unchanged_source
require_evidence
report_sha256=$(shasum -a 256 "$evaluation/report.json" | awk '{print $1}')
print "report_sha256=$report_sha256"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
touch "$evaluation/completed"
