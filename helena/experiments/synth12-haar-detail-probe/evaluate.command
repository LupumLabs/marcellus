#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
experiment="$repo/experiments/synth12-haar-detail-probe"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
source_run_root="${HELENA_SOURCE_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
probe_run="$run_root/synth12-haar-detail-probe"
evaluation="$probe_run/held-out-evaluation"
target_dir="$probe_run/cargo-target"
bin="$target_dir/release/helena"
probe_checkpoint="$probe_run/checkpoint"
probe_sidecar="$probe_checkpoint/haar-detail-probe-checkpoint.json"
probe_report="$probe_run/train-report.json"

source_run="$source_run_root/synth12-carrier-shape-level010-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
source_checkpoint="$source_run/checkpoint"
source_sidecar="$source_checkpoint/vae-checkpoint.json"
source_weights="$source_checkpoint/weights-1152.helw"
source_report="$source_run/train-report.json"
source_recipe=sha256:9acbe99aefb50216408a11277ea5698cdfd956763d289182eed3672080569cd6
expected_source_sidecar_sha256=8bf533661632405e00d8c9157dd62a295fc7899841a5f41009d4bbede6de5e08
expected_source_weights_sha256=94a41b969d5c30e0408d9fb38e08faa645e0856c5647129b071644b572eaf0ac
expected_source_report_sha256=26ae67a9a11e3a2cbb498028bfaeaaab6860423dbf73a989fab34c91b514fbc6
expected_split_sha256=194dcbc8a39fb2e469e8f8a71f170783fe846b8a91b8c2c6b38d408c37b89bba
expected_audio_000000_sha256=1c0ff58dd0fe7864250d2cb0e8d71eef399a10141c473fb930b2d20e4ae1c9eb
expected_audio_000001_sha256=808dc902cce2340106ec5baac9bf041b1e2edad5299eaf6564ddeeadfe1109cf
expected_audio_000002_sha256=7dac2a1e8b8dfb2bdfca0dabce25a9f5cd1ebfdf64ee0cec12489c0b7b51c58d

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
    print -u2 "Haar detail probe run is not completed: $probe_run"
    return 2
  fi
  if [[ ! -f "$source_run/completed" || -e "$source_run/failed" ]]; then
    print -u2 "source VAE run is not completed: $source_run"
    return 2
  fi
  [[ -f "$probe_sidecar" && -f "$probe_report" && -f "$probe_run/source-revision" ]] || return 2
  local probe_revision
  probe_revision=$(< "$probe_run/source-revision")
  if [[ "$probe_revision" != "$source_revision" ]]; then
    print -u2 "probe revision $probe_revision does not match evaluator revision $source_revision"
    return 2
  fi
  require_digest "$source_sidecar" "$expected_source_sidecar_sha256"
  require_digest "$source_weights" "$expected_source_weights_sha256"
  require_digest "$source_report" "$expected_source_report_sha256"
  require_digest "$experiment/frame-split.json" "$expected_split_sha256"
  require_digest "$repo/corpus/000000.flac" "$expected_audio_000000_sha256"
  require_digest "$repo/corpus/000001.flac" "$expected_audio_000001_sha256"
  require_digest "$repo/corpus/000002.flac" "$expected_audio_000002_sha256"
  /usr/bin/python3 - "$probe_sidecar" "$probe_report" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

sidecar_path, report_path = sys.argv[1:]
sidecar = json.load(open(sidecar_path, encoding="utf-8"))["meta"]
report = json.load(open(report_path, encoding="utf-8"))
if sidecar["provenance"]["recipe"] != report["recipe_hash"]:
    raise SystemExit("probe checkpoint recipe mismatch")
weights_path = Path(sidecar_path).parent / sidecar["provenance"]["weights_file"]
digest = hashlib.sha256(weights_path.read_bytes()).hexdigest()
if not weights_path.name.endswith("-" + digest + ".helw"):
    raise SystemExit("probe weights identity mismatch")
PY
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
probe_recipe=$(/usr/bin/python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["recipe_hash"])' "$probe_report")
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

audio=(
  "$repo/corpus/000000.flac"
  "$repo/corpus/000001.flac"
  "$repo/corpus/000002.flac"
)
report_tmp="$evaluation/report.json.tmp"
"$bin" evaluate-haar-detail-probe \
  --config "$experiment/experiment.toml" \
  --checkpoint "$probe_checkpoint" \
  --recipe-hash "$probe_recipe" \
  --source-checkpoint "$source_checkpoint" \
  --split "$experiment/frame-split.json" \
  --training-max-windows 384 \
  --audio "${audio[@]}" \
  --max-windows 18 \
  --backend cpu \
  --batch-size 18 \
  > "$report_tmp"
mv "$report_tmp" "$evaluation/report.json"

/usr/bin/python3 - "$evaluation/report.json" "$probe_recipe" "$source_recipe" "$expected_source_weights_sha256" "$expected_audio_000000_sha256" "$expected_audio_000001_sha256" "$expected_audio_000002_sha256" <<'PY'
from collections import Counter
import json
import math
import sys

report_path, probe_recipe, source_recipe, source_weights, *audio = sys.argv[1:]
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
if report["backend"] != "cpu" or report["batch_size"] != 18:
    raise SystemExit("held-out report runtime mismatch")
if report["windows"] != 18 or report["max_windows"] != 18 or report["training_max_windows"] != 384 or report["audio_files"] != 3:
    raise SystemExit("held-out report denominator mismatch")
if report["recipe_hash"] != probe_recipe or report["source"]["recipe_hash"] != source_recipe:
    raise SystemExit("held-out report recipe mismatch")
if report["source"]["weights_fingerprint"] != "sha256:" + source_weights:
    raise SystemExit("held-out report source weights mismatch")
if [item["sha256"] for item in report["input_audio"]] != ["sha256:" + digest for digest in audio]:
    raise SystemExit("held-out report audio identity mismatch")
expected_controls = [
    "identity",
    "zero",
    "temporal_mean",
    "mismatched_cross_block",
    "ablate_low",
    "ablate_low_mid",
    "ablate_high_mid",
    "ablate_high",
]
if [control["control"] for control in report["controls"]] != expected_controls:
    raise SystemExit("held-out report control order mismatch")
if any(len(control["pairs"]) != 18 for control in report["controls"]):
    raise SystemExit("held-out report pair denominator mismatch")
pairs = report["mismatch_pairs"]
if len(pairs) != 18 or sorted(pair["code_index"] for pair in pairs) != list(range(18)):
    raise SystemExit("held-out mismatch is not a permutation")
if any(pair["target_source"] != pair["code_source"] or pair["target_block"] == pair["code_block"] for pair in pairs):
    raise SystemExit("held-out mismatch violated source or block ownership")
coverage = Counter((pair["target_source"], pair["target_block"]) for pair in pairs)
if coverage != Counter({(source, block): 2 for source in range(3) for block in range(3)}):
    raise SystemExit("held-out evaluation did not select exactly two windows per source block")
PY

require_unchanged_source
require_evidence
report_sha256=$(shasum -a 256 "$evaluation/report.json" | awk '{print $1}')
print "report_sha256=$report_sha256"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
touch "$evaluation/completed"
