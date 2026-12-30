#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
definition="$repo/experiments/synth12-haar-detail-donor-long-form-array"
probe_definition="$repo/experiments/synth12-haar-detail-probe"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
probe_run="$run_root/synth12-haar-detail-probe"
source_run="$run_root/synth12-carrier-shape-level010-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
source_index=${HELENA_DONOR_ARRAY_SOURCE_INDEX:-0}
block_index=${HELENA_DONOR_ARRAY_BLOCK_INDEX:-0}
if [[ $source_index != <-> || $block_index != <-> ]] ||
   (( source_index > 2 || block_index > 2 )); then
  print -u2 "donor-array source and block indices must each be in 0..2"
  exit 2
fi
printf -v source_label '%02d' "$source_index"
printf -v block_label '%02d' "$block_index"
evaluation="$run_root/synth12-haar-detail-donor-continuous-cross-excerpt-v1-source-$source_label-block-$block_label"
target_dir="$run_root/synth12-haar-detail-donor-lag-build-cache"
bin="$target_dir/release/helena"

probe_checkpoint="$probe_run/checkpoint"
probe_sidecar="$probe_checkpoint/haar-detail-probe-checkpoint.json"
probe_weights="$probe_checkpoint/haar-detail-probe-weights-1152-57b56a72d9e994617fd0f57f45f9779c73947d4442db409ebca1f046677cc950.helw"
probe_report="$probe_run/train-report.json"
probe_recipe=sha256:48bc78c8368c7f7f282d56afba775486eb6a5d8e6bc2df96d98bb4d9009aba77
probe_revision=fda361cba87fa6ed10260158d4a5fe48ea9296bd

source_checkpoint="$source_run/checkpoint"
source_sidecar="$source_checkpoint/vae-checkpoint.json"
source_weights="$source_checkpoint/weights-1152.helw"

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
  [[ -f "$probe_run/completed" && ! -e "$probe_run/failed" ]] || return 2
  [[ -f "$source_run/completed" && ! -e "$source_run/failed" ]] || return 2
  [[ $(< "$probe_run/source-revision") == "$probe_revision" ]] || return 2
  require_digest "$probe_sidecar" 0862bf1b3d1b7cacde114aec44408380f792970ae6b0e8802eebebe8d54d038d
  require_digest "$probe_weights" 57b56a72d9e994617fd0f57f45f9779c73947d4442db409ebca1f046677cc950
  require_digest "$probe_report" 2411004c1e989a79e007c53af4ffd3e88924586aa30fa3528a43845ddd7b6497
  require_digest "$source_sidecar" 8bf533661632405e00d8c9157dd62a295fc7899841a5f41009d4bbede6de5e08
  require_digest "$source_weights" 94a41b969d5c30e0408d9fb38e08faa645e0856c5647129b071644b572eaf0ac
  require_digest "$source_run/train-report.json" 26ae67a9a11e3a2cbb498028bfaeaaab6860423dbf73a989fab34c91b514fbc6
  require_digest "$probe_definition/frame-split.json" 194dcbc8a39fb2e469e8f8a71f170783fe846b8a91b8c2c6b38d408c37b89bba
  require_digest "$repo/corpus/000000.flac" 1c0ff58dd0fe7864250d2cb0e8d71eef399a10141c473fb930b2d20e4ae1c9eb
  require_digest "$repo/corpus/000001.flac" 808dc902cce2340106ec5baac9bf041b1e2edad5299eaf6564ddeeadfe1109cf
  require_digest "$repo/corpus/000002.flac" 7dac2a1e8b8dfb2bdfca0dabce25a9f5cd1ebfdf64ee0cec12489c0b7b51c58d
}

require_unchanged_source
require_evidence
if ! mkdir "$evaluation" 2>/dev/null; then
  print -u2 "refusing concurrent or repeated long-form donor evaluation: $evaluation"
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
print "donor_array_source_index=$source_index"
print "donor_array_block_index=$block_index"
print -r -- "$source_revision" > "$evaluation/source-revision"

cd "$repo"
CARGO_TARGET_DIR="$target_dir" cargo build --locked --release -p helena-cli
require_unchanged_source
require_evidence

audio=(
  "$repo/corpus/000000.flac"
  "$repo/corpus/000001.flac"
  "$repo/corpus/000002.flac"
)
report_tmp="$evaluation/report.json.tmp"
"$bin" evaluate-haar-detail-probe \
  --config "$probe_definition/experiment.toml" \
  --checkpoint "$probe_checkpoint" \
  --recipe-hash "$probe_recipe" \
  --source-checkpoint "$source_checkpoint" \
  --split "$probe_definition/frame-split.json" \
  --training-max-windows 384 \
  --audio "${audio[@]}" \
  --max-windows 18 \
  --backend cpu \
  --batch-size 16 \
  --donor-array-windows 16 \
  --donor-array-variants 1 \
  --donor-array-source-index "$source_index" \
  --donor-array-block-index "$block_index" \
  --donor-array-mode continuous-innovation \
  --preview-out "$evaluation/previews" \
  > "$report_tmp"
mv "$report_tmp" "$evaluation/report.json"

/usr/bin/python3 - "$evaluation/report.json" "$source_index" "$block_index" <<'PY'
import hashlib
import json
import math
import os
import sys
import wave

report_path, expected_source_index, expected_block_index = sys.argv[1:]
expected_source_index = int(expected_source_index)
expected_block_index = int(expected_block_index)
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
if report["backend"] != "cpu" or report["batch_size"] != 16:
    raise SystemExit("long-form donor runtime mismatch")
if report["windows"] != 18 or report["max_windows"] != 18 or report["training_max_windows"] != 384:
    raise SystemExit("long-form donor base denominator mismatch")
if report.get("donor_lag_sweep") or report.get("donor_previews"):
    raise SystemExit("long-form donor run unexpectedly emitted fixed-lag evidence")

array = report.get("donor_array")
if not array or array["donor_scope"] != "evaluation_diagnostic":
    raise SystemExit("long-form donor array is absent or mislabeled")
if array["mode"] != "continuous_innovation":
    raise SystemExit("long-form donor mode mismatch")
if array["source_index"] != expected_source_index or array["block_index"] != expected_block_index:
    raise SystemExit("long-form donor source/block drifted")
if array["sequence_windows"] != 16 or array["sequence_frames"] != 192000:
    raise SystemExit("long-form donor extent drifted")
if array["target_end_frame"] - array["target_start_frame"] != 192000:
    raise SystemExit("long-form target interval length mismatch")
if len(array["target_identity_control"]["pairs"]) != 1:
    raise SystemExit("long-form target identity denominator mismatch")
if len(array["donor_identity_control"]["pairs"]) != 1:
    raise SystemExit("long-form donor identity denominator mismatch")

donors = array["donors"]
if len(donors) != 1 or [donor["slot"] for donor in donors] != [0]:
    raise SystemExit("long-form donor slot coverage mismatch")
prior_end = array["target_end_frame"]
for donor in donors:
    if donor["start_frame"] != prior_end or donor["end_frame"] - donor["start_frame"] != 192000:
        raise SystemExit("long-form donors are not contiguous non-overlapping excerpts")
    prior_end = donor["end_frame"]

variations = array["variations"]
expected_interventions = [
    {
        "kind": "centered_innovation",
        "gain_per_mille": gain_per_mille,
    }
    for gain_per_mille in [50, 100, 200]
]
if [variation["intervention"] for variation in variations] != expected_interventions:
    raise SystemExit("continuous innovation intervention order mismatch")
for variation in variations:
    if variation["donor_bands"] != ["low"]:
        raise SystemExit("continuous innovation band ownership mismatch")
    donor_distances = variation["donor_code_rms_distances"]
    candidate_distances = variation["candidate_code_rms_distances"]
    candidate_floors = variation["candidate_code_rms_distance_floors"]
    if len(donor_distances) != 1 or any(distance <= 0 for distance in donor_distances):
        raise SystemExit("long-form donor code-distance guarantee failed")
    if len(candidate_floors) != 1 or any(floor <= 0 for floor in candidate_floors):
        raise SystemExit("long-form candidate code-distance floor invalid")
    if len(candidate_distances) != 1 or any(
        distance <= floor for distance, floor in zip(candidate_distances, candidate_floors)
    ):
        raise SystemExit("long-form candidate code-distance guarantee failed")
    attribution = variation.get("attribution")
    if not attribution or set(attribution) != {"target_relative", "donor_relative"}:
        raise SystemExit("long-form donor attribution boundary mismatch")
    if any(len(attribution[side]["pairs"]) != 1 for side in attribution):
        raise SystemExit("long-form donor attribution denominator mismatch")

files = array["files"]
expected_controls = [
    "target-original",
    "target-identity",
    "donor-original-01",
    "donor-identity-01",
    "low-continuous-innovation-05pct-variant-01",
    "low-continuous-innovation-10pct-variant-01",
    "low-continuous-innovation-20pct-variant-01",
    "target-original-array",
    "target-identity-array",
    "donor-original-array",
    "donor-identity-array",
    "low-continuous-innovation-05pct-array",
    "low-continuous-innovation-05pct-target-donor-variant-montage",
    "low-continuous-innovation-10pct-array",
    "low-continuous-innovation-10pct-target-donor-variant-montage",
    "low-continuous-innovation-20pct-array",
    "low-continuous-innovation-20pct-target-donor-variant-montage",
    "all-variants-montage",
]
if [file["control"] for file in files] != expected_controls:
    raise SystemExit("long-form donor file order mismatch")
preview_root = os.path.realpath(os.path.join(os.path.dirname(report_path), "previews", "donor-array"))
seen = set()
for file in files:
    path = os.path.realpath(file["path"])
    if os.path.commonpath([preview_root, path]) != preview_root or path in seen:
        raise SystemExit("long-form donor file escaped containment or repeated")
    seen.add(path)
    data = open(path, "rb").read()
    if "sha256:" + hashlib.sha256(data).hexdigest() != file["sha256"]:
        raise SystemExit("long-form donor file digest mismatch")
    with wave.open(path, "rb") as wav:
        if file["control"] == "all-variants-montage":
            expected_frames = 1008000
        elif file["control"].endswith("-target-donor-variant-montage"):
            expected_frames = 600000
        elif file["control"].endswith("-array"):
            expected_frames = 192000
        else:
            expected_frames = 192000
        if wav.getframerate() != 48000 or wav.getnchannels() != 2 or wav.getsampwidth() != 2:
            raise SystemExit("long-form donor WAV layout mismatch")
        if wav.getnframes() != expected_frames:
            raise SystemExit("long-form donor WAV extent mismatch")
PY

require_unchanged_source
require_evidence
report_digest=$(shasum -a 256 "$evaluation/report.json" | awk '{print $1}')
print "report_sha256=$report_digest"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')" > "$evaluation/completed"
trap - EXIT
