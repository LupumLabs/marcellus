#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
definition="$repo/experiments/synth12-haar-detail-donor-lag-band-sweep"
probe_definition="$repo/experiments/synth12-haar-detail-probe"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
probe_run="$run_root/synth12-haar-detail-probe"
source_run="$run_root/synth12-carrier-shape-level010-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
evaluation="$run_root/synth12-haar-detail-donor-lag-band-sweep-listening-v4"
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
  print -u2 "refusing concurrent or repeated donor-lag evaluation: $evaluation"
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
  --max-windows 96 \
  --backend cpu \
  --batch-size 16 \
  --donor-lag-windows 1,2,4,8 \
  --preview-out "$evaluation/previews" \
  > "$report_tmp"
mv "$report_tmp" "$evaluation/report.json"

/usr/bin/python3 - "$evaluation/report.json" <<'PY'
import json
import hashlib
import math
import os
import struct
import sys
import wave

report = json.load(open(sys.argv[1], encoding="utf-8"))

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
    raise SystemExit("donor-lag runtime mismatch")
if report["windows"] != 96 or report["max_windows"] != 96 or report["training_max_windows"] != 384:
    raise SystemExit("donor-lag denominator mismatch")
if len(report["controls"]) != 8 or any(len(control["pairs"]) != 96 for control in report["controls"]):
    raise SystemExit("base control denominator mismatch")

expected_bands = [
    ["low"],
    ["low_mid"],
    ["high_mid"],
    ["high"],
    ["high_mid", "high"],
    ["low_mid", "high_mid", "high"],
    ["low", "low_mid", "high_mid", "high"],
]
expected_pairs = {1: 174, 2: 156, 4: 120, 8: 48}
base_controls = {control["control"]: control for control in report["controls"]}
sweep = report["donor_lag_sweep"]
if [entry["lag_windows"] for entry in sweep] != [1, 2, 4, 8]:
    raise SystemExit("donor-lag order mismatch")
for entry in sweep:
    lag = entry["lag_windows"]
    distance = lag * 6000
    if entry["donor_scope"] != "evaluation_diagnostic":
        raise SystemExit("donor scope was not marked diagnostic")
    if entry["distance_frames"] != distance or entry["distance_seconds"] != lag * 0.125:
        raise SystemExit("donor-lag clock mismatch")
    pairs = entry["pairs"]
    if len(pairs) != expected_pairs[lag]:
        raise SystemExit("donor-lag pair denominator mismatch")
    for pair in pairs:
        if pair["target_source"] != pair["donor_source"] or pair["target_block"] != pair["donor_block"]:
            raise SystemExit("donor pair crossed a source or evaluation block")
        if abs(pair["target_start_frame"] - pair["donor_start_frame"]) != distance:
            raise SystemExit("donor pair violated its fixed lag")
        if pair["target_end_frame"] - pair["target_start_frame"] != 12000 or pair["donor_end_frame"] - pair["donor_start_frame"] != 12000:
            raise SystemExit("donor pair interval length mismatch")
    transplants = entry["band_transplants"]
    if len(entry["identity_control"]["pairs"]) != len(pairs) or len(entry["zero_control"]["pairs"]) != len(pairs):
        raise SystemExit("matched lag-control denominator mismatch")
    if entry["identity_control"]["control"] != "identity_same_denominator" or entry["zero_control"]["control"] != "zero_same_denominator":
        raise SystemExit("matched lag-control identity mismatch")
    for position, pair in enumerate(pairs):
        target = pair["target_index"]
        for matched_name, base_name in (("identity_control", "identity"), ("zero_control", "zero")):
            actual = dict(entry[matched_name]["pairs"][position])
            expected = dict(base_controls[base_name]["pairs"][target])
            expected["index"] = position
            if actual != expected:
                raise SystemExit("matched lag control drifted from its target-index baseline")
    if [item["donor_bands"] for item in transplants] != expected_bands:
        raise SystemExit("donor band-mask order mismatch")
    if any(len(item["control"]["pairs"]) != len(pairs) for item in transplants):
        raise SystemExit("donor band control denominator mismatch")

previews = report["donor_previews"]
if len(previews) != 36:
    raise SystemExit("donor preview count mismatch")
expected_controls = ["original", "identity", "donor_high", "donor_high_mid_high"]
seen_paths = set()
decoded_pcm_owners = {}
target_intervals = {source: [] for source in (0, 1, 2)}
preview_root = os.path.realpath(os.path.join(os.path.dirname(sys.argv[1]), "previews", "donors"))
for lag in (1, 2, 4, 8):
    lag_previews = [preview for preview in previews if preview["lag_windows"] == lag]
    expected_cells = [(source, slot) for source in (0, 1, 2) for slot in (0, 1, 2)]
    if [(preview["target_source"], preview["target_slot"]) for preview in lag_previews] != expected_cells:
        raise SystemExit("donor previews do not cover each source and target slot in order")
    sweep_entry = next(entry for entry in sweep if entry["lag_windows"] == lag)
    sweep_pairs = sweep_entry["pairs"]
    for preview in lag_previews:
        if preview["donor_scope"] != "evaluation_diagnostic":
            raise SystemExit("donor preview scope mismatch")
        if preview["distance_frames"] != sweep_entry["distance_frames"] or preview["distance_seconds"] != sweep_entry["distance_seconds"]:
            raise SystemExit("donor preview clock drifted from its lag cell")
        if preview["target_source"] != preview["donor_source"]:
            raise SystemExit("donor preview crossed a source")
        if preview["target_start_frame"] >= preview["donor_start_frame"]:
            raise SystemExit("donor preview did not select a forward pair")
        interval = (preview["target_start_frame"], preview["target_end_frame"])
        intervals = target_intervals[preview["target_source"]]
        if any(interval[0] < end and start < interval[1] for start, end in intervals):
            raise SystemExit("donor preview target excerpts overlap across lags")
        intervals.append(interval)
        pair = next((pair for pair in sweep_pairs if pair["target_index"] == preview["target_index"] and pair["donor_index"] == preview["donor_index"]), None)
        if pair is None:
            raise SystemExit("donor preview provenance is absent from the lag denominator")
        for key in ("target_source", "target_block", "target_start_frame", "target_end_frame", "donor_source", "donor_block", "donor_start_frame", "donor_end_frame"):
            if preview[key] != pair[key]:
                raise SystemExit("donor preview provenance drifted from its lag pair")
        files = preview["files"]
        if [file["control"] for file in files] != expected_controls:
            raise SystemExit("donor preview control order mismatch")
        for file in files:
            path = file["path"]
            real_path = os.path.realpath(path)
            if path in seen_paths or os.path.commonpath((preview_root, real_path)) != preview_root:
                raise SystemExit("donor preview path is duplicated or escaped its evidence directory")
            seen_paths.add(path)
            if not os.path.isfile(path):
                raise SystemExit("donor preview WAV is missing")
            with open(path, "rb") as input_file:
                digest = "sha256:" + hashlib.sha256(input_file.read()).hexdigest()
                if digest != file["sha256"]:
                    raise SystemExit("donor preview WAV digest mismatch")
            with wave.open(path, "rb") as wav:
                if wav.getframerate() != report["sample_rate"] or wav.getnchannels() != report["channels"] or wav.getnframes() != 12000 or wav.getsampwidth() != 2:
                    raise SystemExit("donor preview WAV layout mismatch")
                frames = wav.readframes(wav.getnframes())
                layout = struct.pack(
                    "<IIIII",
                    wav.getnchannels(),
                    wav.getsampwidth(),
                    wav.getframerate(),
                    wav.getnframes(),
                    len(frames),
                )
                pcm_digest = hashlib.sha256(layout + frames).hexdigest()
                trial = (lag, preview["target_source"], preview["target_slot"])
                owner = decoded_pcm_owners.setdefault(pcm_digest, trial)
                if owner != trial:
                    raise SystemExit("decoded donor preview PCM repeats across trials")
PY

require_unchanged_source
require_evidence
report_sha256=$(shasum -a 256 "$evaluation/report.json" | awk '{print $1}')
print "report_sha256=$report_sha256"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
touch "$evaluation/completed"
