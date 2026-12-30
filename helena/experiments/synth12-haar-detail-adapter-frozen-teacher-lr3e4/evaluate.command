#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
name=${HELENA_ADAPTER_EXPERIMENT_NAME:-synth12-haar-detail-adapter-frozen-teacher-lr3e4}
adapter_input=${HELENA_ADAPTER_INPUT:-latent-only}
experiment="$repo/experiments/$name"
split=${HELENA_ADAPTER_SPLIT:-$experiment/frame-split.json}
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
source_run_root="${HELENA_SOURCE_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
adapter_run="$run_root/$name"
evaluation_name=${HELENA_ADAPTER_EVALUATION_NAME:-held-out-evaluation}
evaluation_kind=${HELENA_ADAPTER_EVALUATION_KIND:-held-out}
evaluation="$adapter_run/$evaluation_name"
target_dir="$adapter_run/cargo-target"
bin="$target_dir/release/helena"
adapter_checkpoint="$adapter_run/checkpoint"
adapter_sidecar="$adapter_checkpoint/haar-detail-adapter-checkpoint.json"
adapter_report="$adapter_run/train-report.json"

source_run="$source_run_root/synth12-carrier-shape-level010-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
source_checkpoint="$source_run/checkpoint"
source_sidecar="$source_checkpoint/vae-checkpoint.json"
source_weights="$source_checkpoint/weights-1152.helw"
source_report="$source_run/train-report.json"
source_recipe=sha256:9acbe99aefb50216408a11277ea5698cdfd956763d289182eed3672080569cd6
expected_source_sidecar_sha256=8bf533661632405e00d8c9157dd62a295fc7899841a5f41009d4bbede6de5e08
expected_source_weights_sha256=94a41b969d5c30e0408d9fb38e08faa645e0856c5647129b071644b572eaf0ac
expected_source_report_sha256=26ae67a9a11e3a2cbb498028bfaeaaab6860423dbf73a989fab34c91b514fbc6

teacher_run="$source_run_root/synth12-haar-detail-probe"
teacher_checkpoint="$teacher_run/checkpoint"
teacher_sidecar="$teacher_checkpoint/haar-detail-probe-checkpoint.json"
teacher_weights="$teacher_checkpoint/haar-detail-probe-weights-1152-57b56a72d9e994617fd0f57f45f9779c73947d4442db409ebca1f046677cc950.helw"
teacher_report="$teacher_run/train-report.json"
teacher_revision_file="$teacher_run/source-revision"
teacher_recipe=sha256:48bc78c8368c7f7f282d56afba775486eb6a5d8e6bc2df96d98bb4d9009aba77
teacher_revision=fda361cba87fa6ed10260158d4a5fe48ea9296bd
expected_teacher_sidecar_sha256=0862bf1b3d1b7cacde114aec44408380f792970ae6b0e8802eebebe8d54d038d
expected_teacher_weights_sha256=57b56a72d9e994617fd0f57f45f9779c73947d4442db409ebca1f046677cc950
expected_teacher_report_sha256=2411004c1e989a79e007c53af4ffd3e88924586aa30fa3528a43845ddd7b6497
expected_teacher_revision_sha256=a612cbd86f788f75837e534a5b8e978e3a82ced43e7b2805636842134bfbb602
expected_normalization=sha256:477f263b313ec96ba143df3e3e4244058a2da0d16e5abfe63358cd3d47700d2a

if [[ "$adapter_input" != latent-only &&
      "$adapter_input" != carrier-haar &&
      "$adapter_input" != carrier-haar-history &&
      "$adapter_input" != carrier-haar-causal-tower ]]; then
  print -u2 "unsupported adapter input: $adapter_input"
  exit 2
fi

expected_split_sha256=194dcbc8a39fb2e469e8f8a71f170783fe846b8a91b8c2c6b38d408c37b89bba
expected_audio_000000_sha256=1c0ff58dd0fe7864250d2cb0e8d71eef399a10141c473fb930b2d20e4ae1c9eb
expected_audio_000001_sha256=808dc902cce2340106ec5baac9bf041b1e2edad5299eaf6564ddeeadfe1109cf
expected_audio_000002_sha256=7dac2a1e8b8dfb2bdfca0dabce25a9f5cd1ebfdf64ee0cec12489c0b7b51c58d

if [[ "$evaluation_kind" != held-out && "$evaluation_kind" != training-codes ]]; then
  print -u2 "unsupported adapter evaluation kind: $evaluation_kind"
  exit 2
fi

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
expected_adapter_revision=${HELENA_ADAPTER_TRAINING_REVISION:-$source_revision}

require_unchanged_source() {
  if [[ $(git -C "$repo" rev-parse HEAD) != "$source_revision" ]] ||
     [[ -n $(git -C "$repo" status --porcelain=v1 --untracked-files=normal) ]]; then
    print -u2 "source revision or worktree changed: $repo"
    return 2
  fi
}

require_evidence() {
  if [[ ! -f "$adapter_run/completed" || -e "$adapter_run/failed" ]]; then
    print -u2 "adapter run is not completed: $adapter_run"
    return 2
  fi
  if [[ ! -f "$source_run/completed" || -e "$source_run/failed" ]]; then
    print -u2 "accepted source VAE run is not completed: $source_run"
    return 2
  fi
  if [[ ! -f "$teacher_run/completed" || -e "$teacher_run/failed" ]]; then
    print -u2 "accepted Haar teacher run is not completed: $teacher_run"
    return 2
  fi
  [[ -f "$adapter_sidecar" && -f "$adapter_report" && -f "$adapter_run/source-revision" ]] || return 2
  local adapter_revision
  adapter_revision=$(< "$adapter_run/source-revision")
  if [[ "$adapter_revision" != "$expected_adapter_revision" ]]; then
    print -u2 "adapter revision $adapter_revision does not match required training revision $expected_adapter_revision"
    return 2
  fi
  require_digest "$source_sidecar" "$expected_source_sidecar_sha256"
  require_digest "$source_weights" "$expected_source_weights_sha256"
  require_digest "$source_report" "$expected_source_report_sha256"
  require_digest "$teacher_sidecar" "$expected_teacher_sidecar_sha256"
  require_digest "$teacher_weights" "$expected_teacher_weights_sha256"
  require_digest "$teacher_report" "$expected_teacher_report_sha256"
  require_digest "$teacher_revision_file" "$expected_teacher_revision_sha256"
  require_digest "$split" "$expected_split_sha256"
  require_digest "$repo/corpus/000000.flac" "$expected_audio_000000_sha256"
  require_digest "$repo/corpus/000001.flac" "$expected_audio_000001_sha256"
  require_digest "$repo/corpus/000002.flac" "$expected_audio_000002_sha256"
  /usr/bin/python3 - "$adapter_sidecar" "$adapter_report" "$source_sidecar" "$teacher_sidecar" "$adapter_input" "$source_recipe" "$teacher_recipe" "$teacher_revision" "$expected_source_weights_sha256" "$expected_teacher_weights_sha256" "$expected_normalization" "$teacher_revision_file" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

(adapter_path, report_path, source_path, teacher_path, adapter_input, source_recipe,
 teacher_recipe, teacher_revision, source_weights, teacher_weights,
 normalization, revision_path) = sys.argv[1:]
envelope = json.load(open(adapter_path, encoding="utf-8"))
adapter = envelope["meta"]
report = json.load(open(report_path, encoding="utf-8"))
source = json.load(open(source_path, encoding="utf-8"))["meta"]
teacher = json.load(open(teacher_path, encoding="utf-8"))["meta"]
source["config"]["encoder"].setdefault("latent_layout", {"type": "shared"})
if envelope["schema"] != 2 or adapter["config"]["output_layout"] != "stereo":
    raise SystemExit("adapter checkpoint topology mismatch")
expected_config = {"latent_dim": 16, "output_layout": "stereo"}
if adapter_input != "latent-only":
    expected_config["input_path"] = adapter_input.replace("-", "_")
reported_config = report.get("topology")
if reported_config is None and adapter_input == "latent-only":
    reported_config = expected_config
if adapter["config"] != expected_config or reported_config != expected_config:
    raise SystemExit("adapter input topology mismatch")
if adapter["provenance"]["recipe"] != report["recipe_hash"] or adapter["provenance"]["step"] != 1152:
    raise SystemExit("adapter checkpoint provenance mismatch")
if adapter["source"]["probe"] != teacher or adapter["source"]["probe_weights"] != "sha256:" + teacher_weights:
    raise SystemExit("adapter teacher composition mismatch")
if teacher["source"]["vae"] != source or teacher["source"]["weights"] != "sha256:" + source_weights:
    raise SystemExit("adapter VAE composition mismatch")
if source["provenance"]["recipe"] != source_recipe or teacher["provenance"]["recipe"] != teacher_recipe:
    raise SystemExit("source recipe mismatch")
if report["source"]["normalization_fingerprint"] != normalization:
    raise SystemExit("adapter normalization mismatch")
if open(revision_path, encoding="utf-8").read().strip() != teacher_revision:
    raise SystemExit("Haar teacher source revision mismatch")
weights_path = Path(adapter_path).parent / adapter["provenance"]["weights_file"]
digest = hashlib.sha256(weights_path.read_bytes()).hexdigest()
if not weights_path.name.endswith("-" + digest + ".helw"):
    raise SystemExit("adapter weights identity mismatch")
PY
}

require_unchanged_source
require_evidence
if ! mkdir "$evaluation" 2>/dev/null; then
  print -u2 "refusing concurrent or repeated adapter evaluation: $evaluation"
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
adapter_recipe=$(/usr/bin/python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["recipe_hash"])' "$adapter_report")
print "started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "git_head=$source_revision"
print "adapter_recipe=$adapter_recipe"
print "teacher_recipe=$teacher_recipe"
print "source_recipe=$source_recipe"
print "evaluation_kind=$evaluation_kind"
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
if [[ "$evaluation_kind" == held-out ]]; then
  "$bin" evaluate-haar-detail-adapter \
    --config "$experiment/experiment.toml" \
    --checkpoint "$adapter_checkpoint" \
    --recipe-hash "$adapter_recipe" \
    --source-checkpoint "$source_checkpoint" \
    --teacher-checkpoint "$teacher_checkpoint" \
    --split "$split" \
    --training-max-windows 384 \
    --audio "${audio[@]}" \
    --max-windows 18 \
    --backend cpu \
    > "$report_tmp"
else
  "$bin" evaluate-haar-detail-adapter-training-codes \
    --config "$experiment/experiment.toml" \
    --checkpoint "$adapter_checkpoint" \
    --recipe-hash "$adapter_recipe" \
    --source-checkpoint "$source_checkpoint" \
    --teacher-checkpoint "$teacher_checkpoint" \
    --split "$split" \
    --training-max-windows 384 \
    --audio "${audio[@]}" \
    --backend cpu \
    > "$report_tmp"
fi
mv "$report_tmp" "$evaluation/report.json"

/usr/bin/python3 - "$evaluation/report.json" "$adapter_sidecar" "$name" "$adapter_recipe" "$source_recipe" "$teacher_recipe" "$expected_source_weights_sha256" "$expected_teacher_weights_sha256" "$expected_normalization" "$evaluation_kind" "$expected_audio_000000_sha256" "$expected_audio_000001_sha256" "$expected_audio_000002_sha256" <<'PY'
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import sys

(report_path, sidecar_path, name, adapter_recipe, source_recipe, teacher_recipe,
 source_weights, teacher_weights, normalization, evaluation_kind,
 *audio) = sys.argv[1:]
report = json.load(open(report_path, encoding="utf-8"))
sidecar = json.load(open(sidecar_path, encoding="utf-8"))["meta"]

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
if report["backend"] != "cpu" or report["batch_size"] != 1:
    raise SystemExit("adapter evaluation runtime mismatch")
if report["training_max_windows"] != 384 or report["audio_files"] != 3:
    raise SystemExit("adapter evaluation training denominator mismatch")
expected_windows = 18 if evaluation_kind == "held-out" else 384
if report["windows"] != expected_windows:
    raise SystemExit("adapter evaluation window denominator mismatch")
if evaluation_kind == "held-out" and report["max_windows"] != expected_windows:
    raise SystemExit("held-out evaluation cap mismatch")
if report["channels"] != 2 or report["recipe_hash"] != adapter_recipe:
    raise SystemExit("adapter evaluation identity mismatch")
weights_path = Path(sidecar_path).parent / sidecar["provenance"]["weights_file"]
adapter_weights = hashlib.sha256(weights_path.read_bytes()).hexdigest()
if report["checkpoint_run_id"] != name or report["checkpoint_step"] != 1152:
    raise SystemExit("adapter evaluation run mismatch")
if report["checkpoint_weights"] != "sha256:" + adapter_weights:
    raise SystemExit("adapter evaluation weights mismatch")
source = report["source"]
if source["vae"]["recipe_hash"] != source_recipe or source["vae"]["weights_fingerprint"] != "sha256:" + source_weights:
    raise SystemExit("adapter evaluation VAE identity mismatch")
if source["vae"]["step"] != 1152:
    raise SystemExit("adapter evaluation VAE step mismatch")
if source["teacher_recipe_hash"] != teacher_recipe or source["teacher_weights"] != "sha256:" + teacher_weights:
    raise SystemExit("adapter evaluation teacher identity mismatch")
if source["teacher_run_id"] != "synth12-haar-detail-probe" or source["teacher_step"] != 1152:
    raise SystemExit("adapter evaluation teacher run mismatch")
if source["normalization_fingerprint"] != normalization:
    raise SystemExit("adapter evaluation normalization mismatch")
if [item["sha256"] for item in report["input_audio"]] != ["sha256:" + digest for digest in audio]:
    raise SystemExit("adapter evaluation audio identity mismatch")
if report["frame_split"]["embargo_frames"] != 48000 or len(report["frame_split"]["sources"]) != 3:
    raise SystemExit("adapter evaluation frame split mismatch")
if evaluation_kind == "held-out":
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
        raise SystemExit("held-out control order mismatch")
    if any(len(control["pairs"]) != expected_windows for control in report["controls"]):
        raise SystemExit("held-out pair denominator mismatch")
diagnostics = report["teacher_code_diagnostics"]
expected_bands = ["low", "low_mid", "high_mid", "high"]
if [diagnostic["band"] for diagnostic in diagnostics] != expected_bands:
    raise SystemExit("teacher-code diagnostic band order mismatch")
if any(diagnostic["windows"] != expected_windows or diagnostic["values"] != expected_windows * 3000 for diagnostic in diagnostics):
    raise SystemExit("teacher-code diagnostic denominator mismatch")
for diagnostic in diagnostics:
    if diagnostic["value_weighted_normalized_error"] is None or diagnostic["value_weighted_mean_teacher_absolute_value"] <= 0:
        raise SystemExit("teacher-code diagnostic normalization is undefined")
    if not 0 < diagnostic["correlation_windows"] <= diagnostic["windows"]:
        raise SystemExit("teacher-code diagnostic correlation denominator is invalid")
    if diagnostic["mean_window_centered_correlation"] is None or not -1 <= diagnostic["mean_window_centered_correlation"] <= 1:
        raise SystemExit("teacher-code diagnostic correlation is out of range")
    if len(diagnostic["pairs"]) != expected_windows:
        raise SystemExit("teacher-code diagnostic pair denominator mismatch")
    if [pair["index"] for pair in diagnostic["pairs"]] != list(range(expected_windows)):
        raise SystemExit("teacher-code diagnostic pair order mismatch")
    if any(pair["values"] != 3000 for pair in diagnostic["pairs"]):
        raise SystemExit("teacher-code diagnostic pair shape mismatch")
if evaluation_kind == "held-out":
    pairs = report["mismatch_pairs"]
    if len(pairs) != expected_windows or sorted(pair["code_index"] for pair in pairs) != list(range(expected_windows)):
        raise SystemExit("held-out mismatch is not a permutation")
    if any(pair["target_source"] != pair["code_source"] or pair["target_block"] == pair["code_block"] for pair in pairs):
        raise SystemExit("held-out mismatch violated source or block ownership")
    coverage = Counter((pair["target_source"], pair["target_block"]) for pair in pairs)
    if coverage != Counter({(source, block): 2 for source in range(3) for block in range(3)}):
        raise SystemExit("held-out evaluation did not select exactly two windows per source block")
else:
    window_frames = 12000
    hop_frames = 6000
    embargo_frames = report["frame_split"]["embargo_frames"]
    eligible_by_source = []
    for source in report["frame_split"]["sources"]:
        regions = []
        start = 0
        for held_out in source["evaluation"]:
            regions.append((start, held_out["start_frame"] - embargo_frames))
            start = held_out["end_frame"] + embargo_frames
        regions.append((start, source["frames"]))
        eligible = []
        for region_start, region_end in regions:
            aligned = ((region_start + hop_frames - 1) // hop_frames) * hop_frames
            eligible.append(list(range(aligned, region_end - window_frames + 1, hop_frames)))
        eligible_by_source.append(eligible)

    expected = []
    region_cursor = [0] * len(eligible_by_source)
    offsets = [[0] * len(regions) for regions in eligible_by_source]
    while len(expected) < expected_windows:
        advanced = False
        for source_index, regions in enumerate(eligible_by_source):
            for _ in regions:
                region_index = region_cursor[source_index] % len(regions)
                region_cursor[source_index] += 1
                offset = offsets[source_index][region_index]
                if offset < len(regions[region_index]):
                    expected.append((source_index, regions[region_index][offset]))
                    offsets[source_index][region_index] += 1
                    advanced = True
                    break
            if len(expected) == expected_windows:
                break
        if not advanced:
            break

    windows = report["training_windows"]
    actual = [(window["source_index"], window["start_frame"]) for window in windows]
    if actual != expected:
        raise SystemExit("training-code windows do not match the recipe-bound complement selection")
    if [window["index"] for window in windows] != list(range(expected_windows)):
        raise SystemExit("training-code window order mismatch")
    if any(window["frames"] != window_frames for window in windows):
        raise SystemExit("training-code window shape mismatch")
    if any(window["source_window_index"] != window["start_frame"] // hop_frames for window in windows):
        raise SystemExit("training-code source coordinate mismatch")
PY

require_unchanged_source
require_evidence
report_sha256=$(shasum -a 256 "$evaluation/report.json" | awk '{print $1}')
print "report_sha256=$report_sha256"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
touch "$evaluation/completed"
