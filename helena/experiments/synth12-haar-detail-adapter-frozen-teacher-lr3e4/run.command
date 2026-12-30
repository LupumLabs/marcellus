#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
name=${HELENA_ADAPTER_EXPERIMENT_NAME:-synth12-haar-detail-adapter-frozen-teacher-lr3e4}
adapter_input=${HELENA_ADAPTER_INPUT:-latent-only}
experiment="$repo/experiments/$name"
split=${HELENA_ADAPTER_SPLIT:-$experiment/frame-split.json}
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
source_run_root="${HELENA_SOURCE_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/$name"
target_dir="$out/cargo-target"
bin="$target_dir/release/helena"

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

mkdir -p "$run_root"
exec 3>&1 4>&2
launch_id="$(date -u '+%Y%m%dT%H%M%SZ')-$$"
launch_log="$run_root/.$name-launch-$launch_id.log"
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

require_evidence() {
  if [[ ! -f "$source_run/completed" || -e "$source_run/failed" ]]; then
    print -u2 "accepted source VAE run is not completed: $source_run"
    return 2
  fi
  if [[ ! -f "$teacher_run/completed" || -e "$teacher_run/failed" ]]; then
    print -u2 "accepted Haar teacher run is not completed: $teacher_run"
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
  /usr/bin/python3 - "$source_sidecar" "$teacher_sidecar" "$teacher_report" "$source_recipe" "$teacher_recipe" "$teacher_revision" "$expected_source_weights_sha256" "$expected_teacher_weights_sha256" "$expected_normalization" "$teacher_revision_file" <<'PY'
import json
import sys

(source_path, teacher_path, report_path, source_recipe, teacher_recipe,
 teacher_revision, source_weights, teacher_weights, normalization,
 revision_path) = sys.argv[1:]
source = json.load(open(source_path, encoding="utf-8"))["meta"]
teacher = json.load(open(teacher_path, encoding="utf-8"))["meta"]
report = json.load(open(report_path, encoding="utf-8"))
source["config"]["encoder"].setdefault("latent_layout", {"type": "shared"})
if source["provenance"]["recipe"] != source_recipe or source["provenance"]["step"] != 1152:
    raise SystemExit("source VAE checkpoint identity mismatch")
if source["provenance"]["weights_file"] != "weights-1152.helw":
    raise SystemExit("source VAE weights filename mismatch")
if teacher["provenance"]["recipe"] != teacher_recipe or teacher["provenance"]["step"] != 1152:
    raise SystemExit("Haar teacher checkpoint identity mismatch")
if teacher["provenance"]["weights_file"] != "haar-detail-probe-weights-1152-" + teacher_weights + ".helw":
    raise SystemExit("Haar teacher weights filename mismatch")
if teacher["source"]["vae"] != source or teacher["source"]["weights"] != "sha256:" + source_weights:
    raise SystemExit("Haar teacher source composition mismatch")
if report["recipe_hash"] != teacher_recipe or report["source"]["recipe_hash"] != source_recipe:
    raise SystemExit("Haar teacher report recipe mismatch")
if report["source"]["weights_fingerprint"] != "sha256:" + source_weights:
    raise SystemExit("Haar teacher report source weights mismatch")
if report["normalization_fingerprint"] != normalization:
    raise SystemExit("Haar teacher normalization mismatch")
if open(revision_path, encoding="utf-8").read().strip() != teacher_revision:
    raise SystemExit("Haar teacher source revision mismatch")
PY
}

require_unchanged_source
require_evidence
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
print "teacher_recipe=$teacher_recipe"
print "source_weights_sha256=$expected_source_weights_sha256"
print "teacher_weights_sha256=$expected_teacher_weights_sha256"
print "split_sha256=$expected_split_sha256"
print -r -- "$source_revision" > "$out/source-revision"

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

"$bin" train-haar-detail-adapter \
  --config "$experiment/experiment.toml" \
  --source-checkpoint "$source_checkpoint" \
  --source-recipe-hash "$source_recipe" \
  --teacher-checkpoint "$teacher_checkpoint" \
  --teacher-recipe-hash "$teacher_recipe" \
  --split "$split" \
  --audio "${audio[@]}" \
  --out "$out/checkpoint" \
  --max-windows 384 \
  --backend wgpu \
  --freeze-batch-size 16 \
  --input "$adapter_input" \
  > "$out/train-report.json"

/usr/bin/python3 - "$out/train-report.json" "$out/checkpoint/haar-detail-adapter-checkpoint.json" "$name" "$adapter_input" "$source_recipe" "$teacher_recipe" "$expected_source_weights_sha256" "$expected_teacher_weights_sha256" "$expected_normalization" "$expected_audio_000000_sha256" "$expected_audio_000001_sha256" "$expected_audio_000002_sha256" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

(report_path, sidecar_path, name, adapter_input, source_recipe, teacher_recipe, source_weights,
 teacher_weights, normalization, *audio) = sys.argv[1:]
report = json.load(open(report_path, encoding="utf-8"))
envelope = json.load(open(sidecar_path, encoding="utf-8"))
sidecar = envelope["meta"]
if envelope["schema"] != 2:
    raise SystemExit("adapter checkpoint schema mismatch")
if report["experiment_name"] != name:
    raise SystemExit("adapter report experiment mismatch")
freeze = report["corpus_freeze"]
if report["backend"] != "wgpu" or freeze["strategy"] != "wgpu_batched" or freeze["batch_size"] != 16:
    raise SystemExit("adapter report runtime mismatch")
if report["max_steps"] != 1152 or report["steps"] != 1152:
    raise SystemExit("adapter report training horizon mismatch")
if report["max_windows"] != 384 or report["windows"] != 384 or report["audio_files"] != 3:
    raise SystemExit("adapter report corpus denominator mismatch")
expected_config = {"latent_dim": 16, "output_layout": "stereo"}
if adapter_input != "latent-only":
    expected_config["input_path"] = adapter_input.replace("-", "_")
if report["channels"] != 2 or sidecar["config"] != expected_config:
    raise SystemExit("adapter output layout mismatch")
if report["topology"] != expected_config:
    raise SystemExit("adapter report topology mismatch")
if [item["sha256"] for item in report["input_audio"]] != ["sha256:" + digest for digest in audio]:
    raise SystemExit("adapter report audio identity mismatch")
source = report["source"]
if source["vae"]["recipe_hash"] != source_recipe or source["vae"]["weights_fingerprint"] != "sha256:" + source_weights:
    raise SystemExit("adapter report VAE identity mismatch")
if source["vae"]["step"] != 1152:
    raise SystemExit("adapter report VAE step mismatch")
if source["teacher_recipe_hash"] != teacher_recipe or source["teacher_weights"] != "sha256:" + teacher_weights:
    raise SystemExit("adapter report teacher identity mismatch")
if source["teacher_run_id"] != "synth12-haar-detail-probe" or source["teacher_step"] != 1152:
    raise SystemExit("adapter report teacher run mismatch")
if source["normalization_fingerprint"] != normalization:
    raise SystemExit("adapter report normalization mismatch")
if report["frame_split"]["embargo_frames"] != 48000 or len(report["frame_split"]["sources"]) != 3:
    raise SystemExit("adapter report frame split mismatch")
if sidecar["provenance"]["recipe"] != report["recipe_hash"] or sidecar["provenance"]["step"] != 1152:
    raise SystemExit("adapter checkpoint provenance mismatch")
if sidecar["source"]["probe"]["provenance"]["recipe"] != teacher_recipe:
    raise SystemExit("adapter checkpoint teacher recipe mismatch")
if sidecar["source"]["probe_weights"] != "sha256:" + teacher_weights:
    raise SystemExit("adapter checkpoint teacher weights mismatch")
if sidecar["source"]["probe"]["source"]["weights"] != "sha256:" + source_weights:
    raise SystemExit("adapter checkpoint VAE weights mismatch")
best = report["best_checkpoint"]
if best is None or best["kind"] != "best_epoch_mean_loss" or best["completed_steps"] != 1152 or best["score_samples"] != 384:
    raise SystemExit("adapter best-checkpoint denominator mismatch")
weights_path = Path(sidecar_path).parent / sidecar["provenance"]["weights_file"]
weights_sha256 = hashlib.sha256(weights_path.read_bytes()).hexdigest()
if not weights_path.name.endswith("-" + weights_sha256 + ".helw"):
    raise SystemExit("adapter weights filename is not content addressed")
PY

require_unchanged_source
require_evidence
adapter_recipe=$(/usr/bin/python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["recipe_hash"])' "$out/train-report.json")
print "adapter_recipe=$adapter_recipe"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
touch "$out/completed"
