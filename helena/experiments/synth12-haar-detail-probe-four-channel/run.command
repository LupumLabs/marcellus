#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
definition="$repo/experiments/synth12-haar-detail-probe-four-channel"
baseline_definition="$repo/experiments/synth12-haar-detail-probe"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-haar-detail-probe-four-channel"
target_dir="$run_root/synth12-haar-detail-four-channel-build-cache"
bin="$target_dir/release/helena"

source_run="$run_root/synth12-carrier-shape-level010-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
source_checkpoint="$source_run/checkpoint"
source_recipe=sha256:9acbe99aefb50216408a11277ea5698cdfd956763d289182eed3672080569cd6

baseline_run="$run_root/synth12-haar-detail-probe"
baseline_checkpoint="$baseline_run/checkpoint"
baseline_report="$baseline_run/train-report.json"
baseline_evaluation="$baseline_run/held-out-evaluation"
baseline_recipe=sha256:48bc78c8368c7f7f282d56afba775486eb6a5d8e6bc2df96d98bb4d9009aba77

expected_definition_sha256=0863e1c4a40468260c6110d018c0a31b07096cfa98e833188d7887bc9c4e2c1b
expected_split_sha256=194dcbc8a39fb2e469e8f8a71f170783fe846b8a91b8c2c6b38d408c37b89bba
expected_source_sidecar_sha256=8bf533661632405e00d8c9157dd62a295fc7899841a5f41009d4bbede6de5e08
expected_source_weights_sha256=94a41b969d5c30e0408d9fb38e08faa645e0856c5647129b071644b572eaf0ac
expected_source_report_sha256=26ae67a9a11e3a2cbb498028bfaeaaab6860423dbf73a989fab34c91b514fbc6
expected_baseline_sidecar_sha256=9aeb8ac0460afeab63069156e2c9cec080fe5ddaceee609f9cea0404678d87ea
expected_baseline_weights_sha256=da38ac3c7429eac2e04b430093d4112efc7c1c65f33dfbdbde24518e380e465d
expected_baseline_report_sha256=f77b3fcb90efeae7b4dc15928658833d37f431ed4d01378d105f7a4f8a0e0fd6
expected_baseline_evaluation_sha256=299336d6d39a68d0dc98020bd4fccc8c89eb3de55078592374afa0554ed921e0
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

source_revision=$(git -C "$repo" rev-parse HEAD)

require_unchanged_source() {
  if [[ $(git -C "$repo" rev-parse HEAD) != "$source_revision" ]] ||
     [[ -n $(git -C "$repo" status --porcelain=v1 --untracked-files=normal) ]]; then
    print -u2 "source revision or worktree changed: $repo"
    return 2
  fi
}

require_evidence() {
  [[ -f "$source_run/completed" && ! -e "$source_run/failed" ]] || return 2
  [[ -f "$baseline_run/completed" && ! -e "$baseline_run/failed" ]] || return 2
  [[ -f "$baseline_evaluation/completed" && ! -e "$baseline_evaluation/failed" ]] || return 2
  require_digest "$definition/experiment.toml" "$expected_definition_sha256"
  require_digest "$definition/frame-split.json" "$expected_split_sha256"
  require_digest "$baseline_definition/frame-split.json" "$expected_split_sha256"
  require_digest "$source_checkpoint/vae-checkpoint.json" "$expected_source_sidecar_sha256"
  require_digest "$source_checkpoint/weights-1152.helw" "$expected_source_weights_sha256"
  require_digest "$source_run/train-report.json" "$expected_source_report_sha256"
  require_digest "$baseline_checkpoint/haar-detail-probe-checkpoint.json" "$expected_baseline_sidecar_sha256"
  require_digest "$baseline_checkpoint/haar-detail-probe-weights-1152-$expected_baseline_weights_sha256.helw" "$expected_baseline_weights_sha256"
  require_digest "$baseline_report" "$expected_baseline_report_sha256"
  require_digest "$baseline_evaluation/report.json" "$expected_baseline_evaluation_sha256"
  require_digest "$repo/corpus/000000.flac" "$expected_audio_000000_sha256"
  require_digest "$repo/corpus/000001.flac" "$expected_audio_000001_sha256"
  require_digest "$repo/corpus/000002.flac" "$expected_audio_000002_sha256"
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

exec > >(tee -a "$out/run.log") 2>&1
print "started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "git_head=$source_revision"
print "topology=four_channel_v1"
print "objective=normalized_l1"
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

"$bin" train-haar-detail-probe \
  --config "$definition/experiment.toml" \
  --source-checkpoint "$source_checkpoint" \
  --source-recipe-hash "$source_recipe" \
  --split "$definition/frame-split.json" \
  --audio "${audio[@]}" \
  --out "$out/checkpoint" \
  --max-windows 384 \
  --topology four-channel-v1 \
  --objective normalized-l1 \
  --backend wgpu \
  --freeze-batch-size 16 \
  > "$out/train-report.json"

/usr/bin/python3 - "$out/train-report.json" "$out/checkpoint/haar-detail-probe-checkpoint.json" <<'PY'
import hashlib
import json
import math
from pathlib import Path
import sys

report_path, sidecar_path = sys.argv[1:]
report = json.load(open(report_path, encoding="utf-8"))
envelope = json.load(open(sidecar_path, encoding="utf-8"))
sidecar = envelope["meta"]
expected_topology = {"topology": "four_channel_v1"}
if report["experiment_name"] != "synth12-haar-detail-probe-four-channel":
    raise SystemExit("four-channel probe experiment mismatch")
if report["backend"] != "wgpu" or report["objective"] != "normalized_l1":
    raise SystemExit("four-channel probe backend or objective mismatch")
if report.get("topology") != expected_topology:
    raise SystemExit("four-channel probe report topology mismatch")
freeze = report["corpus_freeze"]
if freeze["strategy"] != "wgpu_batched" or freeze["batch_size"] != 16:
    raise SystemExit("four-channel probe corpus runtime mismatch")
if report["max_steps"] != 1152 or report["steps"] != 1152:
    raise SystemExit("four-channel probe training horizon mismatch")
if report["max_windows"] != 384 or report["windows"] != 384 or report["audio_files"] != 3:
    raise SystemExit("four-channel probe corpus denominator mismatch")
if envelope.get("schema") != 4 or sidecar.get("config") != expected_topology:
    raise SystemExit("four-channel probe checkpoint topology or schema mismatch")
if sidecar.get("objective") != "normalized_l1":
    raise SystemExit("four-channel probe checkpoint objective mismatch")
if sidecar["provenance"]["recipe"] != report["recipe_hash"]:
    raise SystemExit("four-channel probe checkpoint recipe mismatch")
weights = Path(sidecar_path).parent / sidecar["provenance"]["weights_file"]
digest = hashlib.sha256(weights.read_bytes()).hexdigest()
if not weights.name.endswith("-" + digest + ".helw"):
    raise SystemExit("four-channel probe weights are not content addressed")
if report["recipe_hash"] == "sha256:48bc78c8368c7f7f282d56afba775486eb6a5d8e6bc2df96d98bb4d9009aba77":
    raise SystemExit("four-channel topology did not change the recipe")
for sample in report.get("loss_samples", []):
    if "haar_detail.spectral_magnitude_loss" in sample["scalars"]:
        raise SystemExit("four-channel baseline unexpectedly reports spectral loss")
    for value in [sample["loss"], *sample["scalars"].values()]:
        if not math.isfinite(value):
            raise SystemExit("four-channel probe emitted a non-finite loss")
PY

wide_recipe=$(/usr/bin/python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["recipe_hash"])' "$out/train-report.json")
labels=(a b c)
sources=(0 1 2)
blocks=(1 2 1)

run_evaluation() {
  local profile=$1
  local config=$2
  local checkpoint=$3
  local recipe=$4
  local label=$5
  local source_index=$6
  local block_index=$7
  local expected_topology=$8
  local evaluation="$out/evaluations/$profile-$label"
  mkdir -p "$evaluation"
  "$bin" evaluate-haar-detail-probe \
    --config "$config" \
    --checkpoint "$checkpoint" \
    --recipe-hash "$recipe" \
    --source-checkpoint "$source_checkpoint" \
    --split "$definition/frame-split.json" \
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
    > "$evaluation/report.json"
  /usr/bin/python3 - "$evaluation/report.json" "$source_index" "$block_index" "$expected_topology" <<'PY'
import json
import sys

report_path, source_index, block_index, topology = sys.argv[1:]
report = json.load(open(report_path, encoding="utf-8"))
expected = {} if topology == "two_channel_v1" else {"topology": topology}
if report["backend"] != "cpu" or report["objective"] != "normalized_l1":
    raise SystemExit("identity evaluation backend or objective mismatch")
if report.get("topology") != expected:
    raise SystemExit("identity evaluation topology mismatch")
array = report.get("donor_array")
if not array or array["source_index"] != int(source_index) or array["block_index"] != int(block_index):
    raise SystemExit("identity evaluation excerpt mismatch")
if array["sequence_frames"] != 192000:
    raise SystemExit("identity evaluation duration mismatch")
controls = {item["control"]: item for item in array["files"]}
for name in ["target-original-array", "target-identity-array"]:
    if name not in controls:
        raise SystemExit(f"identity evaluation omitted {name}")
PY
}

for index in {1..3}; do
  label=${labels[$index]}
  source_index=${sources[$index]}
  block_index=${blocks[$index]}
  run_evaluation baseline "$baseline_definition/experiment.toml" "$baseline_checkpoint" "$baseline_recipe" "$label" "$source_index" "$block_index" two_channel_v1
  run_evaluation four-channel "$definition/experiment.toml" "$out/checkpoint" "$wide_recipe" "$label" "$source_index" "$block_index" four_channel_v1
  cmp "$out/evaluations/baseline-$label/previews/donor-array/target-original-array.wav" \
      "$out/evaluations/four-channel-$label/previews/donor-array/target-original-array.wav"
done

mkdir "$out/listening"
/usr/bin/python3 - "$out" <<'PY'
import hashlib
import json
from pathlib import Path
import sys
import wave

root = Path(sys.argv[1])
labels = ["a", "b", "c"]

def paths(profile, control):
    return [root / "evaluations" / f"{profile}-{label}" / "previews" / "donor-array" / control for label in labels]

def concatenate(name, inputs):
    chunks = []
    layout = None
    for path in inputs:
        with wave.open(str(path), "rb") as wav:
            current = (wav.getnchannels(), wav.getsampwidth(), wav.getframerate(), wav.getcomptype())
            if current != (2, 2, 48000, "NONE") or wav.getnframes() != 192000:
                raise SystemExit(f"unexpected listening input layout: {path}")
            if layout is None:
                layout = current
            elif current != layout:
                raise SystemExit("listening input layouts differ")
            chunks.append(wav.readframes(wav.getnframes()))
    output = root / "listening" / name
    with wave.open(str(output), "wb") as wav:
        wav.setnchannels(2)
        wav.setsampwidth(2)
        wav.setframerate(48000)
        wav.writeframes(b"".join(chunks))
    with wave.open(str(output), "rb") as wav:
        if wav.getnframes() != 576000:
            raise SystemExit(f"unexpected listening output duration: {output}")
    return {
        "path": str(output),
        "sha256": "sha256:" + hashlib.sha256(output.read_bytes()).hexdigest(),
        "frames": 576000,
    }

artifacts = {
    "original": concatenate("original-abc.wav", paths("baseline", "target-original-array.wav")),
    "baseline_identity": concatenate("baseline-identity-abc.wav", paths("baseline", "target-identity-array.wav")),
    "four_channel_identity": concatenate("four-channel-identity-abc.wav", paths("four-channel", "target-identity-array.wav")),
}
manifest = {
    "sample_rate": 48000,
    "channels": 2,
    "timeline": [
        {"excerpt": "A", "start_frame": 0, "end_frame": 192000, "source_index": 0, "block_index": 1},
        {"excerpt": "B", "start_frame": 192000, "end_frame": 384000, "source_index": 1, "block_index": 2},
        {"excerpt": "C", "start_frame": 384000, "end_frame": 576000, "source_index": 2, "block_index": 1},
    ],
    "artifacts": artifacts,
}
path = root / "listening" / "manifest.json"
path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
PY

require_unchanged_source
require_evidence
print "probe_recipe=$wide_recipe"
print "listening_manifest_sha256=$(shasum -a 256 "$out/listening/manifest.json" | awk '{print $1}')"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')" > "$out/completed"
trap - EXIT
