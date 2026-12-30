#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
definition="$repo/experiments/synth12-haar-macro-prior"
split="$repo/experiments/synth12-haar-macro-attention/frame-split.json"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-haar-macro-prior"
target_dir="$run_root/synth12-haar-macro-prior-build-cache"
bin="$target_dir/release/helena"

source_run="$run_root/synth12-carrier-shape-level010-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
source_checkpoint="$source_run/checkpoint"
source_recipe=sha256:9acbe99aefb50216408a11277ea5698cdfd956763d289182eed3672080569cd6
teacher_run="$run_root/synth12-haar-detail-probe-four-channel"
teacher_checkpoint="$teacher_run/checkpoint"
teacher_evaluations="$teacher_run/evaluations"
teacher_recipe=sha256:a715547fe1cdbab6cb8e361d78cafd313d8f658a765c8f15b592218e4f7691c5
attention_run="$run_root/synth12-haar-macro-attention"
attention_checkpoint="$attention_run/checkpoint/best"
attention_recipe=sha256:97022925e13ab509207727561b9bfd8836400c456945cf2e1d2e294cc428ccf4

expected_definition_sha256=e8bba5de9c634b3ea13c64d2923a5e42b256d38d73009d634d2d1369f244c198
expected_split_sha256=bf45371666adf5930d9b321346642d6155e85081192869578b4b26f48028279e
expected_source_sidecar_sha256=8bf533661632405e00d8c9157dd62a295fc7899841a5f41009d4bbede6de5e08
expected_source_weights_sha256=94a41b969d5c30e0408d9fb38e08faa645e0856c5647129b071644b572eaf0ac
expected_source_report_sha256=26ae67a9a11e3a2cbb498028bfaeaaab6860423dbf73a989fab34c91b514fbc6
expected_teacher_sidecar_sha256=531b236751ff5cb651e7411d146dd1226c6ed347b6d3a0efa90c5a10be8b48bf
expected_teacher_weights_sha256=f8b1e37d9f3d5aeba1b298327913aacf7363ab9a40a3b25fff0e92423d6058f0
expected_teacher_report_sha256=00924700d037c662d629c2046cd89e1f71ee0c2274d85aa509a76eceb42fd68e
expected_teacher_baseline_a_sha256=4122abebf98455dba968420d369f060a3c903a5204a824a3bc9d114dbf7ea70f
expected_teacher_baseline_b_sha256=a4edf70d0ea3425a79274a792c6eab294b7d1a5566d8dbf6b6c6ab4493a7b7f0
expected_teacher_baseline_c_sha256=3f249127914f8d3a97762d42d97570ed2f64bc4539cd03c1656d8eade29f850d
expected_teacher_four_channel_a_sha256=164ca64119423be27c28c45abc57b0cd57cc9efe2a4559fa8ef284f3f5035d6a
expected_teacher_four_channel_b_sha256=abbc15725a0a9ffdcb8b4b9a01c4a54f11746dae67d9f8ea88710c7235c977e1
expected_teacher_four_channel_c_sha256=b6fc7b57b2d74873e8672e39fdd7934862bfe0105abf6d283a3af5b898d247a6
expected_teacher_listening_manifest_sha256=92f64c09a53a0a49d2929bea78dfb84bd0e6f0beda0000c28a3aa0a0076dbb56
expected_attention_sidecar_sha256=48d54294535494776d26eb408bf4f4e391d6095cc23f47cf9c7be4cde2747677
expected_attention_weights_sha256=3f6957f341dab1a96b9d1e0f10575efdaa5eda4cf7d93abc2398c70ba7c006b7
expected_attention_report_sha256=c6d84cbc0f601a4ecf882ba63ca824f689320e5776f961fee0f963654cd36e4f
expected_attention_evaluation_sha256=d765baa95bdbbd8c732e91c89cb8a90e5943503d24107f4dae695e7cc7afef4b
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
  [[ -f "$teacher_run/completed" && ! -e "$teacher_run/failed" ]] || return 2
  [[ -f "$attention_run/completed" && ! -e "$attention_run/failed" ]] || return 2
  require_digest "$definition/experiment.toml" "$expected_definition_sha256"
  require_digest "$split" "$expected_split_sha256"
  require_digest "$source_checkpoint/vae-checkpoint.json" "$expected_source_sidecar_sha256"
  require_digest "$source_checkpoint/weights-1152.helw" "$expected_source_weights_sha256"
  require_digest "$source_run/train-report.json" "$expected_source_report_sha256"
  require_digest "$teacher_checkpoint/haar-detail-probe-checkpoint.json" "$expected_teacher_sidecar_sha256"
  require_digest "$teacher_checkpoint/haar-detail-probe-weights-1152-$expected_teacher_weights_sha256.helw" "$expected_teacher_weights_sha256"
  require_digest "$teacher_run/train-report.json" "$expected_teacher_report_sha256"
  require_digest "$teacher_evaluations/baseline-a/report.json" "$expected_teacher_baseline_a_sha256"
  require_digest "$teacher_evaluations/baseline-b/report.json" "$expected_teacher_baseline_b_sha256"
  require_digest "$teacher_evaluations/baseline-c/report.json" "$expected_teacher_baseline_c_sha256"
  require_digest "$teacher_evaluations/four-channel-a/report.json" "$expected_teacher_four_channel_a_sha256"
  require_digest "$teacher_evaluations/four-channel-b/report.json" "$expected_teacher_four_channel_b_sha256"
  require_digest "$teacher_evaluations/four-channel-c/report.json" "$expected_teacher_four_channel_c_sha256"
  require_digest "$teacher_run/listening/manifest.json" "$expected_teacher_listening_manifest_sha256"
  require_digest "$attention_checkpoint/haar-macro-attention-checkpoint.json" "$expected_attention_sidecar_sha256"
  require_digest "$attention_checkpoint/haar-macro-attention-weights-1152-$expected_attention_weights_sha256.helw" "$expected_attention_weights_sha256"
  require_digest "$attention_run/train-report.json" "$expected_attention_report_sha256"
  require_digest "$attention_run/evaluation-report.json" "$expected_attention_evaluation_sha256"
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
print "excerpt_tokens=192"
print "target_tokens=32"
print "sample_seeds=1729,2718,3141"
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

"$bin" train-haar-macro-prior \
  --config "$definition/experiment.toml" \
  --source-checkpoint "$source_checkpoint" \
  --source-recipe-hash "$source_recipe" \
  --teacher-checkpoint "$teacher_checkpoint" \
  --teacher-recipe-hash "$teacher_recipe" \
  --attention-checkpoint "$attention_checkpoint" \
  --attention-recipe-hash "$attention_recipe" \
  --split "$split" \
  --audio "${audio[@]}" \
  --out "$out/checkpoint" \
  --max-windows 96 \
  --target-tokens 32 \
  --backend wgpu \
  --freeze-batch-size 1 \
  > "$out/train-report.json"

/usr/bin/python3 - "$out/train-report.json" <<'PY'
import json
import math
import sys

report = json.load(open(sys.argv[1], encoding="utf-8"))
if report["backend"] != "wgpu" or report["excerpts"] != 96:
    raise SystemExit("macro-prior training backend or excerpt denominator mismatch")
if report["examples"] != 3072 or report["target_tokens"] != 32:
    raise SystemExit("macro-prior teacher-forced denominator mismatch")
if report["excerpt_samples"] != 196608 or report["excerpt_tokens"] != 192:
    raise SystemExit("macro-prior excerpt geometry mismatch")
if report["selection_hop_samples"] != 98304:
    raise SystemExit("macro-prior selection hop mismatch")
if report["minimum_prefix_tokens"] != 160 or report["maximum_prefix_tokens"] != 191:
    raise SystemExit("macro-prior prefix extent mismatch")
if report["predicted_samples"] != 32768:
    raise SystemExit("macro-prior predicted suffix mismatch")
if report["steps"] != 3072 or report["max_steps"] != 3072:
    raise SystemExit("macro-prior training horizon mismatch")
for sample in report.get("loss_samples", []):
    for value in [sample["loss"], *sample["scalars"].values()]:
        if not math.isfinite(value):
            raise SystemExit("macro-prior training emitted a non-finite loss")
PY

prior_recipe=$(/usr/bin/python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["recipe_hash"])' "$out/train-report.json")
prior_checkpoint=$(/usr/bin/python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["best_checkpoint"]["checkpoint_dir"])' "$out/train-report.json")

"$bin" evaluate-haar-macro-prior \
  --config "$definition/experiment.toml" \
  --checkpoint "$prior_checkpoint" \
  --recipe-hash "$prior_recipe" \
  --attention-checkpoint "$attention_checkpoint" \
  --teacher-checkpoint "$teacher_checkpoint" \
  --source-checkpoint "$source_checkpoint" \
  --split "$split" \
  --training-max-windows 96 \
  --training-target-tokens 32 \
  --audio "${audio[@]}" \
  --max-windows 9 \
  --sample-seeds 1729 2718 3141 \
  --backend wgpu \
  --batch-size 1 \
  --preview-out "$out/previews" \
  > "$out/evaluation-report.json"

/usr/bin/python3 - "$out/evaluation-report.json" <<'PY'
import json
import sys

report = json.load(open(sys.argv[1], encoding="utf-8"))
if report["backend"] != "wgpu" or report["excerpts"] != 9:
    raise SystemExit("macro-prior evaluation backend or denominator mismatch")
if report["target_tokens"] != 32 or report["context_tokens"] != 160:
    raise SystemExit("macro-prior evaluation rollout extent mismatch")
if report["scored_samples"] != 32768 or report["sample_seeds"] != [1729, 2718, 3141]:
    raise SystemExit("macro-prior evaluation score or seed policy mismatch")
if len(report["previews"]) != 9:
    raise SystemExit("macro-prior evaluation preview denominator mismatch")
cells = {(item["source_index"], item["block_index"]) for item in report["previews"]}
if cells != {(source, block) for source in range(3) for block in range(3)}:
    raise SystemExit("macro-prior evaluation does not cover every source/block cell")
if any(len(item["files"]) != 7 for item in report["previews"]):
    raise SystemExit("macro-prior preview control count mismatch")
controls = {item["control"] for item in report["controls"]}
expected = {
    "four_channel_identity",
    "macro_context",
    "teacher_forced_prior_mean",
    "prior_mean",
    "prior_seed_1729",
    "prior_seed_2718",
    "prior_seed_3141",
}
if controls != expected:
    raise SystemExit("macro-prior evaluation controls mismatch")
PY

print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')" | tee "$out/completed"
