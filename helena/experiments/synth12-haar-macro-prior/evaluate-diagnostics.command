#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
definition="$repo/experiments/synth12-haar-macro-prior"
split="$repo/experiments/synth12-haar-macro-attention/frame-split.json"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-haar-macro-prior"
target_dir="$run_root/synth12-haar-macro-prior-build-cache"
bin="$target_dir/release/helena"
checkpoint="$out/checkpoint/best"
claim="$out/.diagnostic-evaluation-claim"
completed="$out/diagnostic-evaluation-completed"
failed="$out/diagnostic-evaluation-failed"
report="$out/diagnostic-evaluation-report.json"

source_run="$run_root/synth12-carrier-shape-level010-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
source_checkpoint="$source_run/checkpoint"
teacher_run="$run_root/synth12-haar-detail-probe-four-channel"
teacher_checkpoint="$teacher_run/checkpoint"
attention_run="$run_root/synth12-haar-macro-attention"
attention_checkpoint="$attention_run/checkpoint/best"

expected_recipe=sha256:c7237065227959a092dc11c1246e7c0c2123b43ed84e3d3d910a69ca951c8cbb
expected_definition_sha256=e8bba5de9c634b3ea13c64d2923a5e42b256d38d73009d634d2d1369f244c198
expected_split_sha256=bf45371666adf5930d9b321346642d6155e85081192869578b4b26f48028279e
expected_sidecar_sha256=ec8795e0775fe24d28ce71416fb95b436f8f2276c1eee06f61533bf785a1e797
expected_weights_sha256=e62f4fd44e3a16ba916f0d4b4aaae2fb195cdc308b32383f50f83051ee8d6d12
expected_train_report_sha256=3149762d62e580cb8cd080a0772f2a12d181d80882b5cc58cba7febe5aefb026
expected_evaluation_report_sha256=d898731068ccc1a4d0811a98b7b953555a56982c511059555a4ecdcbec4f18c1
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
  [[ -f "$out/completed" && ! -e "$out/failed" ]] || return 2
  [[ $(<"$out/source-revision") == 56c59da608f86a13fd43184e7e7ce0e08b8e872e ]] || return 2
  require_digest "$definition/experiment.toml" "$expected_definition_sha256"
  require_digest "$split" "$expected_split_sha256"
  require_digest "$checkpoint/haar-macro-prior-checkpoint.json" "$expected_sidecar_sha256"
  require_digest "$checkpoint/haar-macro-prior-weights-3072-$expected_weights_sha256.helw" \
    "$expected_weights_sha256"
  require_digest "$out/train-report.json" "$expected_train_report_sha256"
  require_digest "$out/evaluation-report.json" "$expected_evaluation_report_sha256"
  require_digest "$repo/corpus/000000.flac" "$expected_audio_000000_sha256"
  require_digest "$repo/corpus/000001.flac" "$expected_audio_000001_sha256"
  require_digest "$repo/corpus/000002.flac" "$expected_audio_000002_sha256"
}

require_unchanged_source
require_evidence
if [[ -e "$completed" || -e "$report" || -e "$failed" ]]; then
  print -u2 "refusing to overwrite existing diagnostic evaluation state: $out"
  exit 2
fi
if ! mkdir "$claim" 2>/dev/null; then
  print -u2 "refusing concurrent or repeated diagnostic evaluation: $claim"
  exit 2
fi

record_exit() {
  local exit_code=$?
  if (( exit_code != 0 )); then
    print "exit_status=$exit_code" > "$failed"
    print "exit_status=$exit_code" > "$claim/failed"
  fi
}
trap record_exit EXIT

exec > >(tee -a "$out/diagnostic-evaluation.log") 2>&1
print "started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "git_head=$source_revision"

cd "$repo"
CARGO_TARGET_DIR="$target_dir" cargo build --locked --release -p helena-cli
require_unchanged_source
require_evidence

audio=(
  "$repo/corpus/000000.flac"
  "$repo/corpus/000001.flac"
  "$repo/corpus/000002.flac"
)

"$bin" evaluate-haar-macro-prior \
  --config "$definition/experiment.toml" \
  --checkpoint "$checkpoint" \
  --recipe-hash "$expected_recipe" \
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
  > "$claim/report.json"

require_unchanged_source
require_evidence
/usr/bin/python3 - "$claim/report.json" "$repo" "$checkpoint" "$expected_recipe" \
  "$expected_weights_sha256" <<'PY'
import json
import math
import sys

report_path, repo, checkpoint, recipe, weights = sys.argv[1:]
report = json.load(open(report_path, encoding="utf-8"))
expected = {
    "project": "helena",
    "experiment_name": "synth12-haar-macro-prior",
    "backend": "wgpu",
    "batch_size": 1,
    "audio_files": 3,
    "excerpts": 9,
    "excerpt_samples": 196608,
    "excerpt_tokens": 192,
    "selection_hop_samples": 98304,
    "target_tokens": 32,
    "context_tokens": 160,
    "scored_samples": 32768,
    "sample_seeds": [1729, 2718, 3141],
    "sample_rate": 48000,
    "channels": 2,
    "checkpoint_dir": checkpoint,
    "recipe_hash": recipe,
    "checkpoint_run_id": "synth12-haar-macro-prior",
    "checkpoint_step": 3072,
    "checkpoint_weights": f"sha256:{weights}",
}
actual = {key: report.get(key) for key in expected}
if actual != expected:
    raise SystemExit(
        f"diagnostic report denominator mismatch: expected {expected!r}, got {actual!r}"
    )

expected_inputs = [
    {
        "path": f"{repo}/corpus/000000.flac",
        "sha256": "sha256:1c0ff58dd0fe7864250d2cb0e8d71eef399a10141c473fb930b2d20e4ae1c9eb",
    },
    {
        "path": f"{repo}/corpus/000001.flac",
        "sha256": "sha256:808dc902cce2340106ec5baac9bf041b1e2edad5299eaf6564ddeeadfe1109cf",
    },
    {
        "path": f"{repo}/corpus/000002.flac",
        "sha256": "sha256:7dac2a1e8b8dfb2bdfca0dabce25a9f5cd1ebfdf64ee0cec12489c0b7b51c58d",
    },
]
if report.get("input_audio") != expected_inputs:
    raise SystemExit("diagnostic report input identities changed")

split = report.get("frame_split", {})
if {
    "path": split.get("path"),
    "fingerprint": split.get("fingerprint"),
    "sample_rate": split.get("sample_rate"),
    "embargo_frames": split.get("embargo_frames"),
} != {
    "path": f"{repo}/experiments/synth12-haar-macro-attention/frame-split.json",
    "fingerprint": "sha256:84843b7bc18fcb42e7edf9e5e5dc0c16103a2dd26a203468cdcab165b5944032",
    "sample_rate": 48000,
    "embargo_frames": 196608,
}:
    raise SystemExit("diagnostic report split identity changed")

controls = report.get("controls")
expected_controls = {
    "four_channel_identity",
    "macro_context",
    "teacher_forced_prior_mean",
    "prior_mean",
    "prior_seed_1729",
    "prior_seed_2718",
    "prior_seed_3141",
}
if not isinstance(controls, list) or {item.get("control") for item in controls} != expected_controls:
    raise SystemExit("diagnostic report control set changed")

series = report.get("token_diagnostics")
expected_series = [
    "teacher_forced",
    "prior_mean",
    "prior_seed_1729",
    "prior_seed_2718",
    "prior_seed_3141",
]
if not isinstance(series, list) or [item.get("control") for item in series] != expected_series:
    raise SystemExit("diagnostic report series order or identity changed")
metric_keys = {
    "generated_token",
    "excerpts",
    "mean_negative_log_likelihood",
    "mean_location_rms_error",
    "mean_prediction_rms_error",
    "mean_standardized_location_rms_error",
    "mean_scale",
    "minimum_scale",
    "maximum_scale",
}
for item in series:
    positions = item.get("positions")
    if not isinstance(positions, list) or len(positions) != 32:
        raise SystemExit(f"diagnostic series {item.get('control')!r} needs 32 positions")
    for offset, position in enumerate(positions, 1):
        if set(position) != metric_keys:
            raise SystemExit(f"diagnostic position {offset} has an unexpected schema")
        if position["generated_token"] != offset or position["excerpts"] != 9:
            raise SystemExit(f"diagnostic position {offset} has a wrong denominator")
        values = [position[key] for key in metric_keys - {"generated_token", "excerpts"}]
        if any(not isinstance(value, (int, float)) or not math.isfinite(value) for value in values):
            raise SystemExit(f"diagnostic position {offset} contains a non-finite metric")
        if not (
            0 < position["minimum_scale"]
            <= position["mean_scale"]
            <= position["maximum_scale"]
        ):
            raise SystemExit(f"diagnostic position {offset} has invalid scale ordering")
        if item["control"] in {"teacher_forced", "prior_mean"} and not math.isclose(
            position["mean_location_rms_error"],
            position["mean_prediction_rms_error"],
            rel_tol=0,
            abs_tol=1e-12,
        ):
            raise SystemExit(f"deterministic diagnostic position {offset} changed prediction")

if report.get("previews") is not None:
    raise SystemExit("diagnostic evaluator unexpectedly published preview files")
PY

mv "$claim/report.json" "$report"
rm -f "$failed"
touch "$claim/completed"
touch "$completed"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
