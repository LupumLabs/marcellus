#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
definition="$repo/experiments/synth12-haar-macro-prior-direct-physical-haar-mlp256"
split="$repo/experiments/synth12-haar-macro-attention/frame-split.json"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-haar-macro-prior-direct-physical-haar-mlp256"
target_dir="$run_root/synth12-haar-macro-prior-direct-physical-haar-mlp256-build-cache"
bin="$target_dir/release/helena"
checkpoint="$out/checkpoint/best"
claim="$out/.oracle-evaluation-claim"
completed="$out/oracle-evaluation-completed"
failed="$out/oracle-evaluation-failed"
report="$out/oracle-evaluation-report.json"
decision="$out/oracle-evaluation-decision.json"

source_run="$run_root/synth12-carrier-shape-level010-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
source_checkpoint="$source_run/checkpoint"
teacher_run="$run_root/synth12-haar-detail-probe-four-channel"
teacher_checkpoint="$teacher_run/checkpoint"
attention_run="$run_root/synth12-haar-macro-attention"
attention_checkpoint="$attention_run/checkpoint/best"

expected_recipe=sha256:e5714cc1764af42583dd69df638936b58b910266846edcf329f3858b39b11cc3
expected_definition_sha256=4e8898a98494b77e6d55deb379c3632469696b9946f74916ce3ad8e9538d57ca
expected_split_sha256=bf45371666adf5930d9b321346642d6155e85081192869578b4b26f48028279e
expected_sidecar_sha256=223ff9216b4f37563e206c1150e57e51843b0669c0e9c36cc7ff5ebd5246a00b
expected_weights_sha256=ff0052333ad187ae207a145b0bb1d434e11ba57aa7778fe6653d9b238ff77c5b
expected_train_report_sha256=ed5404ff3a0c4e184c643ee0aea5ece54fcd9d33535373642268ff4927f102dc
expected_evaluation_report_sha256=10977a6e3bde693b43ceb64798e827370ecbe067cf7a628ce5bcd306209ab799
expected_qualification_sha256=9378a02aeb64c1d812ae054a9a427a9b6843c9ecf9c360e673c97c6601b30fd3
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
  [[ $(<"$out/source-revision") == 95cafb69c23b798cdc79e1b20850522b12b1342f ]] || return 2
  require_digest "$definition/experiment.toml" "$expected_definition_sha256"
  require_digest "$split" "$expected_split_sha256"
  require_digest "$checkpoint/haar-macro-prior-checkpoint.json" "$expected_sidecar_sha256"
  require_digest \
    "$checkpoint/haar-macro-prior-weights-3072-$expected_weights_sha256.helw" \
    "$expected_weights_sha256"
  require_digest "$out/train-report.json" "$expected_train_report_sha256"
  require_digest "$out/evaluation-report.json" "$expected_evaluation_report_sha256"
  require_digest "$out/qualification.json" "$expected_qualification_sha256"
  require_digest "$repo/corpus/000000.flac" "$expected_audio_000000_sha256"
  require_digest "$repo/corpus/000001.flac" "$expected_audio_000001_sha256"
  require_digest "$repo/corpus/000002.flac" "$expected_audio_000002_sha256"
}

require_unchanged_source
require_evidence
if [[ -e "$completed" || -e "$report" || -e "$decision" || -e "$failed" ]]; then
  print -u2 "refusing to overwrite existing oracle evaluation state: $out"
  exit 2
fi
if ! mkdir "$claim" 2>/dev/null; then
  print -u2 "refusing concurrent or repeated oracle evaluation: $claim"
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

exec > >(tee -a "$out/oracle-evaluation.log") 2>&1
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
  --training-learning-contract direct-physical-haar-mlp256 \
  --audio "${audio[@]}" \
  --max-windows 9 \
  --backend wgpu \
  --batch-size 1 \
  > "$claim/report.json"

require_unchanged_source
require_evidence
/usr/bin/python3 - "$claim/report.json" "$claim/decision.json" \
  "$out/evaluation-report.json" "$checkpoint" "$expected_recipe" \
  "$expected_weights_sha256" <<'PY'
import json
import math
import sys

report_path, decision_path, baseline_path, checkpoint, recipe, weights = sys.argv[1:]
report = json.load(open(report_path, encoding="utf-8"))
baseline = json.load(open(baseline_path, encoding="utf-8"))
expected = {
    "project": "helena",
    "experiment_name": "synth12-haar-macro-prior-direct-physical-haar-mlp256",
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
    "sample_seeds": [],
    "sample_rate": 48000,
    "channels": 2,
    "training_learning_contract": "direct_physical_haar_mlp256",
    "topology": {"topology": "deterministic_physical_haar_mlp256_v1"},
    "objective": "direct_physical_haar_mse_v1",
    "synthesis_path": "direct_physical_haar",
    "checkpoint_dir": checkpoint,
    "recipe_hash": recipe,
    "checkpoint_run_id": "synth12-haar-macro-prior-direct-physical-haar-mlp256",
    "checkpoint_step": 3072,
    "checkpoint_weights": f"sha256:{weights}",
}
actual = {key: report.get(key) for key in expected}
if actual != expected:
    raise SystemExit(f"oracle report identity mismatch: expected {expected!r}, got {actual!r}")

expected_controls = {
    "four_channel_identity",
    "macro_context",
    "teacher_forced_prior_mean",
    "prior_mean",
    "teacher_forced_oracle_band_gain",
    "teacher_forced_predicted_gain_oracle_shape",
    "teacher_forced_oracle_gain_predicted_shape",
}
controls = report.get("controls")
if not isinstance(controls, list) or {item.get("control") for item in controls} != expected_controls:
    raise SystemExit("oracle report control set changed")
controls = {item["control"]: item for item in controls}
baseline_controls = {item["control"]: item for item in baseline["controls"]}
metric_paths = [
    ("residual_fit", "normalized_error"),
    ("residual_fit", "mean_zero_lag_correlation"),
    ("reconstruction", "mean_reconstruction_to_original_rms_ratio"),
]
for name in ["four_channel_identity", "macro_context", "teacher_forced_prior_mean", "prior_mean"]:
    for outer, inner in metric_paths:
        current = controls[name][outer][inner]
        previous = baseline_controls[name][outer][inner]
        if not math.isclose(current, previous, rel_tol=0, abs_tol=1e-9):
            raise SystemExit(f"existing control {name} metric {outer}.{inner} changed")

oracle = report.get("oracle_gain_shape")
expected_oracle = {
    "scope": "teacher_forced_token_band",
    "excerpts": 9,
    "channels": 2,
    "tokens_per_excerpt": 32,
    "token_samples": 1024,
}
if not isinstance(oracle, dict) or {key: oracle.get(key) for key in expected_oracle} != expected_oracle:
    raise SystemExit("oracle report geometry changed")
bands = oracle.get("bands")
if not isinstance(bands, list) or [item.get("band") for item in bands] != [
    "low", "low_mid", "high_mid", "high"
]:
    raise SystemExit("oracle report band order changed")
for band in bands:
    if band.get("coefficients") != 147456:
        raise SystemExit(f"oracle band {band.get('band')!r} denominator changed")
    finite = [
        band.get("target_rms"),
        band.get("predicted_rms"),
        band.get("predicted_to_target_rms_ratio"),
        band.get("cosine_similarity"),
        band.get("oracle_gain_mean"),
        band.get("oracle_gain_minimum"),
        band.get("oracle_gain_maximum"),
    ]
    if any(not isinstance(value, (int, float)) or not math.isfinite(value) for value in finite):
        raise SystemExit(f"oracle band {band.get('band')!r} contains non-finite values")
    if not 0 <= band["oracle_gain_minimum"] <= band["oracle_gain_mean"] <= band["oracle_gain_maximum"]:
        raise SystemExit(f"oracle band {band.get('band')!r} gain ordering changed")
    for key in ["zero_target_tokens", "zero_prediction_tokens"]:
        if not isinstance(band.get(key), int) or not 0 <= band[key] <= 288:
            raise SystemExit(f"oracle band {band.get('band')!r} has invalid {key}")

def metrics(name):
    control = controls[name]
    values = {
        "normalized_error": control["residual_fit"]["normalized_error"],
        "correlation": control["residual_fit"]["mean_zero_lag_correlation"],
        "reconstruction_rms_ratio": control["reconstruction"][
            "mean_reconstruction_to_original_rms_ratio"
        ],
    }
    if not all(math.isfinite(value) for value in values.values()):
        raise SystemExit(f"oracle control {name} contains non-finite decision metrics")
    return values

base = metrics("teacher_forced_prior_mean")
oracle_band_gain = metrics("teacher_forced_oracle_band_gain")
predicted_gain_oracle_shape = metrics("teacher_forced_predicted_gain_oracle_shape")
oracle_gain_predicted_shape = metrics("teacher_forced_oracle_gain_predicted_shape")

def material_improvement(candidate):
    error_closes = (
        base["normalized_error"] - candidate["normalized_error"] >= 0.02
        or candidate["normalized_error"] < 0.95
    )
    level_closes = (
        candidate["reconstruction_rms_ratio"] - base["reconstruction_rms_ratio"] >= 0.10
        or candidate["reconstruction_rms_ratio"] >= 0.5
    )
    correlation_holds = candidate["correlation"] >= base["correlation"] - 0.01
    return (error_closes or level_closes) and correlation_holds

decision = {
    "scope": "frozen_teacher_forced_direct_physical_checkpoint",
    "baseline": base,
    "oracle_band_gain": oracle_band_gain,
    "predicted_gain_oracle_shape": predicted_gain_oracle_shape,
    "oracle_gain_predicted_shape": oracle_gain_predicted_shape,
    "scale_materially_closes_gap": material_improvement(oracle_gain_predicted_shape),
    "shape_materially_closes_gap": material_improvement(predicted_gain_oracle_shape),
}
decision["select_gain_times_unit_rms_shape_training"] = decision[
    "scale_materially_closes_gap"
]
with open(decision_path, "w", encoding="utf-8") as output:
    json.dump(decision, output, indent=2, sort_keys=True)
    output.write("\n")
PY

mv "$claim/report.json" "$report"
mv "$claim/decision.json" "$decision"
rm -f "$failed"
touch "$claim/completed"
touch "$completed"
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
