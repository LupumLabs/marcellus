#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
experiment="$repo/experiments/synth12-fine-detail-head-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/synth12-fine-detail-head-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
checkpoint="$out/checkpoint/best"
checkpoint_sidecar="$checkpoint/vae-checkpoint.json"
checkpoint_weights="$checkpoint/weights-1152.helw"
train_report="$out/train-report.json"
training_log="$out/run.log"
claim="$out/.carrier-projection-evaluation-claim"
target_dir="$claim/cargo-target"
bin="$target_dir/debug/helena"
reconstructions="$out/carrier-projection-reconstructions"
report="$out/carrier-projection-reconstruction-report.json"
completed="$out/carrier-projection-evaluation-completed"
failed="$out/carrier-projection-evaluation-failed"
run_completed="$out/completed"
run_failed="$out/failed"
expected_run_id=synth12-fine-detail-head-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4
expected_step=1152
expected_recipe=sha256:a35899a439b3844ae97009e739b03624e1f29f245e580636a17de522db9c300e
expected_config=sha256:4fc407ab686e88dca83f8bed92d1381f099ab5d21fd46e8c30106ab19a477fb9
expected_training_revision=ab8f0f3e51c3a59b7c2408a00d9e418e1d899e35
expected_sidecar_sha256=28c93b25bed446853a001d96acfd73c507ba879998323a463c8f4d621386635b
expected_weights_sha256=f5dd3754bdedb8426b18e0726d4e990ccd4f02886eb61bea16df7e61e0b20616
expected_train_report_sha256=f19e908106fad53384b7b419290e720452b1a25400e3318464ac7bcb1cfa6741
expected_training_log_sha256=4ea114b3563d11aaeee55225812e064721daf01d08e776171f3e5cb59e04fdef

require_digest() {
  local path=$1
  local expected=$2
  local label=$3
  local actual
  if ! actual=$(/usr/bin/shasum -a 256 "$path"); then
    print -u2 "cannot hash $label: $path"
    return 2
  fi
  actual=${actual%% *}
  if [[ "$actual" != "$expected" ]]; then
    print -u2 "$label digest mismatch: $actual"
    return 2
  fi
}

require_checkpoint_evidence() {
  require_digest "$checkpoint_sidecar" "$expected_sidecar_sha256" "checkpoint sidecar"
  require_digest "$checkpoint_weights" "$expected_weights_sha256" "checkpoint weights"
  require_digest "$train_report" "$expected_train_report_sha256" "train report"
  require_digest "$training_log" "$expected_training_log_sha256" "training log"
}

if [[ ! -f "$checkpoint_sidecar" ]]; then
  print -u2 "best checkpoint sidecar is missing: $checkpoint_sidecar"
  exit 2
fi
if [[ ! -f "$checkpoint_weights" ]]; then
  print -u2 "best checkpoint weights are missing: $checkpoint_weights"
  exit 2
fi
if [[ ! -f "$run_completed" ]]; then
  print -u2 "completed training marker is missing: $run_completed"
  exit 2
fi
if [[ -e "$run_failed" ]]; then
  print -u2 "completed training run has a failure marker: $run_failed"
  exit 2
fi
if [[ ! -f "$train_report" ]]; then
  print -u2 "completed train report is missing: $train_report"
  exit 2
fi
if [[ ! -f "$training_log" ]]; then
  print -u2 "training log is missing: $training_log"
  exit 2
fi
if ! /usr/bin/python3 -c '
import json
import sys

sidecar_path, report_path, log_path, run_id, step, recipe, config, revision = sys.argv[1:]
step = int(step)
sidecar = json.load(open(sidecar_path))
report = json.load(open(report_path))
provenance = sidecar["meta"]["provenance"]
expected_sidecar = {
    "run_id": run_id,
    "step": step,
    "recipe": recipe,
    "weights_file": f"weights-{step}.helw",
}
if provenance != expected_sidecar:
    raise SystemExit(
        f"checkpoint provenance mismatch: expected {expected_sidecar!r}, got {provenance!r}"
    )
expected_report = {
    "experiment_name": run_id,
    "steps": step,
    "max_steps": step,
    "windows": 384,
    "max_windows": 384,
    "config_hash": config,
    "recipe_hash": recipe,
}
actual_report = {key: report.get(key) for key in expected_report}
if actual_report != expected_report:
    raise SystemExit(
        f"train report provenance mismatch: expected {expected_report!r}, got {actual_report!r}"
    )
best = report.get("best_checkpoint") or {}
if best.get("completed_steps") != step:
    raise SystemExit(
        f"best checkpoint step mismatch: expected {step}, got {best.get('"'"'completed_steps'"'"')!r}"
    )
expected_revision_line = f"git_head={revision}"
with open(log_path) as training_log:
    revision_lines = [line.rstrip("\n") for line in training_log if line.startswith("git_head=")]
if revision_lines != [expected_revision_line]:
    raise SystemExit(
        f"training revision mismatch: expected {[expected_revision_line]!r}, got {revision_lines!r}"
    )
' "$checkpoint_sidecar" "$train_report" "$training_log" "$expected_run_id" \
  "$expected_step" "$expected_recipe" "$expected_config" "$expected_training_revision"; then
  exit 2
fi
require_checkpoint_evidence

source_revision=$(git -C "$repo" rev-parse HEAD)
require_unchanged_source() {
  if [[ $(git -C "$repo" rev-parse HEAD) != "$source_revision" ]] ||
     [[ -n $(git -C "$repo" status --porcelain=v1 --untracked-files=normal) ]]; then
    print -u2 "source revision or worktree changed during carrier projection evaluation"
    return 2
  fi
}

require_unchanged_source
if [[ -e "$completed" ]]; then
  print -u2 "refusing to overwrite completed carrier projection evaluation: $out"
  exit 2
fi
if [[ -e "$report" || -e "$reconstructions" ]]; then
  print -u2 "refusing to overwrite carrier projection output: $out"
  exit 2
fi
if ! mkdir "$claim" 2>/dev/null; then
  print -u2 "refusing concurrent or repeated carrier projection evaluation: $claim"
  exit 2
fi

record_exit() {
  local exit_code=$?
  if (( exit_code != 0 )); then
    rm -f "$completed" "$claim/completed"
    print "exit_status=$exit_code" > "$failed"
    print "exit_status=$exit_code" > "$claim/failed"
  fi
}
trap record_exit EXIT

exec > >(tee -a "$out/carrier-projection-evaluation.log") 2>&1
print "started_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
print "git_head=$source_revision"

cd "$repo"
CARGO_TARGET_DIR="$target_dir" cargo build --locked -p helena-cli
require_checkpoint_evidence
require_unchanged_source

"$bin" vae-reconstruct \
  --config "$experiment/experiment.toml" \
  --checkpoint "$checkpoint" \
  --recipe-hash "$expected_recipe" \
  --audio "$repo/corpus/000000.flac" \
  --audio "$repo/corpus/000001.flac" \
  --audio "$repo/corpus/000002.flac" \
  --out "$reconstructions" \
  --max-windows 384 \
  --limit 6 \
  --backend wgpu \
  --batch-size 2 \
  > "$claim/reconstruction-report.json"

if ! /usr/bin/python3 -c '
import json
import math
import pathlib
import sys

report_path, repo, out, checkpoint, run_id, step, recipe, config = sys.argv[1:]
step = int(step)
report = json.load(open(report_path))
expected = {
    "checkpoint": checkpoint,
    "checkpoint_run_id": run_id,
    "checkpoint_step": step,
    "recipe_hash": recipe,
    "config_hash": config,
    "sample_rate": 48000,
    "channels": 2,
    "backend": "wgpu",
    "batch_size": 2,
    "audio_files": 3,
    "windows": 384,
    "max_windows": 384,
    "exported_pairs": 6,
}
actual = {key: report.get(key) for key in expected}
if actual != expected:
    raise SystemExit(
        f"carrier projection denominator mismatch: expected {expected!r}, got {actual!r}"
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
    raise SystemExit(
        f"carrier projection input mismatch: expected {expected_inputs!r}, "
        f"got {report.get('"'"'input_audio'"'"')!r}"
    )

axis_keys = {"tracking", "response"}
def validate_responsiveness(name, value):
    if not isinstance(value, dict) or set(value) != {"energy", "spectral"}:
        raise SystemExit(f"{name} responsiveness is incomplete: {value!r}")
    for axis_name in ("energy", "spectral"):
        axis = value[axis_name]
        if not isinstance(axis, dict) or set(axis) != axis_keys:
            raise SystemExit(f"{name} {axis_name} axis is incomplete: {axis!r}")
        tracking = axis["tracking"]
        response = axis["response"]
        if (
            type(tracking) not in (int, float)
            or not math.isfinite(tracking)
            or not -1 <= tracking <= 1
        ):
            raise SystemExit(f"{name} {axis_name} tracking is invalid: {tracking!r}")
        if type(response) not in (int, float) or not math.isfinite(response) or response < 0:
            raise SystemExit(f"{name} {axis_name} response is invalid: {response!r}")

projection_responsiveness = report.get("carrier_projection_responsiveness")
expected_components = {
    "weight_only",
    "temporally_centered_weight_only",
    "bias_only",
}
if not isinstance(projection_responsiveness, dict) or set(projection_responsiveness) != expected_components:
    raise SystemExit(
        f"carrier projection responsiveness is incomplete: {projection_responsiveness!r}"
    )
for component_name in expected_components:
    validate_responsiveness(component_name, projection_responsiveness[component_name])

pairs = report.get("pairs")
if not isinstance(pairs, list) or len(pairs) != 6:
    raise SystemExit(f"carrier projection report needs exactly six pairs, got {pairs!r}")
projection_keys = {
    "weight_only_rms",
    "weight_only_to_carrier_rms_ratio",
    "temporally_centered_weight_only_rms",
    "temporally_centered_weight_only_to_carrier_rms_ratio",
    "bias_only_rms",
    "bias_only_to_carrier_rms_ratio",
}
component_metrics = (
    ("weight_only_rms", "weight_only_to_carrier_rms_ratio"),
    (
        "temporally_centered_weight_only_rms",
        "temporally_centered_weight_only_to_carrier_rms_ratio",
    ),
    ("bias_only_rms", "bias_only_to_carrier_rms_ratio"),
)
reconstruction_dir = pathlib.Path(out) / "carrier-projection-reconstructions"
for index, pair in enumerate(pairs):
    expected_pair = {
        "index": index,
        "frames": 12000,
        "duration_seconds": 0.25,
        "original_wav": str(reconstruction_dir / f"original-{index:06}.wav"),
        "reconstruction_wav": str(reconstruction_dir / f"reconstruction-{index:06}.wav"),
    }
    actual_pair = {key: pair.get(key) for key in expected_pair}
    if actual_pair != expected_pair:
        raise SystemExit(
            f"carrier projection pair {index} mismatch: expected {expected_pair!r}, "
            f"got {actual_pair!r}"
        )
    for wav_key in ("original_wav", "reconstruction_wav"):
        if not pathlib.Path(pair[wav_key]).is_file():
            raise SystemExit(f"carrier projection pair {index} is missing {wav_key}")
    attribution = pair.get("decoder_attribution")
    if not isinstance(attribution, dict):
        raise SystemExit(f"carrier projection pair {index} has no decoder attribution")
    carrier_rms = attribution.get("carrier_rms")
    if type(carrier_rms) not in (int, float) or not math.isfinite(carrier_rms) or carrier_rms <= 0:
        raise SystemExit(f"carrier projection pair {index} carrier RMS is invalid: {carrier_rms!r}")
    projection = attribution.get("carrier_projection")
    if not isinstance(projection, dict) or set(projection) != projection_keys:
        raise SystemExit(
            f"carrier projection pair {index} attribution is incomplete: {projection!r}"
        )
    for rms_key, ratio_key in component_metrics:
        rms = projection[rms_key]
        ratio = projection[ratio_key]
        if type(rms) not in (int, float) or not math.isfinite(rms) or rms < 0:
            raise SystemExit(
                f"carrier projection pair {index} metric {rms_key} is invalid: {rms!r}"
            )
        if type(ratio) not in (int, float) or not math.isfinite(ratio) or ratio < 0:
            raise SystemExit(
                f"carrier projection pair {index} metric {ratio_key} is invalid: {ratio!r}"
            )
        if not math.isclose(ratio, rms / carrier_rms, rel_tol=1e-12, abs_tol=1e-15):
            raise SystemExit(
                f"carrier projection pair {index} metric {ratio_key} has the wrong denominator"
            )
' "$claim/reconstruction-report.json" "$repo" "$out" "$checkpoint" \
  "$expected_run_id" "$expected_step" "$expected_recipe" "$expected_config"; then
  exit 2
fi

require_checkpoint_evidence
require_unchanged_source
mv "$claim/reconstruction-report.json" "$report"
rm -f "$failed"
require_checkpoint_evidence
require_unchanged_source
touch "$claim/completed"
require_checkpoint_evidence
require_unchanged_source
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
touch "$completed"
