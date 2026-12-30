#!/bin/zsh
set -euo pipefail

repo="${HELENA_ROOT:-$(pwd)}"
variant=${HELENA_MACRO_PRIOR_LOCATION_VARIANT:-affine}
expected_gain_head_parameter_delta=0
expected_innovation_projection_parameter_delta=0
expected_innovation_draw_policy=
stochastic_physical=0
ordered_stochastic_gate=0
gate_analyzer_args=()
case "$variant" in
  affine)
    experiment_name=synth12-haar-macro-prior-location
    learning_contract=deterministic-location
    expected_topology=deterministic_location64_v1
    expected_objective=code_mse_v1
    expected_definition_sha256=42b0e6bf32f4aca792084f2be07adc9d03ff9538df6d334a5c879239a7c4428f
    ;;
  mlp256)
    experiment_name=synth12-haar-macro-prior-location-mlp256
    learning_contract=deterministic-location-mlp256
    expected_topology=deterministic_location_mlp256_v1
    expected_objective=code_mse_v1
    expected_definition_sha256=4a68293186d607099b54b62b2b6d1762e960e2ff5de180f0343918e570eb1a39
    ;;
  decoded_physical_mlp256)
    experiment_name=synth12-haar-macro-prior-decoded-physical-mlp256
    learning_contract=deterministic-decoded-physical-mlp256
    expected_topology=deterministic_location_mlp256_v1
    expected_objective=decoded_physical_mse_v1
    expected_definition_sha256=a8c93fb864ab0cec7a8abd25281c2c61ae456c2b53acb3da6587841244e6a5d8
    ;;
  deployed_one_step_physical_mlp256)
    experiment_name=synth12-haar-macro-prior-deployed-one-step-physical-mlp256
    learning_contract=deterministic-deployed-one-step-physical-mlp256
    expected_topology=deterministic_location_mlp256_v1
    expected_objective=deployed_one_step_physical_mse_v1
    expected_definition_sha256=0209ced1011d586bf9018142d2e9c474131093ac6cd1f7fcc03805560fd96410
    ;;
  direct_physical_haar_mlp256)
    experiment_name=synth12-haar-macro-prior-direct-physical-haar-mlp256
    learning_contract=direct-physical-haar-mlp256
    expected_topology=deterministic_physical_haar_mlp256_v1
    expected_objective=direct_physical_haar_mse_v1
    expected_synthesis_path=direct_physical_haar
    expected_definition_sha256=4e8898a98494b77e6d55deb379c3632469696b9946f74916ce3ad8e9538d57ca
    ;;
  factorized_physical_haar_mlp256)
    experiment_name=synth12-haar-macro-prior-factorized-physical-haar-mlp256
    learning_contract=factorized-physical-haar-mlp256
    expected_topology=deterministic_factorized_physical_haar_mlp256_v1
    expected_objective=factorized_physical_haar_mse_v1
    expected_synthesis_path=factorized_physical_haar
    expected_gain_head_parameter_delta=1028
    expected_definition_sha256=8d54eea049db770159a3ed516c55ce82b06ebcc93f1ea58ac156701f273413bc
    ;;
  stochastic_physical_haar_energy_mlp256)
    experiment_name=synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256
    learning_contract=stochastic-physical-haar-energy-mlp256
    expected_topology=stochastic_physical_haar_energy_mlp256_v1
    expected_objective=physical_haar_energy_score_v1
    expected_synthesis_path=stochastic_physical_haar
    expected_innovation_projection_parameter_delta=16384
    expected_innovation_draw_policy=haar_macro_innovation_chacha12_rand_chacha_0_9_0_rand_core_0_9_5_rand_distr_0_5_1_normal_f32_clamp_v1
    stochastic_physical=1
    expected_definition_sha256=4d19bd8e605e8e243df2c5c5b679eb73522bdcdce7bcccfeb40113a075a6388a
    ;;
  stochastic_physical_haar_energy_mlp256_cap64)
    experiment_name=synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64
    learning_contract=stochastic-physical-haar-energy-mlp256-cap64
    expected_topology=stochastic_physical_haar_energy_mlp256_cap64_v1
    expected_objective=physical_haar_energy_score_v1
    expected_synthesis_path=stochastic_physical_haar
    expected_innovation_projection_parameter_delta=16384
    expected_innovation_draw_policy=haar_macro_innovation_chacha12_rand_chacha_0_9_0_rand_core_0_9_5_rand_distr_0_5_1_normal_f32_clamp_v1
    stochastic_physical=1
    expected_definition_sha256=ea10b8d6bcc0edc019e10a613b8cf96afb3752b2fb0e4b47ea807c416a5a032c
    ;;
  stochastic_physical_haar_energy_variogram_mlp256_cap64)
    experiment_name=synth12-haar-macro-prior-stochastic-physical-haar-energy-variogram-mlp256-cap64
    learning_contract=stochastic-physical-haar-energy-variogram-mlp256-cap64
    expected_topology=stochastic_physical_haar_energy_mlp256_cap64_v1
    expected_objective=physical_haar_energy_variogram_score_v1
    expected_synthesis_path=stochastic_physical_haar
    expected_innovation_projection_parameter_delta=16384
    expected_innovation_draw_policy=haar_macro_innovation_chacha12_rand_chacha_0_9_0_rand_core_0_9_5_rand_distr_0_5_1_normal_f32_clamp_v1
    stochastic_physical=1
    ordered_stochastic_gate=1
    gate_analyzer_args=(--learning-contract stochastic_physical_haar_energy_variogram_mlp256_cap64)
    expected_definition_sha256=1f47604a213735e1939b0fc5ba54341dc611201f368dfd456e5b17f1063f5862
    ;;
  stochastic_physical_haar_energy_variogram_local_innovation_mlp256_cap64)
    experiment_name=synth12-haar-macro-prior-stochastic-physical-haar-energy-variogram-local-innovation-mlp256-cap64
    learning_contract=stochastic-physical-haar-energy-variogram-local-innovation-mlp256-cap64
    expected_topology=stochastic_physical_haar_local_innovation_mlp256_cap64_v1
    expected_objective=physical_haar_energy_variogram_score_v1
    expected_synthesis_path=stochastic_physical_haar
    expected_innovation_projection_parameter_delta=7840
    expected_innovation_draw_policy=haar_macro_innovation_chacha12_rand_chacha_0_9_0_rand_core_0_9_5_rand_distr_0_5_1_normal_f32_clamp_v1
    stochastic_physical=1
    ordered_stochastic_gate=1
    gate_analyzer="$repo/experiments/synth12-haar-macro-prior-stochastic-physical-haar-energy-variogram-mlp256-cap64/analyze_gate.py"
    gate_analyzer_args=(--learning-contract stochastic_physical_haar_energy_variogram_local_innovation_mlp256_cap64)
    expected_definition_sha256=b7d67f3026866c2eac6aad3fe3be838fff3e6d2419664ce3abf178bb7fb49853
    ;;
  stochastic_physical_haar_energy_first_difference_mlp256_cap64)
    experiment_name=synth12-haar-macro-prior-stochastic-physical-haar-energy-first-difference-mlp256-cap64
    learning_contract=stochastic-physical-haar-energy-first-difference-mlp256-cap64
    expected_topology=stochastic_physical_haar_energy_mlp256_cap64_v1
    expected_objective=physical_haar_energy_first_difference_score_v1
    expected_synthesis_path=stochastic_physical_haar
    expected_innovation_projection_parameter_delta=16384
    expected_innovation_draw_policy=haar_macro_innovation_chacha12_rand_chacha_0_9_0_rand_core_0_9_5_rand_distr_0_5_1_normal_f32_clamp_v1
    stochastic_physical=1
    ordered_stochastic_gate=1
    expected_definition_sha256=7f51db74d61e9eadd8083a0b3fd5dbeb5cb2cf3876cb98232a553839d4a7b535
    ;;
  *)
    print -u2 "unsupported macro-prior location variant: $variant"
    exit 2
    ;;
esac
definition="$repo/experiments/$experiment_name"
gate_analyzer=${gate_analyzer:-$definition/analyze_gate.py}
split="$repo/experiments/synth12-haar-macro-attention/frame-split.json"
run_root="${HELENA_RUN_ROOT:-${HELENA_RUNS:-./helena-runs}}"
out="$run_root/$experiment_name"
target_dir="$run_root/$experiment_name-build-cache"
bin="$target_dir/release/helena"

source_run="$run_root/synth12-carrier-shape-level010-bounded-latent-skip-correction1-mlp3232-gain025-lr3e4"
source_checkpoint="$source_run/checkpoint"
source_recipe=sha256:9acbe99aefb50216408a11277ea5698cdfd956763d289182eed3672080569cd6
teacher_run="$run_root/synth12-haar-detail-probe-four-channel"
teacher_checkpoint="$teacher_run/checkpoint"
teacher_recipe=sha256:a715547fe1cdbab6cb8e361d78cafd313d8f658a765c8f15b592218e4f7691c5
attention_run="$run_root/synth12-haar-macro-attention"
attention_checkpoint="$attention_run/checkpoint/best"
attention_recipe=sha256:97022925e13ab509207727561b9bfd8836400c456945cf2e1d2e294cc428ccf4

direct_baseline_run="$run_root/synth12-haar-macro-prior-direct-physical-haar-mlp256"
direct_baseline_checkpoint="$direct_baseline_run/checkpoint/best"
direct_baseline_recipe=sha256:e5714cc1764af42583dd69df638936b58b910266846edcf329f3858b39b11cc3

expected_split_sha256=bf45371666adf5930d9b321346642d6155e85081192869578b4b26f48028279e
expected_source_sidecar_sha256=8bf533661632405e00d8c9157dd62a295fc7899841a5f41009d4bbede6de5e08
expected_source_weights_sha256=94a41b969d5c30e0408d9fb38e08faa645e0856c5647129b071644b572eaf0ac
expected_teacher_sidecar_sha256=531b236751ff5cb651e7411d146dd1226c6ed347b6d3a0efa90c5a10be8b48bf
expected_teacher_weights_sha256=f8b1e37d9f3d5aeba1b298327913aacf7363ab9a40a3b25fff0e92423d6058f0
expected_attention_sidecar_sha256=48d54294535494776d26eb408bf4f4e391d6095cc23f47cf9c7be4cde2747677
expected_attention_weights_sha256=3f6957f341dab1a96b9d1e0f10575efdaa5eda4cf7d93abc2398c70ba7c006b7
expected_direct_baseline_sidecar_sha256=223ff9216b4f37563e206c1150e57e51843b0669c0e9c36cc7ff5ebd5246a00b
expected_direct_baseline_weights_sha256=ff0052333ad187ae207a145b0bb1d434e11ba57aa7778fe6653d9b238ff77c5b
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
  if (( stochastic_physical )); then
    [[ -f "$direct_baseline_run/completed" && ! -e "$direct_baseline_run/failed" ]] || return 2
    require_digest "$direct_baseline_checkpoint/haar-macro-prior-checkpoint.json" "$expected_direct_baseline_sidecar_sha256"
    require_digest "$direct_baseline_checkpoint/haar-macro-prior-weights-3072-$expected_direct_baseline_weights_sha256.helw" "$expected_direct_baseline_weights_sha256"
  fi
  require_digest "$definition/experiment.toml" "$expected_definition_sha256"
  require_digest "$split" "$expected_split_sha256"
  require_digest "$source_checkpoint/vae-checkpoint.json" "$expected_source_sidecar_sha256"
  require_digest "$source_checkpoint/weights-1152.helw" "$expected_source_weights_sha256"
  require_digest "$teacher_checkpoint/haar-detail-probe-checkpoint.json" "$expected_teacher_sidecar_sha256"
  require_digest "$teacher_checkpoint/haar-detail-probe-weights-1152-$expected_teacher_weights_sha256.helw" "$expected_teacher_weights_sha256"
  require_digest "$attention_checkpoint/haar-macro-attention-checkpoint.json" "$expected_attention_sidecar_sha256"
  require_digest "$attention_checkpoint/haar-macro-attention-weights-1152-$expected_attention_weights_sha256.helw" "$expected_attention_weights_sha256"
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
print "learning_contract=$learning_contract"
print "excerpt_tokens=192"
print "target_tokens=32"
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
  --learning-contract "$learning_contract" \
  --backend wgpu \
  --freeze-batch-size 1 \
  > "$out/train-report.json"

/usr/bin/python3 - "$out/train-report.json" "$expected_topology" "$expected_objective" "${learning_contract//-/_}" "$expected_gain_head_parameter_delta" "$expected_innovation_projection_parameter_delta" "$expected_innovation_draw_policy" <<'PY'
import json
import math
import sys

report = json.load(open(sys.argv[1], encoding="utf-8"))
if report.get("topology") != {"topology": sys.argv[2]}:
    raise SystemExit("macro-prior location topology mismatch")
if report.get("objective") != sys.argv[3]:
    raise SystemExit("macro-prior objective mismatch")
if report.get("learning_contract") != sys.argv[4]:
    raise SystemExit("macro-prior learning contract mismatch")
if report.get("gain_head_parameter_delta") != int(sys.argv[5]):
    raise SystemExit("macro-prior gain-head parameter delta mismatch")
if report.get("innovation_projection_parameter_delta") != int(sys.argv[6]):
    raise SystemExit("macro-prior innovation-projection parameter delta mismatch")
if report.get("innovation_draw_policy", "") != sys.argv[7]:
    raise SystemExit("macro-prior innovation draw policy mismatch")
expected = {
    "backend": "wgpu",
    "excerpts": 96,
    "examples": 3072,
    "target_tokens": 32,
    "minimum_prefix_tokens": 160,
    "maximum_prefix_tokens": 191,
    "steps": 3072,
    "max_steps": 3072,
}
if {key: report.get(key) for key in expected} != expected:
    raise SystemExit("macro-prior location training denominator mismatch")
expected_scalars = {
    "code_mse_v1": {"haar_macro_prior.location_mse_loss"},
    "decoded_physical_mse_v1": {
        "haar_macro_prior.decoded_physical_mse_loss",
        "haar_macro_prior.physical_band_mse",
        "haar_macro_prior.code_mse_diagnostic",
        "haar_macro_prior.physical_low_mse",
        "haar_macro_prior.physical_low_mid_mse",
        "haar_macro_prior.physical_high_mid_mse",
        "haar_macro_prior.physical_high_mse",
    },
    "deployed_one_step_physical_mse_v1": {
        "haar_macro_prior.deployed_one_step_physical_mse_loss",
        "haar_macro_prior.physical_band_mse",
        "haar_macro_prior.code_mse_diagnostic",
        "haar_macro_prior.physical_low_mse",
        "haar_macro_prior.physical_low_mid_mse",
        "haar_macro_prior.physical_high_mid_mse",
        "haar_macro_prior.physical_high_mse",
    },
    "direct_physical_haar_mse_v1": {
        "haar_macro_prior.direct_physical_haar_mse_loss",
        "haar_macro_prior.physical_band_mse",
        "haar_macro_prior.physical_low_mse",
        "haar_macro_prior.physical_low_mid_mse",
        "haar_macro_prior.physical_high_mid_mse",
        "haar_macro_prior.physical_high_mse",
    },
    "factorized_physical_haar_mse_v1": {
        "haar_macro_prior.factorized_physical_haar_mse_loss",
        "haar_macro_prior.physical_band_mse",
        "haar_macro_prior.physical_low_mse",
        "haar_macro_prior.physical_low_mid_mse",
        "haar_macro_prior.physical_high_mid_mse",
        "haar_macro_prior.physical_high_mse",
        "haar_macro_prior.physical_low_gain_mse",
        "haar_macro_prior.physical_low_mid_gain_mse",
        "haar_macro_prior.physical_high_mid_gain_mse",
        "haar_macro_prior.physical_high_gain_mse",
        "haar_macro_prior.physical_low_shape_cosine",
        "haar_macro_prior.physical_low_mid_shape_cosine",
        "haar_macro_prior.physical_high_mid_shape_cosine",
        "haar_macro_prior.physical_high_shape_cosine",
    },
    "physical_haar_energy_score_v1": {
        "haar_macro_prior.physical_haar_energy_score_loss",
        "haar_macro_prior.physical_haar_target_distance",
        "haar_macro_prior.physical_haar_repulsive_distance",
        "haar_macro_prior.physical_haar_repulsion_to_target_ratio",
    },
    "physical_haar_energy_variogram_score_v1": {
        "haar_macro_prior.physical_haar_energy_variogram_score_loss",
        "haar_macro_prior.physical_haar_energy_score_loss",
        "haar_macro_prior.physical_haar_target_distance",
        "haar_macro_prior.physical_haar_repulsive_distance",
        "haar_macro_prior.physical_haar_repulsion_to_target_ratio",
        "haar_macro_prior.waveform_variogram_score",
        "haar_macro_prior.waveform_variogram_contribution",
    },
    "physical_haar_energy_first_difference_score_v1": {
        "haar_macro_prior.physical_haar_energy_first_difference_score_loss",
        "haar_macro_prior.physical_haar_energy_score_loss",
        "haar_macro_prior.physical_haar_target_distance",
        "haar_macro_prior.physical_haar_repulsive_distance",
        "haar_macro_prior.physical_haar_repulsion_to_target_ratio",
        "haar_macro_prior.waveform_first_difference_energy_score",
        "haar_macro_prior.waveform_first_difference_target_distance",
        "haar_macro_prior.waveform_first_difference_repulsive_distance",
        "haar_macro_prior.waveform_first_difference_repulsion_to_target_ratio",
    },
}[sys.argv[3]]
for sample in report.get("loss_samples", []):
    scalars = sample.get("scalars", {})
    if set(scalars) != expected_scalars:
        raise SystemExit("macro-prior location arm emitted an unexpected loss component")
    if not all(math.isfinite(value) for value in [sample["loss"], *scalars.values()]):
        raise SystemExit("macro-prior location training emitted a non-finite loss")
PY

prior_recipe=$(/usr/bin/python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["recipe_hash"])' "$out/train-report.json")
prior_checkpoint=$(/usr/bin/python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["best_checkpoint"]["checkpoint_dir"])' "$out/train-report.json")

evaluation_sampling_args=()
if (( stochastic_physical )); then
  evaluation_sampling_args=(
    --direct-baseline-checkpoint "$direct_baseline_checkpoint"
    --direct-baseline-recipe-hash "$direct_baseline_recipe"
    --sample-seeds 101 211 307 401 503 601 701 809
  )
fi

evaluate_population() {
  local population=$1
  local report_path=$2
  local preview_path=$3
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
    --training-learning-contract "$learning_contract" \
    "${evaluation_sampling_args[@]}" \
    --audio "${audio[@]}" \
    --evaluation-population "$population" \
    --max-windows 9 \
    --backend wgpu \
    --batch-size 1 \
    --preview-out "$preview_path" \
    > "$report_path"
}

evaluate_population held-out "$out/evaluation-report.json" "$out/previews"

/usr/bin/python3 - "$out/evaluation-report.json" "$expected_topology" "$expected_objective" "${learning_contract//-/_}" "${expected_synthesis_path:-corrected_code_decoder}" "$expected_innovation_draw_policy" "$direct_baseline_recipe" <<'PY'
import json
import math
import sys

report = json.load(open(sys.argv[1], encoding="utf-8"))
if report.get("topology") != {"topology": sys.argv[2]}:
    raise SystemExit("macro-prior location evaluation topology mismatch")
if report.get("objective") != sys.argv[3]:
    raise SystemExit("macro-prior evaluation objective mismatch")
if report.get("training_learning_contract") != sys.argv[4]:
    raise SystemExit("macro-prior evaluation learning contract mismatch")
if report.get("synthesis_path") != sys.argv[5]:
    raise SystemExit("macro-prior evaluation synthesis path mismatch")
physical = sys.argv[3] in {
    "physical_haar_energy_score_v1",
    "physical_haar_energy_variogram_score_v1",
    "physical_haar_energy_first_difference_score_v1",
}
defer_physical_safety = sys.argv[3] in {
    "physical_haar_energy_variogram_score_v1",
    "physical_haar_energy_first_difference_score_v1",
}
expected = {
    "backend": "wgpu",
    "evaluation_population": "held_out",
    "excerpts": 9,
    "target_tokens": 32,
    "context_tokens": 160,
    "scored_samples": 32768,
    "sample_seeds": [101, 211, 307, 401, 503, 601, 701, 809] if physical else [],
}
if {key: report.get(key) for key in expected} != expected:
    raise SystemExit("macro-prior location evaluation denominator mismatch")
if report.get("innovation_draw_policy", "") != sys.argv[6]:
    raise SystemExit("macro-prior evaluation innovation policy mismatch")
if physical:
    expected_controls = {
        "four_channel_identity", "macro_context",
        "direct_baseline_teacher_forced", "direct_baseline_autoregressive",
        *{f"teacher_forced_seed_{seed}" for seed in expected["sample_seeds"]},
        *{f"prior_seed_{seed}" for seed in expected["sample_seeds"]},
    }
    expected_series = [
        name
        for seed in expected["sample_seeds"]
        for name in [f"teacher_forced_seed_{seed}", f"prior_seed_{seed}"]
    ]
    expected_preview_files = 21
else:
    expected_controls = {
        "four_channel_identity", "macro_context", "teacher_forced_prior_mean", "prior_mean"
    }
    if sys.argv[3] == "direct_physical_haar_mse_v1":
        expected_controls |= {
            "teacher_forced_oracle_band_gain",
            "teacher_forced_predicted_gain_oracle_shape",
            "teacher_forced_oracle_gain_predicted_shape",
        }
    expected_series = ["teacher_forced", "prior_mean"]
    expected_preview_files = 4
if {item.get("control") for item in report.get("controls", [])} != expected_controls:
    raise SystemExit("macro-prior location control set mismatch")
series = report.get("token_diagnostics", [])
if [item.get("control") for item in series] != expected_series:
    raise SystemExit("macro-prior location diagnostic series mismatch")
for item in series:
    positions = item.get("positions", [])
    if len(positions) != 32:
        raise SystemExit("macro-prior location diagnostic extent mismatch")
    for position in positions:
        if set(position) != {
            "generated_token", "excerpts", "mean_location_rms_error",
            "mean_prediction_rms_error"
        }:
            raise SystemExit("deterministic diagnostics leaked scale state")
        if position["excerpts"] != 9 or not all(
            math.isfinite(position[key])
            for key in ["mean_location_rms_error", "mean_prediction_rms_error"]
        ):
            raise SystemExit("macro-prior location diagnostics are incomplete")
if len(report.get("previews", [])) != 9 or any(
    len(item.get("files", [])) != expected_preview_files for item in report.get("previews", [])
):
    raise SystemExit("macro-prior location preview denominator mismatch")
oracle = report.get("oracle_gain_shape")
if sys.argv[3] == "direct_physical_haar_mse_v1":
    expected_oracle = {
        "scope": "teacher_forced_token_band",
        "excerpts": 9,
        "channels": 2,
        "tokens_per_excerpt": 32,
        "token_samples": 1024,
    }
    if not isinstance(oracle, dict) or {
        key: oracle.get(key) for key in expected_oracle
    } != expected_oracle:
        raise SystemExit("direct physical oracle geometry mismatch")
    bands = oracle.get("bands")
    if not isinstance(bands, list) or [item.get("band") for item in bands] != [
        "low", "low_mid", "high_mid", "high"
    ]:
        raise SystemExit("direct physical oracle band order mismatch")
    for band in bands:
        if band.get("coefficients") != 147456:
            raise SystemExit("direct physical oracle coefficient denominator mismatch")
        finite = [
            band.get("target_rms"),
            band.get("predicted_rms"),
            band.get("predicted_to_target_rms_ratio"),
            band.get("cosine_similarity"),
            band.get("oracle_gain_mean"),
            band.get("oracle_gain_minimum"),
            band.get("oracle_gain_maximum"),
        ]
        if not all(isinstance(value, (int, float)) and math.isfinite(value) for value in finite):
            raise SystemExit("direct physical oracle metrics are incomplete")
        if not 0 <= band["oracle_gain_minimum"] <= band["oracle_gain_mean"] <= band["oracle_gain_maximum"]:
            raise SystemExit("direct physical oracle gain ordering mismatch")
        for key in ["zero_target_tokens", "zero_prediction_tokens"]:
            if not isinstance(band.get(key), int) or not 0 <= band[key] <= 288:
                raise SystemExit("direct physical oracle zero-energy count mismatch")
elif oracle is not None:
    raise SystemExit("non-direct macro prior emitted direct physical oracle state")
if physical:
    energy = report.get("physical_energy_score", {})
    if energy.get("estimator") != "unbiased_distinct_pair_v1":
        raise SystemExit("physical energy estimator mismatch")
    if energy.get("bootstrap") != {"resamples": 4096, "confidence": 0.95, "seed": 0}:
        raise SystemExit("physical energy bootstrap mismatch")
    if energy.get("direct_baseline", {}).get("recipe_hash") != sys.argv[7]:
        raise SystemExit("physical direct baseline mismatch")
    for path in ["teacher_forced", "autoregressive"]:
        values = energy.get(path, {})
        required = [
            values.get("target_distance"), values.get("repulsive_distance"),
            values.get("score"), values.get("direct_baseline_score"),
            *values.get("stochastic_minus_direct", {}).values(),
        ]
        if len(required) != 7 or not all(isinstance(value, (int, float)) and math.isfinite(value) for value in required):
            raise SystemExit(f"physical energy {path} report is incomplete")
        if abs(values["score"] - (values["target_distance"] - values["repulsive_distance"])) > 1e-6:
            raise SystemExit(f"physical energy {path} identity mismatch")
        sample_rms = energy.get(f"{path}_sample_rms", {}).get("maximum_sampled_suffix_rms")
        if not isinstance(sample_rms, (int, float)) or not math.isfinite(sample_rms):
            raise SystemExit(f"physical {path} sampled RMS is incomplete")
        if not defer_physical_safety and not (
            0 <= sample_rms
            <= energy.get("waveform_rms_cap", -math.inf) * (1 + 1e-6)
        ):
            raise SystemExit(f"physical {path} sample RMS cap failed")
    if not defer_physical_safety and energy.get("all_samples_finite") is not True:
        raise SystemExit("physical sample finiteness failed")
    if not defer_physical_safety and not (0 <= energy.get("maximum_sampled_suffix_rms", math.inf) <= energy.get("waveform_rms_cap", -math.inf) * (1 + 1e-6)):
        raise SystemExit("physical sample RMS cap failed")
PY

if [[ "$expected_objective" == physical_haar_energy_score_v1 ]]; then
  /usr/bin/python3 - "$out/evaluation-report.json" "$out/qualification.json" <<'PY'
import json
import sys

report = json.load(open(sys.argv[1], encoding="utf-8"))
energy = report["physical_energy_score"]
teacher = energy["teacher_forced"]
qualification = {
    "estimator": energy["estimator"],
    "bootstrap": energy["bootstrap"],
    "teacher_forced_stochastic_minus_direct": teacher["stochastic_minus_direct"],
    "all_samples_finite": energy["all_samples_finite"],
    "waveform_rms_cap": energy["waveform_rms_cap"],
    "maximum_sampled_suffix_rms": energy["maximum_sampled_suffix_rms"],
    "passes": energy["qualifies"],
}
expected_pass = (
    teacher["stochastic_minus_direct"]["hi"] < 0
    and energy["all_samples_finite"]
    and energy["maximum_sampled_suffix_rms"] <= energy["waveform_rms_cap"] * (1 + 1e-6)
)
if qualification["passes"] != expected_pass:
    raise SystemExit("physical qualification decision mismatch")
with open(sys.argv[2], "w", encoding="utf-8") as output:
    json.dump(qualification, output, indent=2, sort_keys=True)
    output.write("\n")
PY
elif [[ "$expected_objective" == decoded_physical_mse_v1 ||
      "$expected_objective" == deployed_one_step_physical_mse_v1 ||
      "$expected_objective" == direct_physical_haar_mse_v1 ||
      "$expected_objective" == factorized_physical_haar_mse_v1 ]]; then
  /usr/bin/python3 - "$out/evaluation-report.json" "$out/qualification.json" <<'PY'
import json
import math
import sys

report = json.load(open(sys.argv[1], encoding="utf-8"))
controls = {item["control"]: item for item in report["controls"]}
qualification = {}
for name in ["teacher_forced_prior_mean", "prior_mean"]:
    item = controls[name]
    normalized_error = item["residual_fit"]["normalized_error"]
    correlation = item["residual_fit"]["mean_zero_lag_correlation"]
    rms_ratio = item["reconstruction"]["mean_reconstruction_to_original_rms_ratio"]
    values = [normalized_error, correlation, rms_ratio]
    if not all(math.isfinite(value) for value in values):
        raise SystemExit(f"{name} qualification metrics are non-finite")
    qualification[name] = {
        "normalized_error": normalized_error,
        "correlation": correlation,
        "reconstruction_rms_ratio": rms_ratio,
        "passes": normalized_error < 0.95 and correlation >= 0.1 and rms_ratio >= 0.5,
    }
qualification["passes"] = all(item["passes"] for item in qualification.values())
with open(sys.argv[2], "w", encoding="utf-8") as output:
    json.dump(qualification, output, indent=2, sort_keys=True)
    output.write("\n")
PY
fi

if (( ordered_stochastic_gate )); then
  evaluate_population training "$out/training-evaluation-report.json" "$out/training-previews"
  /usr/bin/python3 -c 'import numpy; assert numpy.__version__ == "1.26.2", numpy.__version__'
  /usr/bin/python3 "$gate_analyzer" \
    --training-report "$out/training-evaluation-report.json" \
    --training-previews "$out/training-previews" \
    --held-out-report "$out/evaluation-report.json" \
    --held-out-previews "$out/previews" \
    "${gate_analyzer_args[@]}" \
    > "$out/gate.json"
  /usr/bin/python3 - "$out/gate.json" <<'PY'
import json
import sys

report = json.load(open(sys.argv[1], encoding="utf-8"))
if report.get("schema_version") != 1:
    raise SystemExit("ordered stochastic gate schema mismatch")
if report.get("decision") not in {
    "one_step_rejected",
    "feedback_rejected",
    "feedback_stable",
}:
    raise SystemExit("ordered stochastic gate decision is outside the closed vocabulary")
if report.get("passes") is not (report["decision"] == "feedback_stable"):
    raise SystemExit("ordered stochastic gate pass decision mismatch")
PY
fi

require_unchanged_source
require_evidence
print "completed_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')" | tee "$out/completed"
