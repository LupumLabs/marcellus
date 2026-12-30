use std::path::PathBuf;

use helena::{RecipeFingerprint, Result};
use helena_infer::{
    ActiveLatentParts, ControlSweep, GeneratedDecodeConditioning, LatentControlSurface,
    OodKlWindowPolicy, ProbeAudioSpec, SensitivityProbe, ThresholdPolicy, VaeInferenceRuntime,
};
use helena_model::VaeCheckpointMeta;

use crate::commands::SynthAcceptanceArgs;
use crate::commands::active_rank_artifact::{LoadedActiveRank, load_checkpoint_bound_active_rank};
use crate::commands::shared::{parse_recipe_fingerprint, resolve_config_relative};

use super::audio::{LoadedAudio, load_audio_set, load_in_domain_audio_set, vae_probe_audio_spec};
use super::config::{
    DescriptorChoice, GeneratedConditioningPlan, RuntimePlan, load_acceptance_config,
};

pub(super) struct SynthAcceptanceInputs {
    pub(super) inference_runtime: VaeInferenceRuntime,
    pub(super) config_hash: String,
    pub(super) policy: Option<ThresholdPolicy>,
    pub(super) active_rank_path: PathBuf,
    pub(super) descriptor: DescriptorChoice,
    pub(super) generated_conditioning: GeneratedDecodeConditioning,
    pub(super) sweeps: Vec<ControlSweep>,
    pub(super) sensitivity: SensitivityProbe,
    pub(super) runtime_plan: RuntimePlan,
    pub(super) recipe: RecipeFingerprint,
    pub(super) active: ActiveLatentParts,
    pub(super) surface: LatentControlSurface,
    pub(super) audio_spec: ProbeAudioSpec,
    pub(super) ood_kl_policy: OodKlWindowPolicy,
    pub(super) in_domain: LoadedAudio,
    pub(super) probe: LoadedAudio,
}

pub(super) fn load_synth_acceptance_inputs(
    args: &SynthAcceptanceArgs,
) -> Result<SynthAcceptanceInputs> {
    let inference_runtime = VaeInferenceRuntime::new(args.backend.into(), args.batch_size);
    helena_infer::validate_vae_inference_backend(inference_runtime.backend())?;
    let (config, config_hash) = load_acceptance_config(&args.acceptance_config)?;
    let policy = config.threshold_policy()?;
    let active_rank_path = resolve_config_relative(&args.acceptance_config, config.active_rank());

    let sweeps = config.sweeps()?;
    let sensitivity = config.sensitivity()?;
    let runtime_plan = config.runtime()?;
    let recipe = parse_recipe_fingerprint(&args.recipe_hash)?;
    let checkpoint_meta = VaeCheckpointMeta::load_from_dir(&args.checkpoint)?;
    checkpoint_meta.provenance.verify_recipe(&recipe)?;
    checkpoint_meta.config.validate()?;
    let generated_conditioning_plan = config.generated_conditioning_plan(&checkpoint_meta)?;
    let LoadedActiveRank { active, surface } =
        load_checkpoint_bound_active_rank(&active_rank_path, &checkpoint_meta)?;
    let audio_spec = vae_probe_audio_spec(&checkpoint_meta)?;
    let ood_kl_policy = config.ood_kl_window_policy(audio_spec)?;
    let (in_domain, generated_conditioning) = match generated_conditioning_plan {
        GeneratedConditioningPlan::LatentOnly
        | GeneratedConditioningPlan::FrameEnergyConstant(_) => {
            let in_domain = load_audio_set(
                &args.acceptance_config,
                config.in_domain_audio(),
                audio_spec,
                ood_kl_policy,
            )?;
            let generated_conditioning =
                generated_conditioning_plan.resolve_without_calibration()?;
            (in_domain, generated_conditioning)
        }
        GeneratedConditioningPlan::FrameEnergyFromInDomain { .. } => {
            let loaded_in_domain = load_in_domain_audio_set(
                &args.acceptance_config,
                config.in_domain_audio(),
                audio_spec,
                ood_kl_policy,
            )?;
            let generated_conditioning =
                generated_conditioning_plan.resolve(loaded_in_domain.mean_frame_energy_rms)?;
            (loaded_in_domain.audio, generated_conditioning)
        }
    };
    let probe = load_audio_set(
        &args.acceptance_config,
        config.probe_audio(),
        audio_spec,
        ood_kl_policy,
    )?;

    Ok(SynthAcceptanceInputs {
        inference_runtime,
        config_hash,
        policy,
        active_rank_path,
        descriptor: config.descriptor(),
        generated_conditioning,
        sweeps,
        sensitivity,
        runtime_plan,
        recipe,
        active,
        surface,
        audio_spec,
        ood_kl_policy,
        in_domain,
        probe,
    })
}
