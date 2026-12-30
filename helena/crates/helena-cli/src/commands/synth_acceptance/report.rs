use std::num::NonZeroUsize;
use std::path::Path;

use helena_infer::{
    GeneratedDecodeConditioning, LatentControlSurface, OodKlWindowPolicy, SynthAcceptanceReport,
};
use helena_model::VaeCheckpointMeta;

use crate::commands::SynthAcceptanceArgs;
use crate::commands::shared::path_string;
use crate::reports::{
    AudioFileReport, GeneratedDecodeConditioningReport, SynthAcceptanceCliReport,
    SynthAcceptanceInputReport, SynthAcceptancePolicyReport, SynthAcceptanceReportContext,
};

use super::config::{DescriptorChoice, RuntimePlan};

pub(super) struct SynthAcceptanceCliReportSpec<'a> {
    pub(super) args: SynthAcceptanceArgs,
    pub(super) acceptance_config_hash: String,
    pub(super) active_rank_path: &'a Path,
    pub(super) descriptor: DescriptorChoice,
    pub(super) backend: &'static str,
    pub(super) batch_size: NonZeroUsize,
    pub(super) meta: &'a VaeCheckpointMeta,
    pub(super) surface: &'a LatentControlSurface,
    pub(super) inputs: SynthAcceptanceCliInputSpec<'a>,
    pub(super) report: &'a SynthAcceptanceReport,
    pub(super) preview_wavs: Vec<String>,
    pub(super) policy: Option<SynthAcceptancePolicyReport>,
}

pub(super) struct SynthAcceptanceCliInputSpec<'a> {
    pub(super) encoder_stride: NonZeroUsize,
    pub(super) generated_conditioning: GeneratedDecodeConditioning,
    pub(super) ood_kl_policy: OodKlWindowPolicy,
    pub(super) sweep_count: usize,
    pub(super) sensitivity_points: NonZeroUsize,
    pub(super) runtime_plan: &'a RuntimePlan,
    pub(super) in_domain_audio: Vec<AudioFileReport>,
    pub(super) probe_audio: Vec<AudioFileReport>,
}

pub(super) fn synth_acceptance_cli_report(
    spec: SynthAcceptanceCliReportSpec<'_>,
) -> SynthAcceptanceCliReport {
    SynthAcceptanceCliReport::new(
        SynthAcceptanceReportContext {
            checkpoint: path_string(&spec.args.checkpoint),
            recipe_hash: spec.args.recipe_hash,
            acceptance_config: path_string(&spec.args.acceptance_config),
            acceptance_config_hash: spec.acceptance_config_hash,
            active_rank: path_string(spec.active_rank_path),
            descriptor: spec.descriptor.as_str().to_owned(),
            backend: spec.backend.to_owned(),
            batch_size: spec.batch_size.get(),
            meta: spec.meta,
            surface: spec.surface,
        },
        synth_acceptance_input_report(spec.inputs),
        spec.report,
        spec.preview_wavs,
        spec.policy,
    )
}

fn synth_acceptance_input_report(
    spec: SynthAcceptanceCliInputSpec<'_>,
) -> SynthAcceptanceInputReport {
    SynthAcceptanceInputReport {
        encoder_stride: spec.encoder_stride.get(),
        generated_conditioning: GeneratedDecodeConditioningReport::from(
            spec.generated_conditioning,
        ),
        ood_kl_window_frames: spec.ood_kl_policy.window_frames.get(),
        ood_kl_max_windows_per_file: spec.ood_kl_policy.max_windows_per_file.get(),
        sweep_count: spec.sweep_count,
        sensitivity_points: spec.sensitivity_points.get(),
        runtime_paths: spec.runtime_plan.probe().paths().len(),
        runtime_hold_latent_frames: spec.runtime_plan.hold_latent_frames().get(),
        runtime_path_latent_frames: spec.runtime_plan.path_latent_frames().to_vec(),
        in_domain_audio: spec.in_domain_audio,
        probe_audio: spec.probe_audio,
    }
}

impl From<GeneratedDecodeConditioning> for GeneratedDecodeConditioningReport {
    fn from(conditioning: GeneratedDecodeConditioning) -> Self {
        match conditioning {
            GeneratedDecodeConditioning::LatentOnly => Self::LatentOnly,
            GeneratedDecodeConditioning::FrameEnergyConstant(frame_energy) => {
                GeneratedDecodeConditioningReport::FrameEnergyConstant {
                    channels: frame_energy.channels(),
                    value: frame_energy.value(),
                }
            }
        }
    }
}
