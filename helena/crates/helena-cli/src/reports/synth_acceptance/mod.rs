use helena_infer::{LatentControlSurface, SynthAcceptanceReport};
use helena_model::VaeCheckpointMeta;
use serde::Serialize;

mod diagnostics;
mod inputs;
mod policy;

pub(crate) use diagnostics::{
    ActiveLatentReport, ControlSweepDiagnosticReport, LocalSensitivityReport, OodKlReport,
    RuntimePerformanceReport,
};
pub(crate) use inputs::{
    AudioFileReport, GeneratedDecodeConditioningReport, SynthAcceptanceInputReport,
};
pub(crate) use policy::SynthAcceptancePolicyReport;

#[derive(Debug, Serialize)]
pub(crate) struct SynthAcceptanceCliReport {
    pub checkpoint: String,
    pub recipe_hash: String,
    pub acceptance_config: String,
    pub acceptance_config_hash: String,
    pub active_rank: String,
    pub descriptor: String,
    pub checkpoint_run_id: String,
    pub checkpoint_step: u64,
    pub sample_rate: u32,
    pub channels: usize,
    pub backend: String,
    pub batch_size: usize,
    pub latent_dim: usize,
    pub control_dim: usize,
    pub inputs: SynthAcceptanceInputReport,
    pub active: ActiveLatentReport,
    pub sweeps: Vec<ControlSweepDiagnosticReport>,
    pub ood_kl: OodKlReport,
    pub sensitivity: LocalSensitivityReport,
    pub runtime: RuntimePerformanceReport,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub preview_wavs: Vec<String>,
    pub policy: Option<SynthAcceptancePolicyReport>,
}

pub(crate) struct SynthAcceptanceReportContext<'a> {
    pub checkpoint: String,
    pub recipe_hash: String,
    pub acceptance_config: String,
    pub acceptance_config_hash: String,
    pub active_rank: String,
    pub descriptor: String,
    pub backend: String,
    pub batch_size: usize,
    pub meta: &'a VaeCheckpointMeta,
    pub surface: &'a LatentControlSurface,
}

impl SynthAcceptanceCliReport {
    pub(crate) fn new(
        context: SynthAcceptanceReportContext<'_>,
        inputs: SynthAcceptanceInputReport,
        report: &SynthAcceptanceReport,
        preview_wavs: Vec<String>,
        policy: Option<SynthAcceptancePolicyReport>,
    ) -> Self {
        Self {
            checkpoint: context.checkpoint,
            recipe_hash: context.recipe_hash,
            acceptance_config: context.acceptance_config,
            acceptance_config_hash: context.acceptance_config_hash,
            active_rank: context.active_rank,
            descriptor: context.descriptor,
            checkpoint_run_id: context.meta.provenance.run_id.clone(),
            checkpoint_step: context.meta.provenance.step,
            sample_rate: context.meta.config.synth.sample_rate,
            channels: context.meta.config.synth.channels,
            backend: context.backend,
            batch_size: context.batch_size,
            latent_dim: context.surface.latent_dim(),
            control_dim: context.surface.control_dim(),
            inputs,
            active: ActiveLatentReport::from(report.active()),
            sweeps: report
                .sweeps()
                .iter()
                .map(ControlSweepDiagnosticReport::from)
                .collect(),
            ood_kl: OodKlReport::from(report.ood_kl()),
            sensitivity: LocalSensitivityReport::from(report.sensitivity_ref()),
            runtime: RuntimePerformanceReport::from(report.runtime()),
            preview_wavs,
            policy,
        }
    }
}
