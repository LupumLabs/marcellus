use std::path::Path;

use helena::ClipDuration;

use crate::commands::shared::path_string;
use crate::reports::{GenerateReport, GeneratedFileReport, SeedPolicyReport};

use super::controls::{GenerateControls, guidance_label};

pub(super) struct GenerateReportSpec<'a> {
    pub(super) project: String,
    pub(super) experiment_name: String,
    pub(super) generator_kind: &'a str,
    pub(super) latent_dim: usize,
    pub(super) cond_dim: usize,
    pub(super) latent_hz: f32,
    pub(super) controls: GenerateControls,
    pub(super) duration: ClipDuration,
    pub(super) checkpoint: String,
    pub(super) output_dir: &'a Path,
    pub(super) config_hash: String,
    pub(super) outputs: Vec<GeneratedFileReport>,
}

pub(super) fn generate_report(spec: GenerateReportSpec<'_>) -> GenerateReport {
    let guidance_schedule = spec.controls.guidance_schedule();
    let items = spec.outputs.len();

    GenerateReport {
        project: spec.project,
        experiment_name: spec.experiment_name,
        generator_kind: spec.generator_kind.to_owned(),
        latent_dim: spec.latent_dim,
        cond_dim: spec.cond_dim,
        latent_hz: spec.latent_hz,
        steps: spec.controls.steps().get(),
        guidance_scale: spec.controls.guidance_scale().get(),
        guidance_schedule: guidance_label(&guidance_schedule),
        seed_policy: SeedPolicyReport::from(spec.controls.seed_policy()),
        duration_seconds: spec.duration.seconds(),
        items,
        checkpoint: spec.checkpoint,
        output_dir: path_string(spec.output_dir),
        config_hash: spec.config_hash,
        outputs: spec.outputs,
    }
}
