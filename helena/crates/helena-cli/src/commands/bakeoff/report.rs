use helena_train::{BakeoffOutcome, BuiltinGenerator};

use crate::commands::BakeoffArgs;
use crate::commands::shared::{ResolvedContext, path_string};
use crate::reports::{BakeoffReport, BootstrapReport, PerSnrCurveReport, StepGapReport};

use super::controls::BakeoffControls;
use super::targets::BakeoffTargets;

pub(super) struct BakeoffReportInputs<'a> {
    pub(super) args: &'a BakeoffArgs,
    pub(super) ctx: &'a ResolvedContext,
    pub(super) recipe: &'a BuiltinGenerator,
    pub(super) controls: BakeoffControls,
    pub(super) targets: &'a BakeoffTargets,
    pub(super) outcome: BakeoffOutcome,
    pub(super) latent_dim: usize,
    pub(super) cond_dim: usize,
    pub(super) latent_hz: f32,
    pub(super) duration_seconds: f32,
    pub(super) bootstrap: BootstrapReport,
}

pub(super) fn build_bakeoff_report(inputs: BakeoffReportInputs<'_>) -> BakeoffReport {
    BakeoffReport {
        project: inputs.ctx.spec.project().to_owned(),
        experiment_name: inputs.ctx.spec.experiment_name().to_owned(),
        generator_kind: inputs.recipe.kind().to_owned(),
        latent_dim: inputs.latent_dim,
        cond_dim: inputs.cond_dim,
        latent_hz: inputs.latent_hz,
        duration_seconds: inputs.duration_seconds,
        items: inputs.targets.conditions.len(),
        per_snr_targets: inputs.targets.item_batches.iter().map(Vec::len).sum(),
        checkpoint: path_string(&inputs.args.checkpoint),
        config_hash: inputs.ctx.config_fingerprint.to_string(),
        per_snr: PerSnrCurveReport::new(
            &inputs.outcome.per_snr,
            &inputs.outcome.per_snr_intervals,
            inputs.args.snr_seed,
            inputs.controls.gammas,
        ),
        few_step: StepGapReport::new(
            &inputs.outcome.few_step,
            &inputs.outcome.few_step_intervals,
            inputs.controls.seeds.values().collect(),
        ),
        bootstrap: inputs.bootstrap,
    }
}
