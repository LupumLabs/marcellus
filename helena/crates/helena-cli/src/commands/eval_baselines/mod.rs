use std::io::Write;

use helena::{Error, Result};
use helena_infer::{EvalBaselinePlan, EvalBaselineSystem};

use crate::commands::shared::{ResolvedContext, codec_report, write_json};
use crate::commands::{EvalBaselineSystemArg, EvalBaselinesArgs};
use crate::reports::ManifestReport;

mod inputs;
mod outputs;
mod report;

use inputs::BaselineInputs;
use outputs::write_baseline_outputs;
use report::{EvalBaselinesReportSpec, eval_baselines_report};

/// Emit no-training baseline system outputs for evaluation and human-study setup.
pub(super) fn eval_baselines(args: EvalBaselinesArgs, stdout: &mut impl Write) -> Result<()> {
    let ctx = ResolvedContext::load(&args.config, args.manifest.as_deref(), args.root.as_deref())?;

    if ctx.manifest.items().is_empty() {
        return Err(Error::validation(
            "manifest has no items for baseline generation",
        ));
    }

    let systems = requested_systems(args.system);
    let inputs = BaselineInputs::load(&ctx, &systems)?;
    let needs_nearest = systems.contains(&EvalBaselineSystem::NearestNeighborRetrieval);
    let plan = if needs_nearest {
        EvalBaselinePlan::new_with_source_tensors(
            ctx.manifest.items().len(),
            systems,
            args.random_seed,
            inputs
                .sources()
                .expect("nearest-neighbor loads sources")
                .items(),
        )?
    } else {
        EvalBaselinePlan::new(ctx.manifest.items().len(), systems, args.random_seed)?
    };

    let outputs = write_baseline_outputs(&args.out, &ctx, &plan, &inputs)?;

    let report = eval_baselines_report(EvalBaselinesReportSpec {
        project: ctx.spec.project().to_owned(),
        experiment_name: ctx.spec.experiment_name().to_owned(),
        manifest: ManifestReport::new(&ctx.manifest),
        codec: codec_report(&ctx.codec),
        plan: &plan,
        random_seed: args.random_seed,
        output_dir: &args.out,
        config_hash: ctx.config_fingerprint.to_string(),
        outputs,
    });
    write_json(stdout, &report)
}

fn requested_systems(args: Vec<EvalBaselineSystemArg>) -> Vec<EvalBaselineSystem> {
    if args.is_empty() {
        return vec![
            EvalBaselineSystem::ReconstructionCeiling,
            EvalBaselineSystem::RandomPairing,
            EvalBaselineSystem::RuleBasedSonification,
            EvalBaselineSystem::NearestNeighborRetrieval,
        ];
    }
    args.into_iter().map(Into::into).collect()
}
