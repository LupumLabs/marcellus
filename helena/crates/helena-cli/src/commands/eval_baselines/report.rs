use std::path::Path;

use helena_infer::EvalBaselinePlan;

use crate::commands::shared::path_string;
use crate::reports::{CodecReport, EvalBaselineOutputReport, EvalBaselinesReport, ManifestReport};

pub(super) struct EvalBaselinesReportSpec<'a> {
    pub(super) project: String,
    pub(super) experiment_name: String,
    pub(super) manifest: ManifestReport,
    pub(super) codec: CodecReport,
    pub(super) plan: &'a EvalBaselinePlan,
    pub(super) random_seed: u64,
    pub(super) output_dir: &'a Path,
    pub(super) config_hash: String,
    pub(super) outputs: Vec<EvalBaselineOutputReport>,
}

pub(super) fn eval_baselines_report(spec: EvalBaselinesReportSpec<'_>) -> EvalBaselinesReport {
    EvalBaselinesReport {
        project: spec.project,
        experiment_name: spec.experiment_name,
        manifest: spec.manifest,
        codec: spec.codec,
        systems: spec
            .plan
            .systems()
            .iter()
            .map(|system| system.as_str().to_owned())
            .collect(),
        random_seed: spec.random_seed,
        output_dir: path_string(spec.output_dir),
        config_hash: spec.config_hash,
        outputs: spec.outputs,
    }
}
