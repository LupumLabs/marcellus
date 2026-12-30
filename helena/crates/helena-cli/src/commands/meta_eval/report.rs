use std::num::NonZeroUsize;
use std::path::Path;

use helena::eval::{RankAgreementIntervals, SoftPairwiseAccuracyInterval};

use crate::commands::shared::path_string;
use crate::reports::{
    BootstrapReport, MetaEvalReport, PairedPermutationReport, RankAgreementIntervalReport,
    SoftPairwiseAccuracyIntervalReport,
};

pub(super) struct MetaEvalReportSpec<'a> {
    pub(super) judgments_path: &'a Path,
    pub(super) scores_path: &'a Path,
    pub(super) metric: Option<String>,
    pub(super) higher_is_better: bool,
    pub(super) systems: Vec<String>,
    pub(super) items: usize,
    pub(super) raters: usize,
    pub(super) judgment_count: usize,
    pub(super) score_count: usize,
    pub(super) rank_agreement: &'a RankAgreementIntervals,
    pub(super) soft_pairwise_accuracy: &'a SoftPairwiseAccuracyInterval,
    pub(super) permutation_resamples: NonZeroUsize,
    pub(super) permutation_seed: u64,
    pub(super) bootstrap: BootstrapReport,
}

pub(super) fn meta_eval_report(spec: MetaEvalReportSpec<'_>) -> MetaEvalReport {
    MetaEvalReport {
        judgments: path_string(spec.judgments_path),
        scores: path_string(spec.scores_path),
        metric: spec.metric,
        higher_is_better: spec.higher_is_better,
        systems: spec.systems,
        items: spec.items,
        raters: spec.raters,
        judgment_count: spec.judgment_count,
        score_count: spec.score_count,
        rank_agreement: RankAgreementIntervalReport::from(spec.rank_agreement),
        soft_pairwise_accuracy: SoftPairwiseAccuracyIntervalReport::from(
            spec.soft_pairwise_accuracy,
        ),
        permutation: PairedPermutationReport {
            resamples: spec.permutation_resamples.get(),
            seed: spec.permutation_seed,
        },
        bootstrap: spec.bootstrap,
    }
}
