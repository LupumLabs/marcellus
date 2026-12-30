use std::io::Write;
use std::num::NonZeroUsize;

use helena::Result;
use helena::eval::{
    PairedPermutationTest, rank_agreement_intervals, soft_pairwise_accuracy_interval,
};

use crate::commands::MetaEvalArgs;
use crate::commands::judgment_input::{load_judgments, load_metric_scores};
use crate::commands::shared::{resolve_bootstrap, write_json};

mod report;

use report::{MetaEvalReportSpec, meta_eval_report};

const DEFAULT_PERMUTATION_RESAMPLES: usize = 4096;

pub(super) fn meta_eval(args: MetaEvalArgs, stdout: &mut impl Write) -> Result<()> {
    let judgments = load_judgments(&args.judgments)?;
    let scores = load_metric_scores(&args.scores, &judgments)?;
    let permutation_resamples = args.permutation_resamples.unwrap_or_else(|| {
        NonZeroUsize::new(DEFAULT_PERMUTATION_RESAMPLES).expect("DEFAULT_PERMUTATION_RESAMPLES > 0")
    });
    let permutation = PairedPermutationTest::new(permutation_resamples, args.permutation_seed);
    let (bootstrap, bootstrap_report) = resolve_bootstrap(
        args.bootstrap_resamples,
        args.confidence,
        args.bootstrap_seed,
    )?;

    let rank_agreement =
        rank_agreement_intervals(&judgments.judgments, &scores.scores, &bootstrap)?;
    let spa = soft_pairwise_accuracy_interval(
        judgments.system_count(),
        &judgments.judgments,
        &scores.scores,
        &permutation,
        &bootstrap,
    )?;

    let items = judgments.items.len();
    let raters = judgments.raters.len();
    let judgment_count = judgments.judgments.len();
    let score_count = scores.score_count;

    let report = meta_eval_report(MetaEvalReportSpec {
        judgments_path: &args.judgments,
        scores_path: &args.scores,
        metric: scores.metric,
        higher_is_better: scores.higher_is_better,
        systems: judgments.systems,
        items,
        raters,
        judgment_count,
        score_count,
        rank_agreement: &rank_agreement,
        soft_pairwise_accuracy: &spa,
        permutation_resamples,
        permutation_seed: args.permutation_seed,
        bootstrap: bootstrap_report,
    });
    write_json(stdout, &report)
}
