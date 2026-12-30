use std::num::NonZeroUsize;

use super::*;

mod fixtures;
mod report;
mod validation;

fn meta_eval_args(judgments: PathBuf, scores: PathBuf) -> MetaEvalArgs {
    MetaEvalArgs {
        judgments,
        scores,
        permutation_resamples: Some(NonZeroUsize::new(128).unwrap()),
        permutation_seed: 7,
        bootstrap_resamples: Some(NonZeroUsize::new(16).unwrap()),
        confidence: Some(0.80),
        bootstrap_seed: 3,
    }
}

fn run_meta_eval_cmd(args: MetaEvalArgs) -> serde_json::Value {
    let mut stdout = Vec::new();
    run(
        Cli {
            command: Command::MetaEval(args),
        },
        &mut stdout,
    )
    .unwrap();
    serde_json::from_slice(&stdout).unwrap()
}
