use std::num::NonZeroUsize;
use std::path::PathBuf;

use clap::Args;

#[derive(Debug, Args)]
pub struct JudgeArgs {
    /// Pairwise human judgments (`.toml` or `.json`).
    #[arg(long)]
    pub judgments: PathBuf,
}

#[derive(Debug, Args)]
pub struct MetaEvalArgs {
    /// Pairwise human judgments (`.toml` or `.json`).
    #[arg(long)]
    pub judgments: PathBuf,
    /// Automated metric scores over the same item/system outputs (`.toml` or `.json`).
    #[arg(long)]
    pub scores: PathBuf,
    /// Paired sign-flip draws per system pair. Defaults to 4096.
    #[arg(long)]
    pub permutation_resamples: Option<NonZeroUsize>,
    /// Seed for paired sign-flip draws. Fixed by default for reproducible p-values.
    #[arg(long, default_value_t = 0)]
    pub permutation_seed: u64,
    /// Bootstrap replicates behind the rank-agreement and SPA intervals. Defaults to 1000.
    #[arg(long)]
    pub bootstrap_resamples: Option<NonZeroUsize>,
    /// Confidence level for the reported intervals, in (0, 1). Defaults to 0.95.
    #[arg(long)]
    pub confidence: Option<f64>,
    /// Seed for the bootstrap resampling. Fixed by default for reproducible intervals.
    #[arg(long, default_value_t = 0)]
    pub bootstrap_seed: u64,
}
