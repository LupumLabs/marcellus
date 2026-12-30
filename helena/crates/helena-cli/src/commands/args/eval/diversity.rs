use std::num::NonZeroUsize;
use std::path::PathBuf;

use clap::Args;

#[derive(Debug, Args)]
pub struct DiversityArgs {
    /// Experiment config (`.toml` or `.json`).
    #[arg(short, long)]
    pub config: PathBuf,
    /// Dataset manifest. Defaults to `source_data.path` relative to the config.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Root used to resolve manifest item paths. Defaults to the manifest's parent.
    #[arg(long)]
    pub root: Option<PathBuf>,
    /// Trained checkpoint directory (the output of `train`).
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Diffusion sampler steps. Defaults to 16; ignored by the `mlp` baseline.
    #[arg(long)]
    pub steps: Option<NonZeroUsize>,
    /// Draws per condition. Defaults to 4; must be >= 2 for a defined variance.
    #[arg(long)]
    pub seed_count: Option<NonZeroUsize>,
    /// First seed of the grid; draws use `base_seed .. base_seed + seed_count`.
    #[arg(long, default_value_t = 0)]
    pub base_seed: u64,
    /// Clip duration in seconds. Defaults to `clip_duration_seconds` from config.
    #[arg(long)]
    pub duration: Option<f32>,
    /// Bootstrap replicates behind the dispersion confidence interval. Defaults to 1000.
    #[arg(long)]
    pub bootstrap_resamples: Option<NonZeroUsize>,
    /// Confidence level for the reported interval, in (0, 1). Defaults to 0.95.
    #[arg(long)]
    pub confidence: Option<f64>,
    /// Seed for the bootstrap resampling. Fixed by default for a reproducible interval.
    #[arg(long, default_value_t = 0)]
    pub bootstrap_seed: u64,
}
