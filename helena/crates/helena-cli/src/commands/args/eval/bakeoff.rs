use std::num::NonZeroUsize;
use std::path::PathBuf;

use clap::Args;

#[derive(Debug, Args)]
pub struct BakeoffArgs {
    /// Experiment config (`.toml` or `.json`).
    #[arg(short, long)]
    pub config: PathBuf,
    /// Dataset manifest. Defaults to `source_data.path` relative to the config.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Root used to resolve manifest item paths. Defaults to the manifest's parent.
    #[arg(long)]
    pub root: Option<PathBuf>,
    /// Trained diffusion checkpoint directory (the output of `train`). The `mlp`
    /// baseline is rejected: it has no SNR-indexed denoiser to drive.
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Equal-width signal-variance bins of the per-SNR loss curve. Defaults to 8.
    #[arg(long)]
    pub bins: Option<NonZeroUsize>,
    /// Signal-variance sweep points spanning `[0, 1]` for the per-SNR arm. Defaults
    /// to 16; must be >= 2 to span the range.
    #[arg(long)]
    pub gamma_steps: Option<NonZeroUsize>,
    /// Seed for the per-SNR Gaussian noise stream. Fixed by default for a
    /// reproducible curve.
    #[arg(long, default_value_t = 0)]
    pub snr_seed: u64,
    /// Few-step seeds drawn per condition. Defaults to 4.
    #[arg(long)]
    pub seed_count: Option<NonZeroUsize>,
    /// First seed of the few-step grid; draws use `base_seed .. base_seed + seed_count`.
    #[arg(long, default_value_t = 0)]
    pub base_seed: u64,
    /// Candidate few-step budgets, each strictly less than `--reference-steps`.
    /// Repeatable; defaults to 4, 8, 16.
    #[arg(long)]
    pub steps: Vec<NonZeroUsize>,
    /// The converged many-step reference budget the gaps are measured against.
    /// Defaults to 64.
    #[arg(long)]
    pub reference_steps: Option<NonZeroUsize>,
    /// Clip duration in seconds for the few-step arm. Defaults to
    /// `clip_duration_seconds` from config.
    #[arg(long)]
    pub duration: Option<f32>,
    /// Bootstrap replicates behind each reported confidence interval. Defaults to 1000.
    #[arg(long)]
    pub bootstrap_resamples: Option<NonZeroUsize>,
    /// Confidence level for the reported intervals, in (0, 1). Defaults to 0.95.
    #[arg(long)]
    pub confidence: Option<f64>,
    /// Seed for the bootstrap resampling. Fixed by default for a reproducible interval.
    #[arg(long, default_value_t = 0)]
    pub bootstrap_seed: u64,
}
