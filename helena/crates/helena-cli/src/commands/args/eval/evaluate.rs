use std::num::NonZeroUsize;
use std::path::PathBuf;

use clap::Args;

#[derive(Debug, Args)]
pub struct EvaluateArgs {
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
    /// Generation seed for reproducible scoring. Omit for a fresh stochastic draw.
    #[arg(long)]
    pub seed: Option<u64>,
    /// Clip duration in seconds. Defaults to `clip_duration_seconds` from config.
    #[arg(long)]
    pub duration: Option<f32>,
    /// Noise-floor analysis window in frames. Defaults to 1024; clamped to the
    /// generated clip length when shorter.
    #[arg(long)]
    pub noise_window: Option<NonZeroUsize>,
    /// Bootstrap replicates behind each spectral confidence interval. Defaults to 1000.
    #[arg(long)]
    pub bootstrap_resamples: Option<NonZeroUsize>,
    /// Confidence level for the reported intervals, in (0, 1). Defaults to 0.95.
    #[arg(long)]
    pub confidence: Option<f64>,
    /// Seed for the bootstrap resampling. Fixed by default for a reproducible interval.
    #[arg(long, default_value_t = 0)]
    pub bootstrap_seed: u64,
}
