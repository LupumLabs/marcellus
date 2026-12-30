use std::num::NonZeroUsize;
use std::path::PathBuf;

use clap::Args;

#[derive(Debug, Args)]
pub struct SweepArgs {
    /// Experiment config (`.toml` or `.json`). No manifest: the sweep is synthetic.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Trained checkpoint directory (the output of `train`).
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// The `z_global` dimension edited across the sweep (held at zero elsewhere).
    #[arg(long)]
    pub control_dim: usize,
    /// Sweep value at the first step.
    #[arg(long)]
    pub low: f32,
    /// Sweep value at the last step. Must differ from `--low`.
    #[arg(long)]
    pub high: f32,
    /// Ordered sweep steps from low to high. Must be >= 2.
    #[arg(long)]
    pub sweep_steps: NonZeroUsize,
    /// Diffusion sampler steps. Defaults to 16; ignored by the `mlp` baseline.
    #[arg(long)]
    pub steps: Option<NonZeroUsize>,
    /// Seeds averaged per sweep step. Defaults to 4; more averages out sampler noise.
    #[arg(long)]
    pub seed_count: Option<NonZeroUsize>,
    /// First seed of the grid; draws use `base_seed .. base_seed + seed_count`.
    #[arg(long, default_value_t = 0)]
    pub base_seed: u64,
    /// Clip duration in seconds. Defaults to `clip_duration_seconds` from config.
    #[arg(long)]
    pub duration: Option<f32>,
}
