use std::num::NonZeroUsize;
use std::path::PathBuf;

use clap::Args;

#[derive(Debug, Args)]
pub struct PreserveArgs {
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
    /// The `z_global` dimension whose per-item values are correlated against the
    /// generated latent's mean (the source attribute for the correlation read).
    #[arg(long)]
    pub control_dim: usize,
    /// Neighborhood size `k` for the conditioning-vs-latent overlap. Defaults to
    /// `min(5, items - 1)`; must be `< items`.
    #[arg(long)]
    pub neighbors: Option<NonZeroUsize>,
    /// Diffusion sampler steps. Defaults to 16; ignored by the `mlp` baseline.
    #[arg(long)]
    pub steps: Option<NonZeroUsize>,
    /// Generation seed shared by every item, so only the conditioning varies across
    /// the scored latents. Fixed by default for a reproducible measurement.
    #[arg(long, default_value_t = 0)]
    pub seed: u64,
    /// Clip duration in seconds. Defaults to `clip_duration_seconds` from config.
    #[arg(long)]
    pub duration: Option<f32>,
}
