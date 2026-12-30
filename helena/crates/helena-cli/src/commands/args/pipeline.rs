use std::path::PathBuf;

use clap::Args;

#[derive(Debug, Args)]
pub struct InitArgs {
    /// Project directory to create or populate.
    pub path: PathBuf,
}

#[derive(Debug, Args)]
pub struct IngestArgs {
    /// Experiment config (`.toml` or `.json`).
    #[arg(short, long)]
    pub config: PathBuf,
    /// Dataset manifest. Defaults to `source_data.path` relative to the config.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Root used to resolve manifest item paths. Defaults to the manifest's parent.
    #[arg(long)]
    pub root: Option<PathBuf>,
}

#[derive(Debug, Args)]
pub struct EncodeAudioArgs {
    /// Experiment config (`.toml` or `.json`).
    #[arg(short, long)]
    pub config: PathBuf,
    /// Dataset manifest. Defaults to `source_data.path` relative to the config.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Root used to resolve manifest item paths. Defaults to the manifest's parent.
    #[arg(long)]
    pub root: Option<PathBuf>,
    /// Directory for latent JSON sidecars.
    #[arg(short, long)]
    pub out: PathBuf,
}

#[derive(Debug, Args)]
pub struct FitStatsArgs {
    /// Directory of `.latent.json` sidecars (the output of `encode-audio`).
    #[arg(short, long)]
    pub latents: PathBuf,
    /// Path for the fitted normalization JSON artifact.
    #[arg(short, long)]
    pub out: PathBuf,
    /// Standard-deviation floor for constant dimensions. Defaults to
    /// `LatentNormalization::DEFAULT_EPS`.
    #[arg(long)]
    pub eps: Option<f32>,
}

#[derive(Debug, Args)]
pub struct TrainArgs {
    /// Experiment config (`.toml` or `.json`).
    #[arg(short, long)]
    pub config: PathBuf,
    /// Dataset manifest. Defaults to `source_data.path` relative to the config.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Root used to resolve manifest item paths. Defaults to the manifest's parent.
    #[arg(long)]
    pub root: Option<PathBuf>,
    /// Directory of `.latent.json` target sidecars (the output of `encode-audio`).
    #[arg(short, long)]
    pub latents: PathBuf,
    /// Fitted normalization artifact (the output of `fit-stats`). Required by the
    /// diffusion generators; omitted for the `mlp` baseline.
    #[arg(long)]
    pub normalization: Option<PathBuf>,
    /// Directory for the training checkpoint(s).
    #[arg(short, long)]
    pub out: PathBuf,
    /// Save a checkpoint every N steps. Defaults to `training.max_steps` (a single
    /// final checkpoint).
    #[arg(long)]
    pub checkpoint_every: Option<u64>,
}
