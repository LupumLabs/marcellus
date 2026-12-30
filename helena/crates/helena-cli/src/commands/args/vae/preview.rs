use std::num::NonZeroUsize;
use std::path::PathBuf;

use clap::{Args, ValueEnum};

use super::backend::VaeDecodeBackend;

#[derive(Debug, Args)]
pub struct VaePreviewArgs {
    /// Trained VAE checkpoint directory (the output of `train-vae`).
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Expected VAE recipe hash recorded in the checkpoint sidecar.
    #[arg(long)]
    pub recipe_hash: String,
    /// Active-rank artifact produced by `helena active-rank`.
    #[arg(long)]
    pub active_rank: PathBuf,
    /// Directory for exported preview WAVs.
    #[arg(short, long)]
    pub out: PathBuf,
    /// Requested preview duration in seconds.
    #[arg(long, default_value_t = 5.0)]
    pub duration_seconds: f64,
    /// Preview control path to render.
    #[arg(long, value_enum, default_value = "center")]
    pub path: VaePreviewPath,
    /// Control axis for axis-based preview paths. Defaults to 0 when needed.
    #[arg(long)]
    pub axis: Option<usize>,
    /// Control displacement in active-rank standard-deviation units.
    #[arg(long, default_value_t = 1.0)]
    pub amplitude: f32,
    /// Refuse previews that would decode more latent frames than this cap.
    #[arg(long)]
    pub max_latent_frames: Option<NonZeroUsize>,
    /// Concrete backend used to decode preview latents.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: VaeDecodeBackend,
    /// Maximum same-shaped preview latents per VAE decode call.
    #[arg(long, default_value = "1")]
    pub batch_size: NonZeroUsize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
#[value(rename_all = "kebab-case")]
pub enum VaePreviewPath {
    /// Hold the active-rank center for the full preview.
    Center,
    /// Sweep one active axis from `-amplitude` to `+amplitude`.
    SweepAxis,
    /// Sweep one active axis from `-amplitude` to `+amplitude` and back.
    LoopAxis,
}
