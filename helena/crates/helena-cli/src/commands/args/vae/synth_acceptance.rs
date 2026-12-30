use std::num::NonZeroUsize;
use std::path::PathBuf;

use clap::Args;

use super::backend::VaeDecodeBackend;

#[derive(Debug, Args)]
pub struct SynthAcceptanceArgs {
    /// Trained VAE checkpoint directory (the output of `train-vae`).
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Expected VAE recipe hash recorded in the checkpoint sidecar.
    #[arg(long)]
    pub recipe_hash: String,
    /// Synth acceptance config (`.toml` or `.json`).
    #[arg(long)]
    pub acceptance_config: PathBuf,
    /// Optional directory for decoded runtime-probe WAV previews.
    #[arg(long)]
    pub preview_out: Option<PathBuf>,
    /// Concrete backend used to encode/decode acceptance diagnostics.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: VaeDecodeBackend,
    /// Maximum same-shaped latents per non-timed VAE decode call.
    #[arg(long, default_value = "1")]
    pub batch_size: NonZeroUsize,
}
