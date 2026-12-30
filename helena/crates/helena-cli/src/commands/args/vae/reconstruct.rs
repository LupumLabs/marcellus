use std::num::NonZeroUsize;
use std::path::PathBuf;

use clap::Args;

use super::backend::VaeDecodeBackend;

#[derive(Debug, Args)]
pub struct VaeReconstructArgs {
    /// Experiment config (`.toml` or `.json`) supplying sample rate and segmentation.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Trained VAE checkpoint directory (the output of `train-vae`).
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Expected VAE recipe hash recorded in the checkpoint sidecar.
    #[arg(long)]
    pub recipe_hash: String,
    /// Dataset manifest. Defaults to `source_data.path` relative to the config
    /// when `--audio` is omitted.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Root used to resolve manifest item paths. Defaults to the manifest's parent.
    #[arg(long)]
    pub root: Option<PathBuf>,
    /// Direct audio file(s) for reconstruction diagnostics. When supplied, no
    /// manifest is loaded.
    #[arg(long, value_name = "FILE")]
    pub audio: Vec<PathBuf>,
    /// Directory for exported original/reconstruction WAV pairs.
    #[arg(short, long)]
    pub out: PathBuf,
    /// Cap assembled waveform windows before selecting exported pairs.
    ///
    /// Omitted values fall back to `--limit` so preview diagnostics stay bounded.
    #[arg(long)]
    pub max_windows: Option<NonZeroUsize>,
    /// Maximum number of reconstruction pairs to export.
    #[arg(long, default_value = "4")]
    pub limit: NonZeroUsize,
    /// Concrete backend used to encode/decode reconstruction windows.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: VaeDecodeBackend,
    /// Maximum same-shaped reconstruction latents per VAE decode call.
    #[arg(long, default_value = "1")]
    pub batch_size: NonZeroUsize,
}
