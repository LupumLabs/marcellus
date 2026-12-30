use std::num::NonZeroUsize;
use std::path::PathBuf;

use clap::Args;

use super::VaeDecodeBackend;

/// Evaluate residual-only ownership in a trained residual-split VAE.
#[derive(Debug, Args)]
pub struct EvaluateVaeResidualSplitArgs {
    /// Experiment config supplying sample rate and waveform segmentation.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Trained residual-split VAE checkpoint directory.
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Expected recipe hash recorded in the checkpoint sidecar.
    #[arg(long)]
    pub recipe_hash: String,
    /// Dataset manifest. Defaults to `source_data.path` relative to the config
    /// when `--audio` is omitted.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Root used to resolve manifest item paths. Defaults to the manifest's parent.
    #[arg(long)]
    pub root: Option<PathBuf>,
    /// Direct audio file(s) for checkpoint-control evaluation.
    #[arg(long, value_name = "FILE")]
    pub audio: Vec<PathBuf>,
    /// Maximum waveform windows evaluated. Must be at least two.
    #[arg(long)]
    pub max_windows: NonZeroUsize,
    /// Concrete backend used to encode and decode evaluation windows.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: VaeDecodeBackend,
    /// Maximum same-shaped windows per device pass.
    #[arg(long, default_value = "16")]
    pub batch_size: NonZeroUsize,
}
