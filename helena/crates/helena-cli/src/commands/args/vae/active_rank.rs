use std::num::NonZeroUsize;
use std::path::PathBuf;

use clap::{Args, ValueEnum};

#[derive(Debug, Args)]
pub struct ActiveRankArgs {
    /// Experiment config (`.toml` or `.json`) supplying sample rate, segmentation,
    /// source-data kind, and default manifest path.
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
    /// Direct audio file(s) for post-hoc active-rank analysis. When supplied, no
    /// manifest is loaded.
    #[arg(long, value_name = "FILE")]
    pub audio: Vec<PathBuf>,
    /// Active-rank artifact path consumed by `synth-acceptance`.
    #[arg(short, long)]
    pub out: PathBuf,
    /// Cumulative explained-variance target. Defaults to 0.99.
    #[arg(long)]
    pub energy_fraction: Option<f64>,
    /// Cap the assembled waveform windows for bounded analysis runs.
    #[arg(long)]
    pub max_windows: Option<NonZeroUsize>,
    /// Concrete backend used to encode waveform windows for diagnostics.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: ActiveRankBackend,
    /// Maximum same-shaped waveform windows per VAE encode call.
    #[arg(long, default_value = "1")]
    pub batch_size: NonZeroUsize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
#[value(rename_all = "kebab-case")]
pub enum ActiveRankBackend {
    /// Plain CPU ndarray tensors.
    Cpu,
    /// Burn's WGPU backend.
    Wgpu,
}

impl ActiveRankBackend {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Cpu => "cpu",
            Self::Wgpu => "wgpu",
        }
    }
}

impl From<ActiveRankBackend> for helena_train::VaeInferenceBackend {
    fn from(backend: ActiveRankBackend) -> Self {
        match backend {
            ActiveRankBackend::Cpu => Self::Cpu,
            ActiveRankBackend::Wgpu => Self::Wgpu,
        }
    }
}
