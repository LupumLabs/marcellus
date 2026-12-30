use std::num::{NonZeroU64, NonZeroUsize};
use std::path::PathBuf;

use clap::{Args, ValueEnum};

#[derive(Debug, Args)]
pub struct TrainVaeArgs {
    /// Experiment config (`.toml` or `.json`) supplying project, sample rate,
    /// segmentation, optimizer, max steps, and seed.
    #[arg(short, long)]
    pub config: PathBuf,
    /// VAE architecture and loss config (`.toml` or `.json`).
    #[arg(long)]
    pub vae_config: PathBuf,
    /// Dataset manifest. Defaults to `source_data.path` relative to the config
    /// when `--audio` is omitted.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Root used to resolve manifest item paths. Defaults to the manifest's parent.
    #[arg(long)]
    pub root: Option<PathBuf>,
    /// Direct audio file(s) for self-supervised training. When supplied, no
    /// manifest is loaded.
    #[arg(long, value_name = "FILE")]
    pub audio: Vec<PathBuf>,
    /// Directory for the VAE checkpoint(s).
    #[arg(short, long)]
    pub out: PathBuf,
    /// Save a checkpoint every N steps. Defaults to `training.max_steps` (a single
    /// final checkpoint).
    #[arg(long)]
    pub checkpoint_every: Option<u64>,
    /// Concrete Burn backend for VAE training.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: TrainVaeBackend,
    /// Cap the assembled waveform windows for smoke runs.
    #[arg(long)]
    pub max_windows: Option<NonZeroUsize>,
    /// Record precise optimizer-step timing after this many warmup steps.
    #[arg(long)]
    pub timing_warmup_steps: Option<NonZeroU64>,
    /// Existing VAE checkpoint directory to continue from.
    #[arg(long)]
    pub resume_from: Option<PathBuf>,
    /// Recipe hash recorded in the checkpoint supplied to `--resume-from`.
    #[arg(long)]
    pub resume_recipe_hash: Option<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
#[value(rename_all = "kebab-case")]
pub enum TrainVaeBackend {
    /// Reverse-mode autodiff over the CPU ndarray backend.
    Cpu,
    /// Reverse-mode autodiff over Burn's WGPU backend.
    Wgpu,
}

impl From<TrainVaeBackend> for helena_train::VaeTrainingBackend {
    fn from(backend: TrainVaeBackend) -> Self {
        match backend {
            TrainVaeBackend::Cpu => Self::Cpu,
            TrainVaeBackend::Wgpu => Self::Wgpu,
        }
    }
}
