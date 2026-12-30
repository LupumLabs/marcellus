use std::num::{NonZeroU64, NonZeroUsize};
use std::path::PathBuf;

use clap::{Args, ValueEnum};

#[derive(Debug, Args)]
pub struct WaveformOverfitArgs {
    /// Experiment config (`.toml` or `.json`) supplying project, sample rate,
    /// segmentation, optimizer, max steps, and seed.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Dataset manifest. Defaults to `source_data.path` relative to the config
    /// when `--audio` is omitted.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Root used to resolve manifest item paths. Defaults to the manifest's parent.
    #[arg(long)]
    pub root: Option<PathBuf>,
    /// Direct audio file(s) for self-supervised overfit training. When supplied,
    /// no manifest is loaded.
    #[arg(long, value_name = "FILE")]
    pub audio: Vec<PathBuf>,
    /// Directory for `target.wav`, `reconstruction.wav`, and script-side reports.
    #[arg(short, long)]
    pub out: PathBuf,
    /// Cap assembled waveform windows before concatenating them into the target.
    #[arg(long)]
    pub max_windows: Option<NonZeroUsize>,
    /// Render this many selected windows after `--max-windows` as held-out evaluation.
    #[arg(long)]
    pub heldout_windows: Option<NonZeroUsize>,
    /// Train on this many sampled target frames per step instead of the full target.
    #[arg(long)]
    pub train_frames_per_step: Option<NonZeroUsize>,
    /// Scale waveform-overfit train and held-out targets so the training target
    /// has this RMS before optimization.
    #[arg(long)]
    pub normalize_target_rms: Option<f32>,
    /// Concrete Burn backend for direct waveform training.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: WaveformOverfitBackend,
    /// Hidden width of the coordinate MLP.
    #[arg(long, default_value_t = 256)]
    pub hidden_dim: usize,
    /// Hidden ReLU layers in the coordinate MLP.
    #[arg(long, default_value_t = 3)]
    pub hidden_layers: usize,
    /// Coordinate features supplied to the waveform MLP.
    #[arg(long, value_enum, default_value = "global")]
    pub coordinate_mode: WaveformOverfitCoordinateMode,
    /// Sin/cos Fourier coordinate bands for the primary coordinate.
    #[arg(long, default_value_t = 64)]
    pub fourier_bands: usize,
    /// Global sin/cos bands appended in `local-global` coordinate mode.
    #[arg(long, default_value_t = 16)]
    pub global_fourier_bands: usize,
    /// Enable the auto-decoder probe with this learned latent width per selected window.
    #[arg(long)]
    pub auto_decoder_latent_dim: Option<NonZeroUsize>,
    /// Standard deviation for deterministic auto-decoder latent initialization.
    #[arg(long, default_value_t = 0.01)]
    pub auto_decoder_latent_init_scale: f32,
    /// Optimization steps for each held-out latent-only fit. Defaults to training.max_steps.
    #[arg(long)]
    pub heldout_latent_fit_steps: Option<NonZeroU64>,
    /// Optimization steps for an optional train-window latent-only refit audit.
    #[arg(long)]
    pub train_latent_fit_steps: Option<NonZeroU64>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
#[value(rename_all = "kebab-case")]
pub enum WaveformOverfitBackend {
    /// Reverse-mode autodiff over the CPU ndarray backend.
    Cpu,
    /// Reverse-mode autodiff over Burn's WGPU backend.
    Wgpu,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
#[value(rename_all = "kebab-case")]
pub enum WaveformOverfitCoordinateMode {
    /// One normalized coordinate across the full concatenated training target.
    Global,
    /// One window-relative coordinate repeated per window, with no timeline axis.
    ///
    /// Only valid with the auto-decoder: every window shares the same coordinate
    /// grid, so the per-window latent is the sole signal that distinguishes windows.
    Local,
    /// Local window coordinates plus slower coordinates on the stitched source timeline.
    LocalGlobal,
}

impl From<WaveformOverfitBackend> for helena_train::WaveformTrainingBackend {
    fn from(backend: WaveformOverfitBackend) -> Self {
        match backend {
            WaveformOverfitBackend::Cpu => Self::Cpu,
            WaveformOverfitBackend::Wgpu => Self::Wgpu,
        }
    }
}
