use std::num::{NonZeroU64, NonZeroUsize};
use std::path::PathBuf;

use super::{TrainVaeBackend, VaeDecodeBackend};
use clap::{Args, ValueEnum};

mod evaluate;
mod macro_prior;

pub use evaluate::{
    EvaluateHaarDetailAdapterArgs, EvaluateHaarDetailAdapterTrainingCodesArgs,
    EvaluateHaarDetailProbeArgs, EvaluateHaarMacroAttentionArgs, EvaluateHaarMacroPriorArgs,
    EvaluateResidualProbeArgs, HaarDetailDonorArrayMode, HaarMacroPriorEvaluationPopulation,
};
pub use macro_prior::HaarMacroPriorLearningContract;

/// Train an independently owned residual decoder against one frozen VAE.
#[derive(Debug, Args)]
pub struct TrainResidualProbeArgs {
    /// Experiment config supplying audio, segmentation, optimizer, horizon, and seed.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Residual decoder and reconstruction-objective config (`.toml` or `.json`).
    #[arg(long)]
    pub probe_config: PathBuf,
    /// Exact trained VAE checkpoint used to freeze posterior means and carrier renders.
    #[arg(long)]
    pub source_checkpoint: PathBuf,
    /// Expected recipe hash recorded by the source VAE checkpoint.
    #[arg(long)]
    pub source_recipe_hash: String,
    /// Dataset manifest. Defaults to `source_data.path` relative to the config
    /// when `--audio` is omitted.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Root used to resolve manifest item paths. Defaults to the manifest's parent.
    #[arg(long)]
    pub root: Option<PathBuf>,
    /// Direct audio file(s) for the frozen probe corpus. When supplied, no manifest is loaded.
    #[arg(long, value_name = "FILE")]
    pub audio: Vec<PathBuf>,
    /// Directory for residual-probe checkpoints.
    #[arg(short, long)]
    pub out: PathBuf,
    /// Save a checkpoint every N steps. Defaults to the configured training horizon.
    #[arg(long)]
    pub checkpoint_every: Option<NonZeroU64>,
    /// Concrete Burn backend used for corpus freezing and probe training.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: TrainVaeBackend,
    /// Maximum equal-shaped windows per WGPU corpus-freeze pass. Defaults to 16.
    /// Rejected with the CPU backend, which freezes windows through Rayon.
    #[arg(long)]
    pub freeze_batch_size: Option<NonZeroUsize>,
    /// Maximum waveform windows materialized into the frozen in-memory corpus.
    #[arg(long)]
    pub max_windows: NonZeroUsize,
}

/// Loss contract for one Haar detail probe run.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
pub(crate) enum HaarDetailProbeObjective {
    /// Mean normalized band L1 plus residual waveform L1.
    #[default]
    NormalizedL1,
    /// Add low-hop magnitude spectral pressure.
    TransientSpectralV1,
}

impl From<HaarDetailProbeObjective> for helena_model::HaarDetailProbeObjectiveProfile {
    fn from(value: HaarDetailProbeObjective) -> Self {
        match value {
            HaarDetailProbeObjective::NormalizedL1 => Self::NormalizedL1,
            HaarDetailProbeObjective::TransientSpectralV1 => Self::TransientSpectralV1,
        }
    }
}

/// Versioned code topology for one Haar detail probe run.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
pub(crate) enum HaarDetailProbeTopology {
    /// Preserve the historical four-to-two per-band bottleneck.
    #[default]
    TwoChannelV1,
    /// Emit four code coordinates for each four-coefficient band block.
    FourChannelV1,
}

impl From<HaarDetailProbeTopology> for helena_model::HaarDetailProbeConfig {
    fn from(value: HaarDetailProbeTopology) -> Self {
        match value {
            HaarDetailProbeTopology::TwoChannelV1 => Self::two_channel_v1(),
            HaarDetailProbeTopology::FourChannelV1 => Self::four_channel_v1(),
        }
    }
}

/// Train one versioned band-owned Haar detail probe on its immutable split.
#[derive(Debug, Args)]
pub struct TrainHaarDetailProbeArgs {
    /// Experiment config supplying segmentation, optimizer, horizon, and seed.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Exact trained VAE checkpoint used to render the accepted carrier.
    #[arg(long)]
    pub source_checkpoint: PathBuf,
    /// Expected recipe hash recorded by the source VAE checkpoint.
    #[arg(long)]
    pub source_recipe_hash: String,
    /// Authenticated frame-range split shared by training and evaluation.
    #[arg(long)]
    pub split: PathBuf,
    /// Audio, exactly `000000.flac` through `000002.flac` in that order.
    #[arg(long, value_name = "FILE", num_args = 3)]
    pub audio: Vec<PathBuf>,
    /// Directory for Haar detail probe checkpoints.
    #[arg(short, long)]
    pub out: PathBuf,
    /// Save a checkpoint every N steps. Defaults to the configured horizon.
    #[arg(long)]
    pub checkpoint_every: Option<NonZeroU64>,
    /// Concrete Burn backend used for corpus freezing and probe training.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: TrainVaeBackend,
    /// Maximum equal-shaped windows per WGPU corpus-freeze pass.
    #[arg(long)]
    pub freeze_batch_size: Option<NonZeroUsize>,
    /// Maximum training windows materialized across eligible regions.
    #[arg(long)]
    pub max_windows: NonZeroUsize,
    /// Versioned per-band code topology recorded in the recipe and checkpoint.
    #[arg(long, value_enum, default_value = "two-channel-v1")]
    pub(crate) topology: HaarDetailProbeTopology,
    /// Immutable loss contract recorded in the recipe and checkpoint.
    #[arg(long, value_enum, default_value = "normalized-l1")]
    pub(crate) objective: HaarDetailProbeObjective,
}

/// Train the source-bound macro-attention sidecar on coherent long excerpts.
#[derive(Debug, Args)]
pub struct TrainHaarMacroAttentionArgs {
    /// Experiment config supplying the fixed excerpt layout, optimizer, horizon, and seed.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Exact accepted carrier VAE checkpoint embedded in the Haar teacher.
    #[arg(long)]
    pub source_checkpoint: PathBuf,
    /// Expected recipe hash recorded by the source VAE checkpoint.
    #[arg(long)]
    pub source_recipe_hash: String,
    /// Exact accepted four-channel Haar teacher checkpoint.
    #[arg(long)]
    pub teacher_checkpoint: PathBuf,
    /// Expected recipe hash recorded by the Haar teacher checkpoint.
    #[arg(long)]
    pub teacher_recipe_hash: String,
    /// Authenticated long-excerpt split shared by training and evaluation.
    #[arg(long)]
    pub split: PathBuf,
    /// Audio, exactly `000000.flac` through `000002.flac` in that order.
    #[arg(long, value_name = "FILE", num_args = 3)]
    pub audio: Vec<PathBuf>,
    /// Directory for macro-attention checkpoints.
    #[arg(short, long)]
    pub out: PathBuf,
    /// Save a checkpoint every N steps. Defaults to the configured horizon.
    #[arg(long)]
    pub checkpoint_every: Option<NonZeroU64>,
    /// Concrete Burn backend used for source freezing, teacher freezing, and training.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: TrainVaeBackend,
    /// Maximum excerpts per WGPU source-VAE freeze pass.
    #[arg(long)]
    pub freeze_batch_size: Option<NonZeroUsize>,
    /// Maximum training excerpts materialized across eligible regions.
    #[arg(long)]
    pub max_windows: NonZeroUsize,
    /// Macro tokens scored at the end of every excerpt.
    #[arg(long)]
    pub loss_tokens: NonZeroUsize,
}

/// Train the source-bound causal macro prior over a retained suffix.
#[derive(Debug, Args)]
pub struct TrainHaarMacroPriorArgs {
    /// Experiment config supplying the fixed excerpt layout, optimizer, horizon, and seed.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Exact accepted carrier VAE checkpoint embedded in the Haar teacher.
    #[arg(long)]
    pub source_checkpoint: PathBuf,
    /// Expected recipe hash recorded by the source VAE checkpoint.
    #[arg(long)]
    pub source_recipe_hash: String,
    /// Exact accepted four-channel Haar teacher checkpoint.
    #[arg(long)]
    pub teacher_checkpoint: PathBuf,
    /// Expected recipe hash recorded by the Haar teacher checkpoint.
    #[arg(long)]
    pub teacher_recipe_hash: String,
    /// Exact trained macro-attention checkpoint conditioning the prior.
    #[arg(long)]
    pub attention_checkpoint: PathBuf,
    /// Expected recipe hash recorded by the macro-attention checkpoint.
    #[arg(long)]
    pub attention_recipe_hash: String,
    /// Authenticated long-excerpt split shared by training and evaluation.
    #[arg(long)]
    pub split: PathBuf,
    /// Audio, exactly `000000.flac` through `000002.flac` in that order.
    #[arg(long, value_name = "FILE", num_args = 3)]
    pub audio: Vec<PathBuf>,
    /// Directory for macro-prior checkpoints.
    #[arg(short, long)]
    pub out: PathBuf,
    /// Save a checkpoint every N steps. Defaults to the configured horizon.
    #[arg(long)]
    pub checkpoint_every: Option<NonZeroU64>,
    /// Concrete Burn backend used for source freezing, teacher freezing, and training.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: TrainVaeBackend,
    /// Maximum excerpts per WGPU source-VAE freeze pass.
    #[arg(long)]
    pub freeze_batch_size: Option<NonZeroUsize>,
    /// Maximum training excerpts materialized across eligible regions.
    #[arg(long)]
    pub max_windows: NonZeroUsize,
    /// Trailing tokens retained as teacher-forced next-token targets.
    #[arg(long)]
    pub target_tokens: NonZeroUsize,
    /// Prediction and uncertainty contract trained by this arm.
    #[arg(long, value_enum, default_value = "diagonal-gaussian")]
    pub learning_contract: HaarMacroPriorLearningContract,
}

/// Train the fixed latent-to-Haar adapter against two frozen checkpoints.
#[derive(Clone, Copy, Debug, ValueEnum)]
pub enum HaarDetailAdapterInput {
    /// Accepted posterior mean only.
    LatentOnly,
    /// Posterior mean plus band-local Haar analysis of the accepted carrier.
    CarrierHaar,
    /// Posterior mean plus band-local causal carrier-Haar history.
    CarrierHaarHistory,
    /// Posterior mean plus nonlinear band-local causal carrier-Haar towers.
    CarrierHaarCausalTower,
}

/// Train the fixed latent-to-Haar adapter against two frozen checkpoints.
#[derive(Debug, Args)]
pub struct TrainHaarDetailAdapterArgs {
    /// Experiment config supplying segmentation, optimizer, horizon, and seed.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Exact accepted carrier VAE checkpoint.
    #[arg(long)]
    pub source_checkpoint: PathBuf,
    /// Expected recipe hash recorded by the source VAE checkpoint.
    #[arg(long)]
    pub source_recipe_hash: String,
    /// Exact accepted Haar detail teacher checkpoint.
    #[arg(long)]
    pub teacher_checkpoint: PathBuf,
    /// Expected recipe hash recorded by the Haar detail teacher checkpoint.
    #[arg(long)]
    pub teacher_recipe_hash: String,
    /// Authenticated frame-range split shared by training and evaluation.
    #[arg(long)]
    pub split: PathBuf,
    /// Audio, exactly `000000.flac` through `000002.flac` in that order.
    #[arg(long, value_name = "FILE", num_args = 3)]
    pub audio: Vec<PathBuf>,
    /// Directory for adapter checkpoints.
    #[arg(short, long)]
    pub out: PathBuf,
    /// Save a checkpoint every N steps. Defaults to the configured horizon.
    #[arg(long)]
    pub checkpoint_every: Option<NonZeroU64>,
    /// Concrete Burn backend used for adapter optimization.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: TrainVaeBackend,
    /// Maximum equal-shaped windows per WGPU corpus-freeze pass.
    #[arg(long)]
    pub freeze_batch_size: Option<NonZeroUsize>,
    /// Maximum training windows materialized across eligible regions.
    #[arg(long)]
    pub max_windows: NonZeroUsize,
    /// Deterministic information path presented to each band predictor.
    #[arg(long, value_enum, default_value = "latent-only")]
    pub input: HaarDetailAdapterInput,
}
