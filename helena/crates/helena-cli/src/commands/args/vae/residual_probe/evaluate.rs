use std::num::NonZeroUsize;
use std::path::PathBuf;

use clap::{Args, ValueEnum};

use super::{HaarMacroPriorLearningContract, VaeDecodeBackend};

/// Evaluate the trained Haar detail probe on authenticated temporal holdouts.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
pub enum HaarDetailDonorArrayMode {
    /// Substitute only higher bands to test compatibility near identity.
    #[default]
    Compatibility,
    /// Substitute low through all bands to test carrier-anchored structural mismatch.
    StructuralMismatch,
    /// Borrow donor low-band fluctuations while preserving target block means.
    TargetAnchoredInnovation,
    /// Add one continuous passage-centered donor trajectory at bounded gains.
    ContinuousInnovation,
}

/// Evaluate the trained Haar detail probe on authenticated temporal holdouts.
#[derive(Debug, Args)]
pub struct EvaluateHaarDetailProbeArgs {
    /// Training experiment config bound into the probe recipe.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Trained Haar detail probe checkpoint directory.
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Expected Haar detail recipe hash recorded in the checkpoint.
    #[arg(long)]
    pub recipe_hash: String,
    /// Exact source VAE checkpoint authenticated by the probe sidecar.
    #[arg(long)]
    pub source_checkpoint: PathBuf,
    /// Authenticated frame-range split used for training and evaluation.
    #[arg(long)]
    pub split: PathBuf,
    /// Training window cap bound into the probe recipe.
    #[arg(long)]
    pub training_max_windows: NonZeroUsize,
    /// Audio, exactly `000000.flac` through `000002.flac` in that order.
    #[arg(long, value_name = "FILE", num_args = 3)]
    pub audio: Vec<PathBuf>,
    /// Maximum held-out windows, selected across sources and evaluation blocks.
    #[arg(long)]
    pub max_windows: NonZeroUsize,
    /// Concrete backend used for source freezing and probe inference.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: VaeDecodeBackend,
    /// Maximum equal-shaped windows per WGPU source-freeze pass.
    #[arg(long, default_value = "16")]
    pub batch_size: NonZeroUsize,
    /// Optional new directory for bounded listening-preview WAVs.
    #[arg(long)]
    pub preview_out: Option<PathBuf>,
    /// Positive within-block donor lags, in selected waveform-window steps.
    #[arg(long, value_delimiter = ',', value_name = "WINDOWS")]
    pub donor_lag_windows: Vec<NonZeroUsize>,
    /// Length of each continuous donor-array excerpt in base waveform windows.
    #[arg(long, requires = "preview_out")]
    pub donor_array_windows: Option<NonZeroUsize>,
    /// Number of non-overlapping continuous donors in the long-form array.
    #[arg(long, requires = "donor_array_windows")]
    pub donor_array_variants: Option<NonZeroUsize>,
    /// Source index containing the continuous target and donors.
    #[arg(long, requires = "donor_array_windows")]
    pub donor_array_source_index: Option<usize>,
    /// Evaluation-block index containing the continuous target and donors.
    #[arg(long, requires = "donor_array_windows")]
    pub donor_array_block_index: Option<usize>,
    /// Band-intervention profile for the continuous donor array.
    #[arg(long, value_enum, requires = "donor_array_windows")]
    pub donor_array_mode: Option<HaarDetailDonorArrayMode>,
}

/// Evaluate macro context against its matched four-channel identity teacher.
#[derive(Debug, Args)]
pub struct EvaluateHaarMacroAttentionArgs {
    /// Training experiment config bound into the macro recipe.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Trained macro-attention checkpoint directory.
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Expected macro-attention recipe hash recorded in the checkpoint.
    #[arg(long)]
    pub recipe_hash: String,
    /// Exact source VAE checkpoint authenticated by the Haar teacher.
    #[arg(long)]
    pub source_checkpoint: PathBuf,
    /// Exact four-channel Haar teacher authenticated by the macro sidecar.
    #[arg(long)]
    pub teacher_checkpoint: PathBuf,
    /// Authenticated long-excerpt split used for training and evaluation.
    #[arg(long)]
    pub split: PathBuf,
    /// Training excerpt cap bound into the macro recipe.
    #[arg(long)]
    pub training_max_windows: NonZeroUsize,
    /// Training suffix-token hypothesis bound into the macro recipe.
    #[arg(long)]
    pub training_loss_tokens: NonZeroUsize,
    /// Audio, exactly `000000.flac` through `000002.flac` in that order.
    #[arg(long, value_name = "FILE", num_args = 3)]
    pub audio: Vec<PathBuf>,
    /// Maximum held-out excerpts selected across sources and evaluation blocks.
    #[arg(long)]
    pub max_windows: NonZeroUsize,
    /// Concrete backend used for source freezing and macro inference.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: VaeDecodeBackend,
    /// Maximum excerpts per WGPU source-VAE freeze pass.
    #[arg(long, default_value = "1")]
    pub batch_size: NonZeroUsize,
    /// Optional new directory for matched full-excerpt WAVs.
    #[arg(long)]
    pub preview_out: Option<PathBuf>,
}

/// Authenticated excerpt population used without changing checkpoint identity.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, serde::Serialize, ValueEnum)]
#[serde(rename_all = "snake_case")]
pub enum HaarMacroPriorEvaluationPopulation {
    /// Sample-disjoint ranges reserved by the authenticated frame split.
    #[default]
    HeldOut,
    /// Exact eligible ranges from which the training corpus was selected.
    Training,
}

/// Evaluate causal macro-prior continuations against matched true-code controls.
#[derive(Debug, Args)]
pub struct EvaluateHaarMacroPriorArgs {
    /// Training experiment config bound into the prior recipe.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Trained macro-prior checkpoint directory.
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Expected macro-prior recipe hash recorded in the checkpoint.
    #[arg(long)]
    pub recipe_hash: String,
    /// Frozen direct-physical checkpoint required by stochastic qualification.
    #[arg(long, requires = "direct_baseline_recipe_hash")]
    pub direct_baseline_checkpoint: Option<PathBuf>,
    /// Expected recipe hash of the frozen direct-physical baseline.
    #[arg(long, requires = "direct_baseline_checkpoint")]
    pub direct_baseline_recipe_hash: Option<String>,
    /// Exact macro-attention checkpoint authenticated by the prior sidecar.
    #[arg(long)]
    pub attention_checkpoint: PathBuf,
    /// Exact four-channel Haar teacher authenticated by macro attention.
    #[arg(long)]
    pub teacher_checkpoint: PathBuf,
    /// Exact source VAE checkpoint authenticated by the Haar teacher.
    #[arg(long)]
    pub source_checkpoint: PathBuf,
    /// Authenticated long-excerpt split used for training and evaluation.
    #[arg(long)]
    pub split: PathBuf,
    /// Training excerpt cap bound into the prior recipe.
    #[arg(long)]
    pub training_max_windows: NonZeroUsize,
    /// Training and rollout suffix length bound into the prior recipe.
    #[arg(long)]
    pub training_target_tokens: NonZeroUsize,
    /// Prediction and uncertainty contract bound into the training recipe.
    #[arg(long, value_enum, default_value = "diagonal-gaussian")]
    pub training_learning_contract: HaarMacroPriorLearningContract,
    /// Audio, exactly `000000.flac` through `000002.flac` in that order.
    #[arg(long, value_name = "FILE", num_args = 3)]
    pub audio: Vec<PathBuf>,
    /// Authenticated population from which evaluation excerpts are selected.
    #[arg(long, value_enum, default_value = "held-out")]
    pub evaluation_population: HaarMacroPriorEvaluationPopulation,
    /// Maximum excerpts selected from the evaluation population.
    #[arg(long)]
    pub max_windows: NonZeroUsize,
    /// Explicit distinct evaluation seeds; omit for deterministic checkpoints.
    #[arg(long, value_name = "SEED", num_args = 1..=8)]
    pub sample_seeds: Vec<u64>,
    /// Concrete backend used for source freezing and prior inference.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: VaeDecodeBackend,
    /// Maximum excerpts per WGPU source-VAE freeze pass.
    #[arg(long, default_value = "1")]
    pub batch_size: NonZeroUsize,
    /// Optional new directory for matched full-excerpt WAVs.
    #[arg(long)]
    pub preview_out: Option<PathBuf>,
}

/// Evaluate a latent-to-Haar adapter on authenticated temporal holdouts.
#[derive(Debug, Args)]
pub struct EvaluateHaarDetailAdapterArgs {
    /// Training experiment config bound into the adapter recipe.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Trained latent-to-Haar adapter checkpoint directory.
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Expected adapter recipe hash recorded in the checkpoint.
    #[arg(long)]
    pub recipe_hash: String,
    /// Exact source VAE checkpoint authenticated by the adapter sidecar.
    #[arg(long)]
    pub source_checkpoint: PathBuf,
    /// Exact Haar teacher checkpoint authenticated by the adapter sidecar.
    #[arg(long)]
    pub teacher_checkpoint: PathBuf,
    /// Authenticated frame-range split used for training and evaluation.
    #[arg(long)]
    pub split: PathBuf,
    /// Training window cap bound into the adapter recipe.
    #[arg(long)]
    pub training_max_windows: NonZeroUsize,
    /// Audio, exactly `000000.flac` through `000002.flac` in that order.
    #[arg(long, value_name = "FILE", num_args = 3)]
    pub audio: Vec<PathBuf>,
    /// Maximum held-out windows, selected across sources and evaluation blocks.
    #[arg(long)]
    pub max_windows: NonZeroUsize,
    /// Concrete backend used for adapter inference.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: VaeDecodeBackend,
}

/// Evaluate adapter-to-teacher codes on the authenticated training complement.
#[derive(Debug, Args)]
pub struct EvaluateHaarDetailAdapterTrainingCodesArgs {
    /// Training experiment config bound into the adapter recipe.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Trained latent-to-Haar adapter checkpoint directory.
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Expected adapter recipe hash recorded in the checkpoint.
    #[arg(long)]
    pub recipe_hash: String,
    /// Exact source VAE checkpoint authenticated by the adapter sidecar.
    #[arg(long)]
    pub source_checkpoint: PathBuf,
    /// Exact Haar teacher checkpoint authenticated by the adapter sidecar.
    #[arg(long)]
    pub teacher_checkpoint: PathBuf,
    /// Authenticated frame-range split used for training and evaluation.
    #[arg(long)]
    pub split: PathBuf,
    /// Training window cap bound into the adapter recipe and diagnostic denominator.
    #[arg(long)]
    pub training_max_windows: NonZeroUsize,
    /// Audio, exactly `000000.flac` through `000002.flac` in that order.
    #[arg(long, value_name = "FILE", num_args = 3)]
    pub audio: Vec<PathBuf>,
    /// Concrete backend used for adapter and frozen-teacher inference.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: VaeDecodeBackend,
}

/// Evaluate one trained residual probe on a held-out waveform set.
#[derive(Debug, Args)]
pub struct EvaluateResidualProbeArgs {
    /// Experiment config supplying sample rate and waveform segmentation.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Trained residual-probe checkpoint directory.
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Expected residual-probe recipe hash recorded in its sidecar.
    #[arg(long)]
    pub recipe_hash: String,
    /// Exact source VAE checkpoint authenticated by the residual-probe sidecar.
    #[arg(long)]
    pub source_checkpoint: PathBuf,
    /// Dataset manifest. Defaults to `source_data.path` relative to the config
    /// when `--audio` is omitted.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Root used to resolve manifest item paths. Defaults to the manifest's parent.
    #[arg(long)]
    pub root: Option<PathBuf>,
    /// Direct held-out audio file(s). When supplied, no manifest is loaded.
    #[arg(long, value_name = "FILE")]
    pub audio: Vec<PathBuf>,
    /// Maximum held-out waveform windows evaluated.
    #[arg(long)]
    pub max_windows: NonZeroUsize,
    /// Concrete backend used for source freezing and probe inference.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: VaeDecodeBackend,
    /// Maximum equal-shaped windows per device pass.
    #[arg(long, default_value = "16")]
    pub batch_size: NonZeroUsize,
    /// Latent frames per causal streaming push.
    #[arg(long, default_value = "1")]
    pub stream_block_frames: NonZeroUsize,
}
