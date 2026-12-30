#![allow(
    clippy::redundant_field_names,
    reason = "Burn's Config derive emits explicit field initializers at input field spans"
)]

//! # helena-train — conditional-generator training
//!
//! This crate trains the model that maps conditioning latents to audio
//! latents/tokens (see `docs/PRD.adoc`, PRD §11.4, Milestone 2). It owns the
//! training-only concerns the core crate deliberately leaves out: the
//! optimization loop, the menu of objectives (PRD §15), checkpointing
//! (PRD NFR-011), and run metrics (PRD §11.6).
//!
//! [`Trainer`] drives [`TrainStep`] on the selected runtime device.
//! Inference uses the trained model through a
//! [`LatentGenerator<Continuous>`](helena::LatentGenerator) in `helena-infer`.
//!
//! ## Crate map
//! - [`trainer`] — the [`TrainStep`] trait, [`TrainBatch`], and [`Trainer`].
//! - [`training`] — the baseline [`MlpTrainer`] (Adam + L2 loss) over `helena-model`.
//! - [`diffusion`] — the [`DiffusionTrainer`] (v-prediction denoising) over the
//!   `helena-model` denoiser (PRD FR-035, roadmap GEN-7).
//! - [`generator`] — [`BuiltinGenerator`], the `conditional_generator.type` →
//!   training-architecture resolver (PRD NFR-021, roadmap PLAT-3).
//! - [`runtime`] — [`train`] and [`train_vae`], the concrete-backend entry points
//!   that run resolved trainers on CPU or WGPU (roadmap IFACE-1, SYNTH~1).
//! - [`objective`] — the load-bearing loss-term algebra (PRD §15): named weighted
//!   [`LossTerm`]s composed into [`LossTerms`], one edit site per term.
//! - [`mrstft`] — the differentiable multi-resolution STFT reconstruction loss
//!   (PRD §15.3, roadmap SYNTH-2).
//! - [`vae`] — the causal VAE's training: the [`VaeObjective`] reconstruction + KL
//!   objective (`SYNTH-5a`), the [`InterpolationConsistency`] smoothness objective
//!   (`SYNTH-6`), the [`VaeTrainer`] that drives them over a [`WaveformBatch`] through the
//!   generic loop (`SYNTH-5b`), and its checkpoint/reload (`SYNTH-5c`) (PRD §15.2, §15.3,
//!   §10.3, NFR-011).
//! - [`waveform`] — direct coordinate-to-waveform overfit probes, intentionally
//!   outside the VAE path, for separating optimizer/backend capacity from
//!   autoencoder-collapse failure modes.
//! - [`active_rank`] — the post-hoc VAE latent-subspace analysis (`SYNTH-7`).
//! - [`checkpoint`] — checkpoint metadata and reload for the baseline, diffusion, and
//!   causal-VAE ([`load_vae`]) trainers (PRD NFR-011).
//! - [`metrics`] — per-run metrics (PRD FR-050, FR-051).
//! - [`inspect`] — latent/token distribution statistics (PRD FR-051, FR-053).
//! - [`dataset`] — load & validate a dataset for training.
//! - [`detail`]: the deterministic four-band Haar ownership probe trainer. Its
//!   corpus consumes frozen signed residuals and fits the normalization artifact
//!   before the optimizer is constructed; no VAE or carrier handle crosses the
//!   training boundary.

pub mod active_rank;
mod adam;
pub mod bakeoff;
pub mod checkpoint;
pub mod dataset;
pub mod detail;
pub mod diffusion;
pub mod generator;
pub mod inspect;
pub mod metrics;
pub mod mrstft;
pub mod objective;
pub mod runtime;
pub mod temporal_prior;
pub mod trainer;
pub mod training;
pub mod vae;
pub mod waveform;

pub use active_rank::{
    ActiveRankCheckpoint, ActiveRankConfig, ActiveRankLatentLayout, ActiveRankProgress,
    ActiveRankReport, ActiveRankSubspaceReport, analyze_vae_active_rank,
    analyze_vae_active_rank_with_progress,
};
pub use bakeoff::{DiffusionPrior, few_step_gap_curve, per_snr_loss_curve};
pub use checkpoint::{
    CheckpointMeta, DIFFUSION_META_FILE, DiffusionCheckpointMeta, META_FILE,
    RESIDUAL_PROBE_META_FILE, ResidualProbeCheckpointMeta, VAE_META_FILE, VaeCheckpointMeta,
    load_diffusion_generator, load_diffusion_prior, load_generator, load_residual_probe, load_vae,
};
pub use detail::{
    FactorizedPhysicalHaarObjective, HAAR_DETAIL_ADAPTER_CODE_L1_LOSS, HAAR_DETAIL_BAND_L1_LOSS,
    HAAR_DETAIL_WAVEFORM_L1_LOSS, HAAR_MACRO_ATTENTION_BAND_L1_LOSS,
    HAAR_MACRO_ATTENTION_WAVEFORM_L1_LOSS, HAAR_MACRO_INNOVATION_DRAW_POLICY,
    HAAR_MACRO_PRIOR_CODE_MSE_DIAGNOSTIC, HAAR_MACRO_PRIOR_DECODED_PHYSICAL_MSE_LOSS,
    HAAR_MACRO_PRIOR_DIRECT_PHYSICAL_HAAR_MSE_LOSS,
    HAAR_MACRO_PRIOR_FACTORIZED_PHYSICAL_HAAR_MSE_LOSS, HAAR_MACRO_PRIOR_LOCATION_MSE_LOSS,
    HAAR_MACRO_PRIOR_NLL_LOSS, HAAR_MACRO_PRIOR_PHYSICAL_BAND_MSE,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_FIRST_DIFFERENCE_SCORE_LOSS,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_SCORE_LOSS,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_VARIOGRAM_SCORE_LOSS,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_REPULSION_TO_TARGET_RATIO,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_REPULSIVE_DISTANCE,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_TARGET_DISTANCE,
    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_ENERGY_SCORE,
    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSION_TO_TARGET_RATIO,
    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSIVE_DISTANCE,
    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_TARGET_DISTANCE,
    HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_CONTRIBUTION, HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_SCORE,
    HaarDetailAdapterBatch, HaarDetailAdapterTrainer, HaarDetailAdapterTrainerConfig,
    HaarDetailProbeBatch, HaarDetailProbeTrainer, HaarDetailProbeTrainerConfig,
    HaarDetailResidualBatch, HaarDetailTrainingCorpus, HaarMacroAttentionBatch,
    HaarMacroAttentionLossTokens, HaarMacroAttentionTrainer, HaarMacroAttentionTrainerConfig,
    HaarMacroInnovationDrawPolicy, HaarMacroInnovationSeed, HaarMacroPriorBatch,
    HaarMacroPriorPrefixTokens, HaarMacroPriorTargetTokens, HaarMacroPriorTrainer,
    HaarMacroPriorTrainerConfig, HaarMacroPriorTrainerObjective,
    PhysicalHaarEnergyFirstDifferenceScoreObjective, PhysicalHaarEnergyScoreObjective,
    PhysicalHaarEnergyVariogramScoreObjective, freeze_haar_detail_adapter_batch,
    freeze_haar_macro_attention_batch, freeze_haar_macro_attention_batches,
    freeze_haar_macro_prior_batch, freeze_haar_macro_prior_suffix,
};
pub use diffusion::{DiffusionTrainer, DiffusionTrainerConfig};
pub use generator::BuiltinGenerator;
pub use helena_model::{VaeFreeBits, VaeLatentSpread};
pub use inspect::{
    AudioLatentStats, CodebookStats, ConditioningStats, LatentStats, Moments, TokenStats,
};
pub use metrics::{RunLossSample, RunMetrics, RunStepTiming};
pub use mrstft::{
    MAX_MRSTFT_BASIS_BYTES, MAX_MRSTFT_RESOLUTIONS, MultiResolutionStftLoss,
    validate_mrstft_resolutions,
};
pub use objective::{LossTerm, LossTerms, TermName};
pub use runtime::{
    BakeoffOutcome, BakeoffSpec, FrozenHaarDetailAdapterCorpus, FrozenHaarDetailCorpus,
    FrozenHaarMacroPriorCorpus, FrozenResidualProbeCorpus, GenerateSpec,
    HaarDetailAdapterCorpusRuntime, HaarDetailAdapterTrainSpec, HaarDetailProbeTrainSpec,
    HaarMacroPriorTrainSpec, InterpolationConsistencySpec, NoResidualProbeCorpusProgress,
    ResidualProbeCorpusProgress, ResidualProbeCorpusRuntime, ResidualProbeTrainSpec, TrainSpec,
    VaeActiveRankRuntime, VaeActiveRankSpec, VaeInferenceBackend, VaeReconstructionSpec,
    VaeResumeSpec, VaeTrainSpec, VaeTrainingBackend, WaveformAutoDecoderEvaluationSpec,
    WaveformAutoDecoderLatentAudits, WaveformAutoDecoderLatentFitAudit, WaveformAutoDecoderOverfit,
    WaveformAutoDecoderOverfitSpec, WaveformMlpEvaluationSpec, WaveformMlpOverfit,
    WaveformMlpOverfitSpec, WaveformTrainingBackend, analyze_trained_vae_active_rank,
    analyze_trained_vae_active_rank_with_progress, analyze_trained_vae_active_rank_with_runtime,
    analyze_trained_vae_active_rank_with_runtime_and_progress,
    freeze_trained_haar_detail_adapter_corpus,
    freeze_trained_haar_detail_adapter_corpus_with_progress,
    freeze_trained_haar_detail_adapter_corpus_with_runtime_and_progress,
    freeze_trained_haar_macro_prior_corpus, freeze_trained_vae_haar_detail_corpus,
    freeze_trained_vae_haar_detail_corpus_with_runtime_and_progress,
    freeze_trained_vae_residual_probe_corpus,
    freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress, load_trained_generator,
    run_bakeoff, train, train_haar_detail_adapter, train_haar_detail_adapter_with_progress,
    train_haar_detail_probe, train_haar_detail_probe_with_progress, train_haar_macro_prior,
    train_haar_macro_prior_with_progress, train_residual_probe, train_residual_probe_with_progress,
    train_vae, train_vae_with_progress, train_waveform_auto_decoder_overfit_with_progress,
    train_waveform_mlp_overfit, train_waveform_mlp_overfit_with_progress, train_with_progress,
    validate_vae_inference_backend, validate_vae_training_backend,
    validate_waveform_training_backend,
};
pub use temporal_prior::{
    MAX_CORPUS_ELEMENTS, MAX_EXPORT_SEQUENCES, TemporalPriorCorpus, TemporalPriorEvalMetrics,
    TemporalPriorSequence, TemporalPriorSplit, TemporalPriorStepMetrics, TemporalPriorTrainConfig,
    TemporalPriorTrainReport, TemporalPriorTrainer, evaluate_prior,
};
pub use trainer::{
    CHECKPOINT_SCORE_EPOCH_MEAN_LOSS, CheckpointKind, CheckpointSaveEvent, CheckpointSchedule,
    CheckpointScore, LearningRate, NoTrainProgress, PoolMetrics, RunCheckpointSelection,
    SaveCheckpoint, SteppableModule, SynchronizedTrainStep, TimedTrainer, TrainBatch,
    TrainProgress, TrainStep, TrainStepEvent, TrainStepMetrics, Trainer, TrainingBatchSource,
};
pub use training::{MlpTrainer, MlpTrainerConfig};
pub use vae::{
    ComplexStftLoss, FineDetailReconstruction, FineDetailWaveformLoss, FrameEnergyVariationLoss,
    InterpolationConsistency, MAX_LOGVAR_CLAMP_BOUND, MIN_LOGVAR_CLAMP_BOUND, ResidualProbeBatch,
    ResidualProbeLoss, ResidualProbeObjective, ResidualProbeTrainer, ResidualProbeTrainerConfig,
    VaeDiagnosticProbe, VaeLogvarClamp, VaeLoss, VaeLrSchedule, VaeObjective, VaeParams,
    VaeReconstructionLoss, VaeReconstructionObjective, VaeStepDiagnostics, VaeTrainer,
    VaeTrainerConfig, WaveformBatch, WaveformL1Loss, freeze_residual_probe_batch,
    freeze_residual_probe_batches,
};
pub use waveform::{
    WaveformAutoDecoderFrameContext, WaveformAutoDecoderTarget, WaveformAutoDecoderTrainer,
    WaveformAutoDecoderTrainerConfig, WaveformMlpFrameContext, WaveformMlpSampling,
    WaveformMlpTarget, WaveformMlpTrainer, WaveformMlpTrainerConfig, WaveformMlpTrainingPolicy,
};
