//! # helena-infer: generation, latent manipulation, and waveform export
//!
//! This crate is the back of the helena pipeline (see `docs/PRD.adoc`): it
//! runs source data through the trained generator and frozen codec to produce a
//! waveform (PRD §11.4–§11.5), exposes the latent controls (PRD §10.3), exports
//! WAV (PRD FR-041), and writes reproducible artifact metadata (PRD §18.2).
//!
//! Under the refoundation the pipeline is *posture-as-composition* and generic
//! over the latent kind: [`GenerationPipeline`] wires a
//! [`SourceEncoder`](helena::SourceEncoder), a
//! [`LatentGenerator<K>`](helena::LatentGenerator), and an
//! [`AudioDecoder<K>`](helena::AudioDecoder), so the *Surface* (control-map →
//! streaming VAE), *Prior* (diffusion → frozen decoder), and *Token* postures
//! share one seam. The trained-VAE [`VaeCodec`] is the proof both postures
//! collapse onto that seam, and it implements
//! [`StreamingDecoder<Continuous>`](helena::StreamingDecoder), the streaming
//! law (`helena::laws::streaming_matches_offline`) instantiated for the real
//! engine.
//!
//! ## Crate map
//! - [`baselines`]: deterministic no-training comparison-system assignment for
//!   evaluation anchors.
//! - [`pipeline`]: [`GenerationPipeline`] wiring encoder → generator → decoder,
//!   yielding a [`GeneratedRun`].
//! - [`acceptance`]: runtime producer for synth acceptance diagnostics, with
//!   the absorbed OOD-KL windowing ([`acceptance::windows`]) and threshold
//!   policy ([`acceptance::policy`]).
//! - [`control`]: active-subspace projection, cyclic latent wavetable scanning,
//!   clocked trajectories, checked cached execution, and continuing-session
//!   descriptor observations for the causal VAE control surface.
//! - [`latent_ops`]: interpolation, conditioning strength, noise injection.
//! - [`wav`]: WAV export.
//! - [`latent_export`]: write and reload inspectable latent sidecars (PRD §10.3).
//! - [`normalization`]: persist a fitted [`helena::LatentNorm`] artifact.
//! - [`vae`]: trained causal-VAE checkpoint reload, continuous-latent decode,
//!   and streaming.
//! - [`artifact`]: stamp and write generated-artifact metadata sidecars.
//!
//! The baseline encoders from `helena-data` are re-exported for convenience.

pub mod acceptance;
pub mod artifact;
pub mod baselines;
pub mod control;
pub mod latent_export;
pub mod latent_ops;
pub mod normalization;
pub mod pipeline;
pub mod vae;
pub mod wav;

pub use acceptance::policy::{
    Comparison, PolicyCheck, PolicyReport, RawThresholdConfig, ThresholdPolicy,
};
pub use acceptance::windows::{
    DEFAULT_OOD_KL_MAX_WINDOWS_PER_FILE, DEFAULT_OOD_KL_WINDOW_STRIDES, NormalizedProbeAudio,
    OodKlWindowPolicy, ProbeAudioSpec, WindowedProbeAudio, normalize_probe_audio,
    selected_window_starts, slice_pcm, window_probe_audio,
};
pub use acceptance::{
    ActiveLatentParts, BatchedAudioCodec, ControlPath, ControlSweep, ControlSweepDiagnostic,
    DescriptorFrame, EncoderKlSampler, FrameEnergyConstantConditioning,
    GeneratedDecodeConditioning, RuntimeProbe, SensitivityProbe, SynthAcceptanceReport,
    SynthAcceptanceRuntime, SynthAcceptanceSpec, TrainedVaeSynthAcceptanceSpec, WaveformDescriptor,
    WaveformSummaryDescriptor, measure_control_sweeps, measure_control_sweeps_with_batch_size,
    measure_local_sensitivity, measure_local_sensitivity_with_batch_size, measure_ood_kl,
    measure_runtime, measure_synth_acceptance, measure_synth_acceptance_with_runtime,
    measure_trained_vae_synth_acceptance, measure_trained_vae_synth_acceptance_with_runtime,
};
pub use artifact::{ArtifactContext, generation_record, write_artifact};
pub use baselines::{
    EvalBaselinePlan, EvalBaselineSystem, MAX_RULE_BASED_SONIFICATION_FRAMES,
    RuleBasedSonificationSpec,
};
pub use control::{
    ControlCue, ControlCueError, ControlCueSpec, ControlCueStatus, ControlInterpolation,
    ControlKnot, ControlObservationError, ControlObservationLimits, ControlObservationReport,
    ControlObservationResource, ControlObservationSpec, ControlObservationStage,
    ControlPushOutcome, ControlPushRefusal, ControlRuntime, ControlRuntimeError,
    ControlRuntimeLimits, ControlRuntimeResource, ControlTrajectory, ControlTrajectoryError,
    ControlTrajectoryLimits, ControlTrajectoryResource, DescriptorChange, GuardedControlError,
    LatentControlSurface, LatentWavetable, ObservationWindow, PcmPosition,
    SignedDescriptorResponse, WindowObservation, measure_control_response,
};
pub use latent_export::{
    read_latent, write_latent, write_latent_to_writer_with_fingerprint,
    write_latent_with_fingerprint,
};
pub use normalization::{read_normalization, write_normalization};
pub use pipeline::{GeneratedRun, GenerationPipeline};
pub use vae::{
    HaarDetailAdapterEvaluation, HaarDetailAdapterEvaluator, HaarDetailBandCodePair,
    HaarDetailCodePair, HaarDetailDonorArrayEvaluation, HaarDetailDonorArrayIntervention,
    HaarDetailDonorArrayInterventionSpec, HaarDetailDonorArraySpec, HaarDetailDonorArrayVariation,
    HaarDetailDonorEvaluation, HaarDetailDonorPair, HaarDetailDonorVariation, HaarDetailProbeCodec,
    HaarDetailProbeEvaluation, HaarMacroAttentionCodec, HaarMacroAttentionEvaluation,
    HaarMacroPriorCodec, HaarMacroPriorEvaluation, HaarMacroPriorPhysicalEnergyToken,
    HaarMacroPriorPhysicalEvaluation, HaarMacroPriorPhysicalSample, HaarMacroPriorRolloutTokens,
    HaarMacroPriorSample, HaarMacroPriorTokenDiagnostics, ResidualProbeCodec,
    ResidualProbeDecodeAttribution, VaeBoundedLatentSkipAttribution,
    VaeBoundedLatentSkipCounterfactual, VaeBoundedLatentSkipGain,
    VaeBoundedLatentSkipProjectionDecomposition, VaeCarrierProjectionAttribution, VaeCodec,
    VaeDecodeAttribution, VaeDecodeInput, VaeDecoderInputFilmAttribution,
    VaeDecoderInputFilmModulationStats, VaeEnergyEnvelopeChannelStats, VaeEnergyEnvelopeStats,
    VaeFilmValueStats, VaeInferenceBackend, VaeInferenceRuntime, VaeLatentSkipAttribution,
    VaePushRefusal, VaeStreamSession, load_trained_haar_detail_adapter_evaluator_with_runtime,
    load_trained_haar_detail_probe_codec_with_runtime,
    load_trained_haar_macro_attention_codec_with_runtime,
    load_trained_haar_macro_prior_codec_with_runtime,
    load_trained_residual_probe_codec_with_runtime, load_trained_vae_codec,
    load_trained_vae_codec_with_runtime,
    load_trained_vae_codec_with_runtime_and_weights_fingerprint, validate_vae_inference_backend,
};
pub use wav::write_wav;

/// Baseline source-data encoders, re-exported from `helena-data` so callers can
/// build a [`GenerationPipeline`] without a second import.
pub use helena_data::encoders;
