#![allow(
    clippy::redundant_field_names,
    reason = "Burn's Config derive emits explicit field initializers at input field spans"
)]

//! # helena-model - neural model architectures on Burn devices
//!
//! Burn [`Module`](burn::module::Module)s shared by
//! `helena-train` (which adds optimization) and `helena-infer` (which runs
//! generation). Housing them here keeps backend-specific model code out of the
//! backend-agnostic core (`helena`) while giving both downstream crates one
//! non-duplicated source of model definitions, without an `infer → train` edge.
//!
//! See `docs/PRD.adoc`: §13.3 (conditional generator), §9.2 (predict latents,
//! not raw audio), and Milestone 2 (baseline MLP). Models cross between the host
//! [`helena::Tensor`] and a device `Tensor<D>` at their edges, per the
//! workspace tensor convention (README "Tensor backend").
//!
//! ## Crate map
//! - [`causal`] - the streaming causal convolution family whose block-wise
//!   streaming forward is a bit-exact slice of its full-sequence forward (the
//!   cached-convolution guarantee, roadmap SYNTH-1/SYNTH-4a): the stride-1 dilated
//!   [`CausalConv1d`] residual layer, its strided downsampling variant, and the
//!   sub-pixel [`CausalConvUp1d`] upsampler. The resampling plumbing for a
//!   streaming causal VAE backbone (SYNTH-4c/SYNTH-4d).
//! - [`noiseband`] - the [`NoiseBandSynth`] decoder texture stage: a fixed
//!   log-spaced FIR filterbank over a seeded noise excitation, summed under the
//!   per-band amplitudes the decoder predicts (`Σ_b a_b·n_b`, roadmap SYNTH-4b).
//!   A gradient-free differentiable backend and the filtered-noise substrate of
//!   the causal VAE decoder (SYNTH-4d).
//! - [`mlp`] - the baseline [`MlpGenerator`]: a two-layer MLP wired as a
//!   [`helena::LatentGenerator<Continuous>`](helena::LatentGenerator).
//! - [`denoiser`] - the [`Denoiser`] backbone seam, its [`DenoiserConfig`] reload
//!   counterpart, and the minimal channel-mixing realization [`MlpDenoiser`]:
//!   `forward(x_t, level, cond) -> v_hat` (PRD FR-035, roadmap GEN-7). Both the
//!   sampler and the trainer are generic over `Denoiser` (static dispatch), so the
//!   conv 1D U-Net swaps in behind one shape.
//! - [`detail`] - the concrete deterministic four-band Haar ownership probe. Four
//!   independent causal autoencoders preserve band identity from normalized
//!   coefficients through band-local codes and reconstruction.
//! - [`sampler`] - the few-step [`DiffusionGenerator`]: a [`Denoiser`] wired as a
//!   [`helena::LatentGenerator<Continuous>`](helena::LatentGenerator) via DDIM +
//!   CFG (PRD FR-035, roadmap GEN-7).
//! - [`unet`] - the conv-dominant 1D [`UNetDenoiser`]: the real token mixer (dilated
//!   residual blocks, learned down/up-sampling, FiLM `z_global`) behind the same
//!   [`Denoiser`] contract the [`MlpDenoiser`] stood in for (PRD FR-035, roadmap
//!   GEN-7 slice 3·unet).
//! - [`waveform`] - coordinate-conditioned waveform networks for overfit-capacity
//!   probes. They deliberately bypass the VAE encoder/posterior/synth path and emit
//!   samples directly, so a failure here implicates the optimizer/backend stack below
//!   the autoencoder architecture.
//! - [`vae`] - the causal continuous-latent VAE backbone (RAVE-lineage, roadmap
//!   SYNTH-4c/SYNTH-4d): composes the [`causal`] convolutions and the
//!   [`noiseband`] decoder stage. The shared [`CausalResBlock`] residual unit
//!   (dilated causal conv + pointwise mix + residual, with no activation-time
//!   normalization so it stays streaming-equivalent); the config-driven causal
//!   [`Encoder`] (residual stacks between strided downsamplers → a latent
//!   [`Posterior`], under one multiple-of-total-stride streaming contract); and its
//!   mirror, the [`Decoder`] (residual stacks between sub-pixel upsamplers → typed
//!   [`DecoderOutput`], with no block-length constraint). [`DecoderOutput`] carries
//!   noise-band amplitudes plus optional bounded direct-waveform or harmonic-source
//!   residuals, and the [`Vae`] composite reparameterizes the [`Posterior`] and closes the
//!   encode→decode→synthesize loop into a working autoencoder. [`VaeParams`] and
//!   [`load_vae`] pin the learned-weight checkpoint/reload boundary shared by
//!   training and inference.
//! - [`checkpoint`] - versioned checkpoint sidecars (typed [`RecipeFingerprint`]
//!   reload gate, [`SidecarEnvelope`]) and shared provenance for model weight
//!   blobs, over the shared [`helena_io`] durability vocabulary (atomic staging,
//!   bounded reads, path confinement).
//! - [`weights`] - the keyed, self-describing weight serialization for any Burn
//!   `Module` (PRD NFR-011): a header enumerates every parameter and load checks
//!   *exact* one-to-one coverage, so a silently-skipped buffer is
//!   unrepresentable. The [`Mlp`] checkpoint and the conv 1D U-Net share one
//!   format rather than each re-deriving a bespoke serializer.
//!
//! [`RecipeFingerprint`]: helena::RecipeFingerprint
//! [`SidecarEnvelope`]: helena::SidecarEnvelope

#[cfg(test)]
mod testutil;

mod reduction;
use reduction::index_safe_softmax;

mod placement;
pub use placement::{same_execution_device, validate_module_placement, validate_tensor_placement};

#[cfg(any(test, feature = "ndarray", feature = "wgpu"))]
mod device;
#[cfg(any(test, feature = "ndarray"))]
pub use device::cpu_device;
#[cfg(feature = "wgpu")]
pub use device::{metal_device, wgpu_device};

pub mod causal;
pub mod checkpoint;
pub mod denoiser;
pub mod detail;
pub mod mlp;
pub mod noiseband;
pub mod sampler;
pub mod temporal_prior;
pub mod unet;
pub mod vae;
pub mod waveform;
pub mod weights;

pub use causal::{
    CausalConv1d, CausalConv1dCache, CausalConv1dConfig, CausalConvUp1d, CausalConvUp1dConfig,
    CausalStack, CausalStackCache, CausalWeightNormalization, StackLayer,
};
pub use checkpoint::{
    CheckpointMeta, MAX_SIDECAR_BYTES, MAX_WEIGHTS_BYTES, META_FILE, SIDECAR_SCHEMA,
};
pub use denoiser::{
    Conditioning, Denoiser, DenoiserConfig, MlpDenoiser, MlpDenoiserConfig, TemporalConditioning,
    noise_embedding,
};
pub use detail::{
    BAND_CODE_CHANNELS, BAND_CODE_DECIMATION, BandCodeSet, BandSignalSet,
    CARRIER_HAAR_FEATURES_PER_CHANNEL, DETAIL_ADAPTER_CLOCK_EXPANSION, DETAIL_ADAPTER_INPUT_STRIDE,
    DETAIL_ADAPTER_OUTPUT_STRIDE, DETAIL_PROBE_DELAY_SAMPLES, DETAIL_PROBE_RECEPTIVE_SAMPLES,
    FactorizedPhysicalHaarToken, HAAR_DETAIL_ADAPTER_META_FILE, HAAR_DETAIL_ADAPTER_SIDECAR_SCHEMA,
    HAAR_DETAIL_PROBE_META_FILE, HAAR_DETAIL_PROBE_SIDECAR_SCHEMA, HAAR_MACRO_ATTENTION_META_FILE,
    HAAR_MACRO_ATTENTION_SIDECAR_SCHEMA, HAAR_MACRO_INNOVATION_DRAW_POLICY,
    HAAR_MACRO_LOCAL_INNOVATION_PARAMETER_DELTA,
    HAAR_MACRO_PHYSICAL_ENERGY_DISTANCE_EPSILON_SQUARED, HAAR_MACRO_PRIOR_META_FILE,
    HAAR_MACRO_PRIOR_SIDECAR_SCHEMA, HAAR_MACRO_STOCHASTIC_INNOVATION_PARAMETER_DELTA,
    HAAR_PHYSICAL_FACTOR_FRAMES, HAAR_PHYSICAL_GAIN_STANDARD_DEVIATIONS, HaarBandMask,
    HaarCodeBlockFrames, HaarDetailAdapter, HaarDetailAdapterCache,
    HaarDetailAdapterCheckpointMeta, HaarDetailAdapterConfig, HaarDetailAdapterInput,
    HaarDetailAdapterInputPath, HaarDetailAdapterSource, HaarDetailCarrierFeatureBatch,
    HaarDetailCarrierFeatures, HaarDetailProbe, HaarDetailProbeCache,
    HaarDetailProbeCheckpointMeta, HaarDetailProbeConfig, HaarDetailProbeObjectiveProfile,
    HaarDetailProbeSource, HaarDetailProbeTopology, HaarInnovationGain, HaarMacroAttention,
    HaarMacroAttentionCache, HaarMacroAttentionCheckpointMeta, HaarMacroAttentionConfig,
    HaarMacroAttentionDecoder, HaarMacroAttentionSource, HaarMacroAttentionSourceIdentity,
    HaarMacroAttentionTeacher, HaarMacroAttentionTopology, HaarMacroCorrectedStep,
    HaarMacroFactorizedPhysicalPrediction, HaarMacroInnovation, HaarMacroInnovationDrawPolicy,
    HaarMacroInnovationSeed, HaarMacroInnovationStream, HaarMacroNoise,
    HaarMacroPhysicalFeedbackStart, HaarMacroPhysicalFeedbackState,
    HaarMacroPhysicalFeedbackTokens, HaarMacroPhysicalPrediction,
    HaarMacroPredictedFactorizedPhysicalToken, HaarMacroPredictedPhysicalToken,
    HaarMacroPredictedStochasticPhysicalToken, HaarMacroPredictedToken, HaarMacroPrior,
    HaarMacroPriorCalibrationDiagnostics, HaarMacroPriorCheckpointMeta, HaarMacroPriorConfig,
    HaarMacroPriorContext, HaarMacroPriorObjectiveProfile, HaarMacroPriorPrediction,
    HaarMacroPriorSource, HaarMacroPriorSourceIdentity, HaarMacroPriorState,
    HaarMacroPriorTokenDiagnostics, HaarMacroPriorTopology, HaarMacroStochasticPhysicalSupport,
    HaarPhysicalBandGainMaximum, HaarPhysicalGainBounds, HaarPhysicalGainSet,
    HaarPhysicalShapeLogits, HaarUnitRmsPhysicalShape, HighBand, HighMidBand, LowBand, LowMidBand,
    MAX_HAAR_MACRO_PRIOR_LANES, OwnedBandTensor, load_haar_detail_adapter,
    load_haar_detail_adapter_with_weights_fingerprint, load_haar_detail_probe,
    load_haar_detail_probe_with_weights_fingerprint, load_haar_macro_attention,
    load_haar_macro_attention_with_weights_fingerprint, load_haar_macro_prior,
    load_haar_macro_prior_context, physical_haar_energy_distance,
};
pub use mlp::{
    Mlp, MlpConfig, MlpGenerator, MlpGeneratorConfig, TemporalSource, clip_conditioning,
    conditioning_vector, temporal_source, time_conditioned_input,
};
pub use noiseband::{BandedAmplitudes, NoiseBandExcitation, NoiseBandSynth, NoiseBandSynthConfig};
pub use sampler::DiffusionGenerator;
pub use temporal_prior::{
    AcceptedBlock, DiagonalGaussianPrediction, ENERGY_DISTANCE_EPS, MAX_PRIOR_BLOCK_FRAMES,
    MAX_PRIOR_ENERGY_SAMPLES, MAX_PRIOR_HEADS, MAX_PRIOR_HISTORY_BLOCKS, MAX_PRIOR_LATENT_DIM,
    MAX_PRIOR_LOCAL_CHANNELS, MAX_PRIOR_LOG_STD, MAX_PRIOR_LOSS_INPUT_ABS, MAX_PRIOR_MLP_CHANNELS,
    MAX_PRIOR_MODEL_CHANNELS, MAX_PRIOR_NOISE_DIM, MAX_PRIOR_PARAMETER_ELEMENTS,
    MAX_PRIOR_RNG_DRAW_ELEMENTS, MAX_PRIOR_WORKLOAD_ELEMENTS, MIN_PRIOR_LOG_STD,
    MIN_PRIOR_MODEL_CHANNELS, PriorProposal, PriorRngState, ProposedBlock,
    TEMPORAL_PRIOR_META_FILE, TEMPORAL_PRIOR_SIDECAR_SCHEMA, TemporalPrior,
    TemporalPriorCheckpointMeta, TemporalPriorConfig, TemporalPriorHead, TemporalPriorSession,
    load_temporal_prior, save_temporal_prior, temporal_prior_energy_distance,
    temporal_prior_gaussian_nll, temporal_prior_huber_loss,
};
pub use unet::{UNetDenoiser, UNetDenoiserConfig};
pub use vae::{
    CausalResBlock, CausalResBlockCache, CausalResBlockConfig, CausalResidualAttribution,
    CausalResidualDecoder, CausalResidualDecoderCache, CausalResidualDecoderConfig,
    CausalResidualDecoderStageConfig, Decoder, DecoderAmplitudeActivation,
    DecoderBodyFilmAttribution, DecoderBodyFilmModulation, DecoderBoundedLatentSkipCounterfactual,
    DecoderBoundedLatentSkipGain, DecoderCache, DecoderCarrierConfig, DecoderCarrierLevel,
    DecoderCarrierProjectionAttribution, DecoderConfig, DecoderEnergyEnvelopeConfig,
    DecoderEnergyEnvelopeOutput, DecoderFineDetailConfig, DecoderFineDetailHead,
    DecoderFineDetailOutput, DecoderInputFilmModulation, DecoderLatentSkipGain, DecoderOutput,
    DecoderStageConfig, Encoder, EncoderCache, EncoderConfig, EncoderLatentLayout,
    EncoderStageConfig, FineDetailMlp, MAX_LOGVAR_CLAMP_BOUND, MIN_LOGVAR_CLAMP_BOUND, Posterior,
    RESIDUAL_PROBE_META_FILE, RESIDUAL_PROBE_SIDECAR_SCHEMA, ResidualMaximumAmplitude,
    ResidualProbeCheckpointMeta, VAE_META_FILE, VAE_SIDECAR_SCHEMA, Vae, VaeBetaSchedule,
    VaeCheckpointMeta, VaeConditioningConfig, VaeConfig, VaeFrameConditioning, VaeFreeBits,
    VaeLatentSpread, VaeLogvarClamp, VaeParams, deserialize_present_logvar_clamp,
    load_residual_probe, load_vae, load_vae_with_weights_fingerprint,
};
pub use waveform::{WaveformFrameCoordinate, WaveformMlp, WaveformMlpConfig};
pub use weights::{load_weights, save_weights};
