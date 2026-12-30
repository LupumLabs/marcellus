//! Deterministic band-owned detail representation probe.
//!
//! [`HaarDetailProbe`] is deliberately concrete. Each Haar band owns one encoder,
//! one code group, and one decoder; no parameter or activation crosses a band
//! boundary. Consuming [`HaarDetailProbe::into_parts`] separates the
//! [`HaarDetailEncoder`] teacher capability from the [`HaarDetailDecoder`]
//! runtime capability. [`HaarDetailAdapter`] maps the accepted stride-32 VAE
//! latent clock to four independent stride-16 code groups. One code frame
//! represents four quarter-rate Haar coefficients, or 16 waveform samples. The
//! The default two-channel topology gives a total density of one code coordinate
//! per two waveform samples. The matched four-channel topology changes only that
//! per-band width.
//!
//! The probe buffers exactly four Haar frames before encoding a block. Its
//! encoder and decoder together depend on 12 prior blocks, so a reconstructed
//! coefficient has a 13-block, 208-sample waveform receptive field. Including
//! Haar analysis, the first sample of a block is emitted after 15 input samples.

use helena_dsp::HAAR_DECIMATION;

mod adapter;
mod band;
mod checkpoint;
mod macro_context;
mod physical_factor;
mod probe;

pub use adapter::{
    CARRIER_HAAR_FEATURES_PER_CHANNEL, DETAIL_ADAPTER_CLOCK_EXPANSION, DETAIL_ADAPTER_INPUT_STRIDE,
    DETAIL_ADAPTER_OUTPUT_STRIDE, HAAR_DETAIL_ADAPTER_META_FILE,
    HAAR_DETAIL_ADAPTER_SIDECAR_SCHEMA, HaarDetailAdapter, HaarDetailAdapterCache,
    HaarDetailAdapterCheckpointMeta, HaarDetailAdapterConfig, HaarDetailAdapterInput,
    HaarDetailAdapterInputPath, HaarDetailAdapterSource, HaarDetailCarrierFeatureBatch,
    HaarDetailCarrierFeatures, load_haar_detail_adapter,
    load_haar_detail_adapter_with_weights_fingerprint,
};
pub use band::{
    BandCodeSet, BandSignalSet, HaarBandMask, HaarCodeBlockFrames, HaarInnovationGain, HighBand,
    HighMidBand, LowBand, LowMidBand, OwnedBandTensor,
};
pub use checkpoint::{
    HAAR_DETAIL_PROBE_META_FILE, HAAR_DETAIL_PROBE_SIDECAR_SCHEMA, HaarDetailProbeCheckpointMeta,
    HaarDetailProbeObjectiveProfile, HaarDetailProbeSource, load_haar_detail_probe,
    load_haar_detail_probe_with_weights_fingerprint,
};
pub use macro_context::{
    HAAR_MACRO_ATTENTION_META_FILE, HAAR_MACRO_ATTENTION_SIDECAR_SCHEMA,
    HAAR_MACRO_INNOVATION_DRAW_POLICY, HAAR_MACRO_LOCAL_INNOVATION_PARAMETER_DELTA,
    HAAR_MACRO_PHYSICAL_ENERGY_DISTANCE_EPSILON_SQUARED, HAAR_MACRO_PRIOR_META_FILE,
    HAAR_MACRO_PRIOR_SIDECAR_SCHEMA, HAAR_MACRO_STOCHASTIC_INNOVATION_PARAMETER_DELTA,
    HaarMacroAttention, HaarMacroAttentionCache, HaarMacroAttentionCheckpointMeta,
    HaarMacroAttentionConfig, HaarMacroAttentionDecoder, HaarMacroAttentionEncoderState,
    HaarMacroAttentionSource, HaarMacroAttentionSourceIdentity, HaarMacroAttentionTeacher,
    HaarMacroAttentionTopology, HaarMacroCorrectedStep, HaarMacroFactorizedPhysicalPrediction,
    HaarMacroInnovation, HaarMacroInnovationDrawPolicy, HaarMacroInnovationSeed,
    HaarMacroInnovationStream, HaarMacroNoise, HaarMacroPhysicalFeedbackStart,
    HaarMacroPhysicalFeedbackState, HaarMacroPhysicalFeedbackTokens, HaarMacroPhysicalPrediction,
    HaarMacroPredictedFactorizedPhysicalToken, HaarMacroPredictedPhysicalToken,
    HaarMacroPredictedStochasticPhysicalToken, HaarMacroPredictedToken, HaarMacroPrior,
    HaarMacroPriorCalibrationDiagnostics, HaarMacroPriorCheckpointMeta, HaarMacroPriorConfig,
    HaarMacroPriorContext, HaarMacroPriorObjectiveProfile, HaarMacroPriorPrediction,
    HaarMacroPriorSource, HaarMacroPriorSourceIdentity, HaarMacroPriorState,
    HaarMacroPriorTokenDiagnostics, HaarMacroPriorTopology, HaarMacroStochasticPhysicalSupport,
    load_haar_macro_attention, load_haar_macro_attention_with_weights_fingerprint,
    load_haar_macro_prior, load_haar_macro_prior_context, physical_haar_energy_distance,
};
pub use physical_factor::{
    FactorizedPhysicalHaarToken, HAAR_PHYSICAL_FACTOR_FRAMES,
    HAAR_PHYSICAL_GAIN_STANDARD_DEVIATIONS, HaarPhysicalBandGainMaximum, HaarPhysicalGainBounds,
    HaarPhysicalGainSet, HaarPhysicalShapeLogits, HaarUnitRmsPhysicalShape,
};
pub use probe::{
    HaarDetailDecoder, HaarDetailDecoderCache, HaarDetailEncoder, HaarDetailEncoderCache,
    HaarDetailProbe, HaarDetailProbeCache, HaarDetailProbeConfig, HaarDetailProbeTopology,
};

/// Haar coefficients consumed by one code frame.
pub const BAND_CODE_DECIMATION: usize = 4;
/// Code channels owned by each band in the historical probe and adapter.
pub const BAND_CODE_CHANNELS: usize = 2;
/// Maximum independent audio-channel lanes in one macro-prior prediction.
pub const MAX_HAAR_MACRO_PRIOR_LANES: usize = 64;
/// Waveform samples in the full encoder-decoder receptive field.
pub const DETAIL_PROBE_RECEPTIVE_SAMPLES: usize =
    (1 + 2 * DETAIL_PROBE_STAGE_CONTEXT_BLOCKS) * BAND_CODE_DECIMATION * HAAR_DECIMATION;
/// Input samples buffered before the first reconstructed sample of a block.
pub const DETAIL_PROBE_DELAY_SAMPLES: usize = BAND_CODE_DECIMATION * HAAR_DECIMATION - 1;

const HIDDEN_CHANNELS: usize = 16;
const KERNEL_SIZE: usize = 3;
const DILATIONS: [usize; 2] = [1, 2];
pub(crate) const DETAIL_PROBE_STAGE_CONTEXT_BLOCKS: usize =
    (KERNEL_SIZE - 1) * (DILATIONS[0] + DILATIONS[1]);

#[cfg(test)]
use probe::{BandAutoencoder, pack_band_blocks, unpack_band_blocks};

#[cfg(test)]
mod tests;
