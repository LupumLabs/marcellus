use burn::prelude::*;

use crate::causal::CausalWeightNormalization;

mod carrier;
mod energy;
mod fine_detail;

pub use carrier::{DecoderAmplitudeActivation, DecoderCarrierConfig, DecoderCarrierLevel};
pub use energy::DecoderEnergyEnvelopeConfig;
pub use fine_detail::{
    DecoderBoundedLatentSkipGain, DecoderFineDetailConfig, DecoderFineDetailHead,
    DecoderLatentSkipGain,
};

/// One stage of the config-driven decoder topology: a sub-pixel upsample followed
/// by a residual stack.
///
/// The mirror of [`EncoderStageConfig`](super::super::EncoderStageConfig), and
/// self-contained for the same reason (output width + upsampling ratio, no
/// length-coupled parallel vectors). The order is reversed from the encoder,
/// *upsample then refine*: a generator raises the temporal rate first and lets the
/// residual stack shape detail at the higher rate.
#[derive(Config, Debug)]
pub struct DecoderStageConfig {
    /// Channel width after this stage's upsample.
    pub out_channels: usize,
    /// Temporal upsampling factor of this stage (the inverse of an encoder ratio).
    pub ratio: usize,
}

/// Configuration for a causal [`super::Decoder`], the amplitude-prediction network.
///
/// Drives the whole topology: stem width, the per-stage schedule (count, ratio, and
/// widths via [`DecoderStageConfig`]), the residual-stack dilation pattern repeated
/// within every stage, and the per-band amplitude width the fixed
/// [`NoiseBandSynth`](crate::noiseband::NoiseBandSynth) output stage expects.
/// `latent_dim`, `stages`, and `bands` are the load-bearing choices and so are the
/// [`new`](Self::new) arguments; the rest default to the encoder-mirroring shape.
/// Use `new` and `with_*` setters outside this crate; the struct is non-exhaustive
/// so additive config fields do not become downstream source breaks. Direct
/// cross-crate struct literals are intentionally not the construction contract
/// for this unpublished model crate.
#[derive(Config, Debug)]
#[non_exhaustive]
pub struct DecoderConfig {
    /// Stochastic-latent width, plus concatenated feature width only for the legacy
    /// `frame_energy` conditioning representation.
    pub latent_dim: usize,
    /// Upsampling stages, coarsest (latent rate) first. `stages.len()` is the stage
    /// count and the product of the ratios is the total upsampling.
    pub stages: Vec<DecoderStageConfig>,
    /// Per-band amplitude width produced after the carrier representation is
    /// resolved. A factorized head owns additional level logits internally.
    pub bands: usize,
    /// Stem width: the input-projection target and the width stage 0's upsample
    /// reads from.
    #[config(default = 64)]
    pub base_channels: usize,
    /// Dilations of the residual units within every stage (RAVE's `1, 3, 9`). Its
    /// length is the residual-units-per-stage count, required non-empty so each
    /// stage carries at least one unit.
    #[config(default = "vec![1, 3, 9]")]
    pub dilations: Vec<usize>,
    /// Temporal kernel of the input-projection and upsample convs (the head is
    /// pointwise).
    #[config(default = 3)]
    pub kernel_size: usize,
    /// Whether the convolutions carry bias terms, applied uniformly to every conv
    /// (input projection, upsamples, residual units, and the amplitude head).
    #[config(default = true)]
    pub bias: bool,
    /// Streaming-safe weight reparameterization applied uniformly to every causal conv.
    #[config(default = "CausalWeightNormalization::None")]
    pub weight_normalization: CausalWeightNormalization,
    /// Activation applied to direct carrier logits. Factorized carriers reject a
    /// non-linear value because they own their transform.
    #[config(default = "DecoderAmplitudeActivation::Linear")]
    pub amplitude_activation: DecoderAmplitudeActivation,
    /// Carrier amplitude representation. The default preserves the independent
    /// per-band head; the factorized state separates normalized band shape from a
    /// bounded per-channel level.
    #[config(default = "DecoderCarrierConfig::Direct")]
    pub carrier: DecoderCarrierConfig,
    /// Optional deterministic fine-detail branch appended after the amplitude logits.
    #[config(default = "DecoderFineDetailConfig::Disabled")]
    pub fine_detail: DecoderFineDetailConfig,
    /// Optional latent-conditioned per-channel output-energy envelope.
    #[config(default = "DecoderEnergyEnvelopeConfig::Disabled")]
    pub energy_envelope: DecoderEnergyEnvelopeConfig,
    /// How the fine-detail residual logits are produced. `Shared` (default) slices
    /// them from the carrier-owned output projection; `Mlp` refines that slice;
    /// `BodyMlp` owns a projection from the decoder body; the latent-skip variants
    /// add a direct latent projection to the refined shared slice. Meaningful only when
    /// [`fine_detail`](Self::fine_detail) is enabled.
    #[config(default = "DecoderFineDetailHead::Shared")]
    pub fine_detail_head: DecoderFineDetailHead,
    /// Mix gain in `[0, 1]` applied to the fixed noise-band carrier before the
    /// fine-detail residual is added. `1.0` (default) is the standard RAVE-lineage
    /// decoder. `0.0` bypasses the carrier so the fine-detail head is the sole
    /// waveform source (the raw-waveform decoder), which requires a non-`Disabled`
    /// [`fine_detail`](Self::fine_detail); intermediate values attenuate the noise
    /// texture without removing it. A filtered-noise carrier cannot preserve a
    /// coherent time-domain signal, so this exists to test and drive the fine-detail
    /// head as the deterministic-signal branch.
    #[config(default = 1.0)]
    pub noise_band_gain: f64,
}

mod topology;
