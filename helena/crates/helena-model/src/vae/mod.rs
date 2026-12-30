//! Causal continuous-latent VAE backbone (RAVE-lineage).
//!
//! The streaming-synthesis engine of the `SYNTH~1` epic: a causal autoencoder
//! whose latent is a live control surface for smooth timbre morphing. It composes
//! the [`causal`](crate::causal) convolution family (stride-1 residual, strided
//! downsampling, sub-pixel upsampling) and the [`noiseband`](crate::noiseband)
//! filtered-noise decoder output stage, with optional bounded direct-waveform and
//! harmonic-source residual branches plus a latent-conditioned output-energy envelope,
//! into an encoder/decoder pair, all under the one streaming-equivalence invariant those
//! primitives provide.
//!
//! Today this module owns the shared [`CausalResBlock`] RAVE residual unit, the
//! config-driven causal [`Encoder`] (`SYNTH-4c`): a waveform-to-latent-posterior
//! stack of residual units between strided downsamplers ending in the posterior
//! `(mean, logvar)` head it returns as a [`Posterior`], and the mirror-image causal
//! [`Decoder`] (`SYNTH-4d`): a latent-to-decoder-output stack of residual units
//! between sub-pixel upsamplers, whose fixed [`noiseband`](crate::noiseband) stage
//! turns amplitudes into the texture substrate, whose optional fine-detail branches can
//! add bounded deterministic residuals, and whose optional energy envelope can scale
//! the rendered output per channel from the latent. The [`Vae`] composite (`SYNTH-4d`)
//! closes the loop: it reparameterizes the [`Posterior`] (`z = µ + σε` when training,
//! `µ` at inference) and pipes encode → sample → decode → synth into a working
//! autoencoder.
//!
//! See the `mod.adoc` design note in this directory for why the residual unit
//! carries no activation-time normalization, how the encoder's
//! multiple-of-total-stride streaming contract subsumes the per-stage ones, and
//! why the decoder carries no such constraint, and
//! `todos.adoc` `SYNTH~1` for the epic context.

/// Cap on the number of resampling stages in an [`Encoder`]/[`Decoder`]; bounds the
/// stack depth. Shared so the two mirror-image configs cannot drift apart.
const MAX_STAGES: usize = 16;
/// Residual units per rate. Mirrors the independently bounded residual decoder.
const MAX_DILATIONS_PER_STAGE: usize = 16;
/// Cap on the total resample factor (product of the per-stage ratios): the
/// encoder's decimation or the decoder's upsampling. Bounds overflow, and for the
/// encoder doubles as the minimum streaming block size. Shared by both configs.
const MAX_TOTAL_RESAMPLE: usize = 1 << 16;
/// Maximum raw learned `f32` payload across one VAE encoder and decoder.
///
/// This bounds model construction before device allocation. Runtime peak memory
/// can be higher because backends may retain transformed weights and workspace.
const MAX_VAE_PARAMETER_ELEMENTS: usize = 64 << 20;

fn validate_parameter_elements(label: &str, elements: usize) -> helena::Result<()> {
    if elements > MAX_VAE_PARAMETER_ELEMENTS {
        return Err(helena::Error::validation(format!(
            "{label} declares {elements} learned f32 parameters; limit is {MAX_VAE_PARAMETER_ELEMENTS}"
        )));
    }
    Ok(())
}

fn add_parameter_elements(
    total: &mut usize,
    elements: Option<usize>,
    label: &str,
) -> helena::Result<()> {
    let elements = elements
        .ok_or_else(|| helena::Error::validation(format!("{label} parameter count overflowed")))?;
    *total = total
        .checked_add(elements)
        .ok_or_else(|| helena::Error::validation(format!("{label} parameter count overflowed")))?;
    Ok(())
}

mod checkpoint;
mod composite;
mod conditioning;
mod decoder;
mod encoder;
mod params;
mod regularization;
mod resblock;
mod residual_checkpoint;
mod residual_decoder;
mod waveform;

pub use checkpoint::{
    VAE_META_FILE, VAE_SIDECAR_SCHEMA, VaeBetaSchedule, VaeCheckpointMeta, load_vae,
    load_vae_with_weights_fingerprint,
};
pub use composite::{Vae, VaeConfig};
pub use conditioning::{VaeConditioningConfig, VaeFrameConditioning};
pub use decoder::{
    Decoder, DecoderAmplitudeActivation, DecoderAttributedOutput, DecoderBodyFilmAttribution,
    DecoderBodyFilmModulation, DecoderBoundedLatentSkipCounterfactual,
    DecoderBoundedLatentSkipGain, DecoderBoundedLatentSkipProjectionDecomposition, DecoderCache,
    DecoderCarrierConfig, DecoderCarrierLevel, DecoderCarrierProjectionAttribution, DecoderConfig,
    DecoderEnergyEnvelopeConfig, DecoderEnergyEnvelopeOutput, DecoderFineDetailConfig,
    DecoderFineDetailHead, DecoderFineDetailOutput, DecoderInput, DecoderInputFilmAttribution,
    DecoderInputFilmModulation, DecoderLatentSkipAblationOutput, DecoderLatentSkipAttribution,
    DecoderLatentSkipGain, DecoderOutput, DecoderStageConfig, FineDetailMlp,
};
pub use encoder::{
    Encoder, EncoderCache, EncoderConfig, EncoderLatentLayout, EncoderStageConfig, Posterior,
};
pub use params::VaeParams;
pub use regularization::{
    MAX_LOGVAR_CLAMP_BOUND, MIN_LOGVAR_CLAMP_BOUND, VaeFreeBits, VaeLatentSpread, VaeLogvarClamp,
    deserialize_present_logvar_clamp,
};
pub use resblock::{CausalResBlock, CausalResBlockCache, CausalResBlockConfig};
pub use residual_checkpoint::{
    RESIDUAL_PROBE_META_FILE, RESIDUAL_PROBE_SIDECAR_SCHEMA, ResidualProbeCheckpointMeta,
    load_residual_probe,
};
pub use residual_decoder::{
    CausalResidualAttribution, CausalResidualDecoder, CausalResidualDecoderCache,
    CausalResidualDecoderConfig, CausalResidualDecoderStageConfig, ResidualMaximumAmplitude,
};

#[cfg(test)]
mod tests;
