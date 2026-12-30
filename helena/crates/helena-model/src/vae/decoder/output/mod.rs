use crate::noiseband::NoiseBandSynth;
use crate::vae::waveform::bounded_phase_shuffle;
use burn::prelude::*;
use helena::{Error, Result};

/// Typed decoder output at the boundary between the learned decoder and synth
/// stage, carrying the decoder's named output *strata*.
///
/// The waveform is an **additive** superposition of individually renderable strata
/// (the stratum-solo structure the refoundation's `probe` doctrine wants for
/// per-stratum fidelity attribution):
///
/// * the filtered-noise **carrier** - the noise-band amplitudes through the fixed
///   synth, gain-scaled by `noise_band_gain` - see [`render_carrier`](Self::render_carrier);
/// * the optional deterministic **fine-detail** residual - see
///   [`render_fine_detail`](Self::render_fine_detail).
///
/// [`into_waveform`](Self::into_waveform) is their gain-weighted sum, optionally
/// scaled by a latent-conditioned output-energy envelope. Additivity remains exact:
/// `into_waveform == render_carrier + render_fine_detail` (with an absent stratum
/// contributing zero), and both solo renders include the same energy envelope. Soloing
/// a head is therefore rendering just that stratum as it contributes to the final
/// waveform, so an experiment can attribute reconstruction fidelity to the carrier
/// versus the residual head.
pub struct DecoderOutput {
    amplitudes: Tensor<3>,
    // Factorized rows have already been normalized within each channel.
    carrier_channels: Option<usize>,
    fine_detail: DecoderFineDetailOutput,
    energy_envelope: DecoderEnergyEnvelopeOutput,
    noise_band_gain: f64,
}

mod attribution;

pub(in crate::vae::decoder) use attribution::{BodyFilmOutputs, InputFilmOutputs};
pub use attribution::{
    DecoderAttributedOutput, DecoderBodyFilmAttribution, DecoderBoundedLatentSkipCounterfactual,
    DecoderBoundedLatentSkipProjectionDecomposition, DecoderCarrierProjectionAttribution,
    DecoderInputFilmAttribution, DecoderLatentSkipAblationOutput, DecoderLatentSkipAttribution,
};

impl DecoderOutput {
    pub(super) fn new(
        amplitudes: Tensor<3>,
        carrier_channels: Option<usize>,
        fine_detail: DecoderFineDetailOutput,
        energy_envelope: DecoderEnergyEnvelopeOutput,
        noise_band_gain: f64,
    ) -> Self {
        Self {
            amplitudes,
            carrier_channels,
            fine_detail,
            energy_envelope,
            noise_band_gain,
        }
    }

    /// Noise-band amplitudes `[batch, channels * bands, frames]`.
    pub fn amplitudes(&self) -> &Tensor<3> {
        &self.amplitudes
    }

    /// Optional deterministic fine-detail output.
    pub fn fine_detail(&self) -> &DecoderFineDetailOutput {
        &self.fine_detail
    }

    /// Optional latent-conditioned output-energy envelope.
    pub fn energy_envelope(&self) -> &DecoderEnergyEnvelopeOutput {
        &self.energy_envelope
    }

    /// Consume into the noise-band amplitudes.
    pub fn into_amplitudes(self) -> Tensor<3> {
        self.amplitudes
    }

    // Decoder outputs and their counterfactuals share one execution context.
    // A separately supplied synth may use a different hop or channel layout.
    fn validate_synth(&self, synth: &NoiseBandSynth) -> Result<()> {
        synth.validate_placement(&self.amplitudes, "decoder amplitudes")?;
        let [batch, rows, frames] = self.amplitudes.dims();
        // A zero-gain decoder can omit the carrier layout entirely.
        if self.noise_band_gain > 0.0 {
            if rows != synth.amplitude_channels() {
                return Err(Error::shape(
                    vec![batch, synth.amplitude_channels(), frames],
                    self.amplitudes.dims().to_vec(),
                ));
            }
            if let Some(channels) = self.carrier_channels
                && channels != synth.channels()
            {
                return Err(Error::validation(format!(
                    "shape_and_level carrier channels {channels} must equal synth channels {}",
                    synth.channels()
                )));
            }
        }
        if let DecoderFineDetailOutput::HarmonicSource {
            envelopes,
            partials,
            samples_per_frame,
            fundamental_hz,
            stretch,
            ..
        } = &self.fine_detail
        {
            if synth.channels().checked_mul(*partials) != Some(envelopes.dims()[1]) {
                return Err(Error::validation(
                    "harmonic envelope channels must match the synth",
                ));
            }
            super::DecoderFineDetailConfig::validate_harmonic_rate(
                *partials,
                *samples_per_frame,
                *fundamental_hz,
                *stretch,
                synth.hop(),
                synth.sample_rate(),
            )?;
        }
        if let Some(direct) = self.fine_detail.direct_waveform() {
            let samples = frames
                .checked_mul(synth.hop())
                .ok_or_else(|| Error::validation("decoder sample count overflows usize"))?;
            let expected = [batch, synth.channels(), samples];
            if direct.dims() != expected {
                return Err(Error::shape(expected.to_vec(), direct.dims().to_vec()));
            }
        }
        Ok(())
    }

    /// Render the filtered-noise **carrier** stratum in isolation: the noise-band
    /// amplitudes through the fixed synth, scaled by `noise_band_gain` and the
    /// optional output-energy envelope.
    /// `[batch, channels, samples]`.
    ///
    /// A gain of `0.0` returns silence (the carrier is bypassed - the raw-waveform
    /// decoder path), matching its contribution to [`into_waveform`](Self::into_waveform).
    /// Amplitudes are wrapped through [`NoiseBandSynth::band_amplitudes`], the one
    /// site that owns the channel/band row layout.
    pub fn render_carrier(&self, synth: &NoiseBandSynth) -> Result<Tensor<3>> {
        self.validate_synth(synth)?;
        render_carrier_amplitudes(
            synth,
            self.amplitudes.clone(),
            self.noise_band_gain,
            &self.energy_envelope,
        )
    }

    /// Render the deterministic **fine-detail** stratum in isolation, or `None` when
    /// no fine-detail branch is configured. `[batch, channels, samples]`.
    ///
    /// The `DirectWaveform` branch is already a bounded waveform residual; the
    /// `HarmonicSource` branch is rendered by the synth's deterministic oscillator
    /// bank. This is the residual's exact contribution to
    /// [`into_waveform`](Self::into_waveform).
    pub fn render_fine_detail(&self, synth: &NoiseBandSynth) -> Result<Option<Tensor<3>>> {
        self.validate_synth(synth)?;
        render_fine_detail_output(synth, &self.fine_detail, &self.energy_envelope)
    }

    /// Synthesize the final waveform: the gain-weighted **sum** of the carrier and
    /// fine-detail strata, `render_carrier + render_fine_detail` exactly (an absent
    /// residual contributes zero).
    ///
    /// A gain of `0.0` bypasses the carrier entirely, so the fine-detail head is the
    /// sole source (the raw-waveform decoder path). A validated [`super::DecoderConfig`]
    /// guarantees a non-disabled fine-detail branch in that case, so the residual is
    /// always present when the carrier is dropped.
    pub fn into_waveform(self, synth: &NoiseBandSynth) -> Result<Tensor<3>> {
        self.validate_synth(synth)?;
        let Self {
            amplitudes,
            fine_detail,
            energy_envelope,
            noise_band_gain,
            ..
        } = self;
        let residual = match fine_detail {
            DecoderFineDetailOutput::Disabled => None,
            DecoderFineDetailOutput::DirectWaveform { residual } => Some(residual),
            DecoderFineDetailOutput::HarmonicSource {
                envelopes,
                partials,
                fundamental_hz,
                stretch,
                max_abs,
                ..
            } => Some(synth.harmonic_residual(
                envelopes,
                partials,
                fundamental_hz,
                stretch,
                max_abs,
            )?),
        };
        // Gain is validated into `[0, 1]`, so `<= 0.0` is exactly the bypass case and
        // `>= 1.0` is exactly the identity case (kept op-free for a bit-identical default).
        if noise_band_gain <= 0.0 {
            let waveform = residual
                .expect("validated config: noise_band_gain == 0 requires a fine-detail branch");
            return apply_energy_envelope(synth, waveform, &energy_envelope);
        }
        let carrier = synth.forward(synth.band_amplitudes(amplitudes)?)?;
        let carrier = if noise_band_gain >= 1.0 {
            carrier
        } else {
            carrier.mul_scalar(noise_band_gain)
        };
        match residual {
            Some(residual) => apply_energy_envelope(synth, carrier + residual, &energy_envelope),
            None => apply_energy_envelope(synth, carrier, &energy_envelope),
        }
    }
}

fn render_carrier_amplitudes(
    synth: &NoiseBandSynth,
    amplitudes: Tensor<3>,
    noise_band_gain: f64,
    energy_envelope: &DecoderEnergyEnvelopeOutput,
) -> Result<Tensor<3>> {
    if noise_band_gain <= 0.0 {
        return synth.silent_carrier(&amplitudes);
    }
    let carrier = synth.forward(synth.band_amplitudes(amplitudes)?)?;
    let carrier = if noise_band_gain >= 1.0 {
        carrier
    } else {
        carrier.mul_scalar(noise_band_gain)
    };
    apply_energy_envelope(synth, carrier, energy_envelope)
}

fn render_fine_detail_output(
    synth: &NoiseBandSynth,
    fine_detail: &DecoderFineDetailOutput,
    energy_envelope: &DecoderEnergyEnvelopeOutput,
) -> Result<Option<Tensor<3>>> {
    let residual = match fine_detail {
        DecoderFineDetailOutput::Disabled => None,
        DecoderFineDetailOutput::DirectWaveform { residual } => Some(residual.clone()),
        DecoderFineDetailOutput::HarmonicSource {
            envelopes,
            partials,
            fundamental_hz,
            stretch,
            max_abs,
            ..
        } => Some(synth.harmonic_residual(
            envelopes.clone(),
            *partials,
            *fundamental_hz,
            *stretch,
            *max_abs,
        )?),
    };
    residual
        .map(|waveform| apply_energy_envelope(synth, waveform, energy_envelope))
        .transpose()
}

fn apply_energy_envelope(
    synth: &NoiseBandSynth,
    waveform: Tensor<3>,
    energy: &DecoderEnergyEnvelopeOutput,
) -> Result<Tensor<3>> {
    Ok(match energy {
        DecoderEnergyEnvelopeOutput::Disabled => waveform,
        DecoderEnergyEnvelopeOutput::PerChannel { gains } => {
            waveform.mul(synth.upsample_channel_envelope(gains.clone())?)
        }
    })
}

/// Optional fine-detail tensor emitted by [`DecoderOutput`].
pub enum DecoderFineDetailOutput {
    /// No direct waveform branch.
    Disabled,
    /// Bounded waveform residual `[batch, channels, samples]`.
    DirectWaveform { residual: Tensor<3> },
    /// Frame-rate harmonic envelope logits `[batch, channels * partials, frames]`.
    HarmonicSource {
        envelopes: Tensor<3>,
        partials: usize,
        samples_per_frame: usize,
        fundamental_hz: f64,
        stretch: f64,
        max_abs: f64,
    },
}

impl DecoderFineDetailOutput {
    /// Whether this output carries no fine-detail residual.
    pub const fn is_disabled(&self) -> bool {
        matches!(self, Self::Disabled)
    }

    /// Borrow the direct waveform residual when present.
    pub fn direct_waveform(&self) -> Option<&Tensor<3>> {
        match self {
            Self::Disabled => None,
            Self::DirectWaveform { residual } => Some(residual),
            Self::HarmonicSource { .. } => None,
        }
    }

    /// Borrow the harmonic envelope logits when present.
    pub fn harmonic_source(&self) -> Option<&Tensor<3>> {
        match self {
            Self::HarmonicSource { envelopes, .. } => Some(envelopes),
            Self::Disabled | Self::DirectWaveform { .. } => None,
        }
    }
}

/// Optional output-energy tensor emitted by [`DecoderOutput`].
#[allow(
    clippy::large_enum_variant,
    reason = "Keep the gain tensor inline to avoid a heap allocation per decoder push"
)]
pub enum DecoderEnergyEnvelopeOutput {
    /// No output-energy envelope.
    Disabled,
    /// Positive frame-rate gains `[batch, channels, frames]`.
    PerChannel { gains: Tensor<3> },
}

impl DecoderEnergyEnvelopeOutput {
    /// Whether this output carries no energy envelope.
    pub const fn is_disabled(&self) -> bool {
        matches!(self, Self::Disabled)
    }

    /// Borrow the per-channel gains when present.
    pub fn per_channel(&self) -> Option<&Tensor<3>> {
        match self {
            Self::Disabled => None,
            Self::PerChannel { gains } => Some(gains),
        }
    }
}

pub(super) struct BoundedMaximumGainFineDetail {
    positive: DecoderFineDetailOutput,
    negative: DecoderFineDetailOutput,
}

impl BoundedMaximumGainFineDetail {
    pub(super) fn new(
        positive: DecoderFineDetailOutput,
        negative: DecoderFineDetailOutput,
    ) -> Self {
        Self { positive, negative }
    }
}

pub(super) struct BoundedProjectionDecompositionFineDetail {
    weight_only: BoundedMaximumGainFineDetail,
    temporally_centered_weight_only: BoundedMaximumGainFineDetail,
    bias_only: BoundedMaximumGainFineDetail,
}

impl BoundedProjectionDecompositionFineDetail {
    pub(super) fn new(
        weight_only: BoundedMaximumGainFineDetail,
        temporally_centered_weight_only: BoundedMaximumGainFineDetail,
        bias_only: BoundedMaximumGainFineDetail,
    ) -> Self {
        Self {
            weight_only,
            temporally_centered_weight_only,
            bias_only,
        }
    }
}

pub(super) struct FineDetailOutputs {
    combined: DecoderFineDetailOutput,
    latent_skip: Option<LatentSkipFineDetail>,
}

pub(super) struct CarrierProjectionOutputs {
    weight_only: Tensor<3>,
    temporally_centered_weight_only: Tensor<3>,
    bias_only: Tensor<3>,
}

impl CarrierProjectionOutputs {
    pub(super) fn new(
        weight_only: Tensor<3>,
        temporally_centered_weight_only: Tensor<3>,
        bias_only: Tensor<3>,
    ) -> Self {
        Self {
            weight_only,
            temporally_centered_weight_only,
            bias_only,
        }
    }
}

impl FineDetailOutputs {
    pub(super) fn new(
        combined: DecoderFineDetailOutput,
        latent_skip: Option<LatentSkipFineDetail>,
    ) -> Self {
        Self {
            combined,
            latent_skip,
        }
    }

    pub(super) fn disabled() -> Self {
        Self::new(DecoderFineDetailOutput::Disabled, None)
    }

    pub(super) fn into_parts(self) -> (DecoderFineDetailOutput, Option<LatentSkipFineDetail>) {
        (self.combined, self.latent_skip)
    }
}

pub(super) struct LatentSkipFineDetail {
    pub(super) without: DecoderFineDetailOutput,
    pub(super) forced_gain: Option<Box<ForcedGainFineDetail>>,
}

pub(super) struct ForcedGainFineDetail {
    pub(super) maximum: BoundedMaximumGainFineDetail,
    pub(super) projection_decomposition: Option<BoundedProjectionDecompositionFineDetail>,
}

pub(super) fn direct_waveform_output(
    logits: Tensor<3>,
    batch: usize,
    channels: usize,
    frames: usize,
    samples_per_frame: usize,
    max_abs: f64,
) -> DecoderFineDetailOutput {
    let residual = bounded_phase_shuffle(logits, channels, samples_per_frame, max_abs);
    debug_assert_eq!(
        residual.dims(),
        [batch, channels, frames * samples_per_frame]
    );
    DecoderFineDetailOutput::DirectWaveform { residual }
}
