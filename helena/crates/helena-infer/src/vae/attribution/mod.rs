use helena::Pcm;

mod energy;
mod film;
mod latent_skip;
mod stats;

pub use energy::{VaeEnergyEnvelopeChannelStats, VaeEnergyEnvelopeStats};
pub use film::{
    VaeDecoderBodyFilmAttribution, VaeDecoderBodyFilmModulationStats,
    VaeDecoderInputFilmAttribution, VaeDecoderInputFilmModulationStats, VaeFilmValueStats,
};
pub use latent_skip::{
    VaeBoundedLatentSkipAttribution, VaeBoundedLatentSkipCounterfactual, VaeBoundedLatentSkipGain,
    VaeBoundedLatentSkipProjectionDecomposition, VaeLatentSkipAttribution,
};
pub(super) use stats::{
    body_film_modulation_stats_batch, energy_envelope_stats_batch,
    input_film_modulation_stats_batch,
};

/// Final VAE decode plus the decoder strata that contributed to it.
#[derive(Clone, Debug, PartialEq)]
pub struct VaeDecodeAttribution {
    waveform: Pcm,
    carrier: Pcm,
    carrier_projection: VaeCarrierProjectionAttribution,
    fine_detail: Option<Pcm>,
    latent_skip: Option<VaeLatentSkipAttribution>,
    input_film: Option<VaeDecoderInputFilmAttribution>,
    body_film: Option<VaeDecoderBodyFilmAttribution>,
    energy_envelope: Option<VaeEnergyEnvelopeStats>,
}

pub(super) struct VaeDecodeAttributionParts {
    pub waveform: Pcm,
    pub carrier: Pcm,
    pub carrier_projection: VaeCarrierProjectionAttribution,
    pub fine_detail: Option<Pcm>,
    pub latent_skip: Option<VaeLatentSkipAttribution>,
    pub input_film: Option<VaeDecoderInputFilmAttribution>,
    pub body_film: Option<VaeDecoderBodyFilmAttribution>,
    pub energy_envelope: Option<VaeEnergyEnvelopeStats>,
}

impl From<VaeDecodeAttributionParts> for VaeDecodeAttribution {
    fn from(parts: VaeDecodeAttributionParts) -> Self {
        Self {
            waveform: parts.waveform,
            carrier: parts.carrier,
            carrier_projection: parts.carrier_projection,
            fine_detail: parts.fine_detail,
            latent_skip: parts.latent_skip,
            input_film: parts.input_film,
            body_film: parts.body_film,
            energy_envelope: parts.energy_envelope,
        }
    }
}

impl VaeDecodeAttribution {
    /// Final waveform, equal to the ordinary codec decode.
    pub fn waveform(&self) -> &Pcm {
        &self.waveform
    }

    /// Filtered-noise carrier contribution after carrier gain and energy envelope.
    pub fn carrier(&self) -> &Pcm {
        &self.carrier
    }

    /// Counterfactual carrier reads for the final shared projection.
    pub fn carrier_projection(&self) -> &VaeCarrierProjectionAttribution {
        &self.carrier_projection
    }

    /// Deterministic fine-detail contribution after energy envelope, when configured.
    pub fn fine_detail(&self) -> Option<&Pcm> {
        self.fine_detail.as_ref()
    }

    /// Post-bound latent-skip counterfactual, when configured.
    pub fn latent_skip(&self) -> Option<&VaeLatentSkipAttribution> {
        self.latent_skip.as_ref()
    }

    /// Decoder-input FiLM counterfactuals, when configured.
    pub fn input_film(&self) -> Option<&VaeDecoderInputFilmAttribution> {
        self.input_film.as_ref()
    }

    /// Post-upsampling decoder-body FiLM counterfactuals, when configured.
    pub fn body_film(&self) -> Option<&VaeDecoderBodyFilmAttribution> {
        self.body_film.as_ref()
    }

    /// Per-channel gain summary for the output-energy envelope, when configured.
    pub fn energy_envelope(&self) -> Option<&VaeEnergyEnvelopeStats> {
        self.energy_envelope.as_ref()
    }
}

/// Carrier waveforms produced by isolating the final shared projection's
/// trained weights and bias.
#[derive(Clone, Debug, PartialEq)]
pub struct VaeCarrierProjectionAttribution {
    weight_only: Pcm,
    temporally_centered_weight_only: Pcm,
    bias_only: Pcm,
}

impl VaeCarrierProjectionAttribution {
    pub(super) fn new(
        weight_only: Pcm,
        temporally_centered_weight_only: Pcm,
        bias_only: Pcm,
    ) -> Self {
        Self {
            weight_only,
            temporally_centered_weight_only,
            bias_only,
        }
    }

    /// Carrier with the final projection bias excluded.
    pub fn weight_only(&self) -> &Pcm {
        &self.weight_only
    }

    /// Carrier from weight-only logits after centering each body channel in time.
    pub fn temporally_centered_weight_only(&self) -> &Pcm {
        &self.temporally_centered_weight_only
    }

    /// Carrier from the final projection bias with its weights excluded.
    pub fn bias_only(&self) -> &Pcm {
        &self.bias_only
    }
}
