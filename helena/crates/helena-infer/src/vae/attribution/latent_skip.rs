use helena::Pcm;
use helena_model::DecoderBoundedLatentSkipGain;

/// Fine-detail counterfactual and exact waveform change from a decoder latent skip.
#[derive(Clone, Debug, PartialEq)]
pub struct VaeLatentSkipAttribution {
    fine_detail_without_latent_skip: Pcm,
    effect: Pcm,
    bounded: Option<VaeBoundedLatentSkipAttribution>,
}

impl VaeLatentSkipAttribution {
    pub(in crate::vae) fn new(
        fine_detail_without_latent_skip: Pcm,
        effect: Pcm,
        bounded: Option<VaeBoundedLatentSkipAttribution>,
    ) -> Self {
        Self {
            fine_detail_without_latent_skip,
            effect,
            bounded,
        }
    }

    /// Fine-detail waveform with the latent projection set to zero.
    pub fn fine_detail_without_latent_skip(&self) -> &Pcm {
        &self.fine_detail_without_latent_skip
    }

    /// Exact additive change from enabling the latent projection.
    pub fn effect(&self) -> &Pcm {
        &self.effect
    }

    /// Learned scalar gain, when this is a bounded latent-skip head.
    pub fn bounded_gain(&self) -> Option<VaeBoundedLatentSkipGain> {
        self.bounded
            .as_ref()
            .map(VaeBoundedLatentSkipAttribution::gain)
    }

    /// Learned gain and forced-gain effects for a bounded latent skip.
    pub fn bounded(&self) -> Option<&VaeBoundedLatentSkipAttribution> {
        self.bounded.as_ref()
    }
}

/// Learned gain and two-sided forced-gain effects for a bounded latent skip.
#[derive(Clone, Debug, PartialEq)]
pub struct VaeBoundedLatentSkipAttribution {
    gain: VaeBoundedLatentSkipGain,
    maximum: VaeBoundedLatentSkipCounterfactual,
    projection_decomposition: Option<VaeBoundedLatentSkipProjectionDecomposition>,
}

impl VaeBoundedLatentSkipAttribution {
    pub(in crate::vae) fn new(
        gain: VaeBoundedLatentSkipGain,
        maximum: VaeBoundedLatentSkipCounterfactual,
        projection_decomposition: Option<VaeBoundedLatentSkipProjectionDecomposition>,
    ) -> Self {
        Self {
            gain,
            maximum,
            projection_decomposition,
        }
    }

    /// Checkpoint gain paired with these counterfactual effects.
    pub const fn gain(&self) -> VaeBoundedLatentSkipGain {
        self.gain
    }

    /// Post-bound effect at the configured positive maximum gain.
    pub fn positive_maximum_effect(&self) -> &Pcm {
        self.maximum.positive_maximum_effect()
    }

    /// Post-bound effect at the configured negative maximum gain.
    pub fn negative_maximum_effect(&self) -> &Pcm {
        self.maximum.negative_maximum_effect()
    }

    /// Same-checkpoint effects from the projection's weight and bias components.
    pub fn projection_decomposition(&self) -> Option<&VaeBoundedLatentSkipProjectionDecomposition> {
        self.projection_decomposition.as_ref()
    }
}

/// Two-sided forced-gain effects for one projection parameter component.
#[derive(Clone, Debug, PartialEq)]
pub struct VaeBoundedLatentSkipCounterfactual {
    positive_maximum_effect: Pcm,
    negative_maximum_effect: Pcm,
}

impl VaeBoundedLatentSkipCounterfactual {
    pub(in crate::vae) fn new(positive_maximum_effect: Pcm, negative_maximum_effect: Pcm) -> Self {
        Self {
            positive_maximum_effect,
            negative_maximum_effect,
        }
    }

    /// Post-bound effect at the configured positive maximum gain.
    pub fn positive_maximum_effect(&self) -> &Pcm {
        &self.positive_maximum_effect
    }

    /// Post-bound effect at the configured negative maximum gain.
    pub fn negative_maximum_effect(&self) -> &Pcm {
        &self.negative_maximum_effect
    }
}

/// Counterfactuals for the trained projection weights and bias in isolation.
#[derive(Clone, Debug, PartialEq)]
pub struct VaeBoundedLatentSkipProjectionDecomposition {
    weight_only: VaeBoundedLatentSkipCounterfactual,
    temporally_centered_weight_only: VaeBoundedLatentSkipCounterfactual,
    bias_only: VaeBoundedLatentSkipCounterfactual,
}

impl VaeBoundedLatentSkipProjectionDecomposition {
    pub(in crate::vae) fn new(
        weight_only: VaeBoundedLatentSkipCounterfactual,
        temporally_centered_weight_only: VaeBoundedLatentSkipCounterfactual,
        bias_only: VaeBoundedLatentSkipCounterfactual,
    ) -> Self {
        Self {
            weight_only,
            temporally_centered_weight_only,
            bias_only,
        }
    }

    /// Effects from the trained projection weights with its bias excluded.
    pub fn weight_only(&self) -> &VaeBoundedLatentSkipCounterfactual {
        &self.weight_only
    }

    /// Effects from projection weights after centering each latent sequence in time.
    pub fn temporally_centered_weight_only(&self) -> &VaeBoundedLatentSkipCounterfactual {
        &self.temporally_centered_weight_only
    }

    /// Effects from the trained projection bias with its weights excluded.
    pub fn bias_only(&self) -> &VaeBoundedLatentSkipCounterfactual {
        &self.bias_only
    }
}

/// Host-side learned gain summary for a bounded latent-skip head.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct VaeBoundedLatentSkipGain {
    maximum_absolute: f64,
    effective: f64,
}

impl VaeBoundedLatentSkipGain {
    /// Configured maximum absolute gain.
    pub const fn maximum_absolute(self) -> f64 {
        self.maximum_absolute
    }

    /// Effective signed gain applied by the checkpoint's learned gate.
    pub const fn effective(self) -> f64 {
        self.effective
    }

    /// Absolute fraction of the configured gain range currently in use.
    pub fn absolute_fraction_of_maximum(self) -> f64 {
        self.effective.abs() / self.maximum_absolute
    }
}

impl From<DecoderBoundedLatentSkipGain> for VaeBoundedLatentSkipGain {
    fn from(gain: DecoderBoundedLatentSkipGain) -> Self {
        Self {
            maximum_absolute: gain.maximum_absolute().get(),
            effective: gain.effective(),
        }
    }
}
