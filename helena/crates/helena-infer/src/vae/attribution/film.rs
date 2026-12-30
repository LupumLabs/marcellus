use helena::Pcm;

/// Same-checkpoint waveform and body-feature attribution for decoder-body FiLM.
#[derive(Clone, Debug, PartialEq)]
pub struct VaeDecoderBodyFilmAttribution {
    waveform_without_body_film: Pcm,
    waveform_with_zero_conditioning: Pcm,
    total_effect: Pcm,
    zero_conditioning_effect: Pcm,
    feature_effect: Pcm,
    modulation: VaeDecoderBodyFilmModulationStats,
}

impl VaeDecoderBodyFilmAttribution {
    pub(in crate::vae) fn new(
        waveform_without_body_film: Pcm,
        waveform_with_zero_conditioning: Pcm,
        total_effect: Pcm,
        zero_conditioning_effect: Pcm,
        feature_effect: Pcm,
        modulation: VaeDecoderBodyFilmModulationStats,
    ) -> Self {
        Self {
            waveform_without_body_film,
            waveform_with_zero_conditioning,
            total_effect,
            zero_conditioning_effect,
            feature_effect,
            modulation,
        }
    }

    /// Decoded waveform with body FiLM replaced by the identity transform.
    pub fn waveform_without_body_film(&self) -> &Pcm {
        &self.waveform_without_body_film
    }

    /// Decoded waveform with zero-valued features applied through body FiLM.
    pub fn waveform_with_zero_conditioning(&self) -> &Pcm {
        &self.waveform_with_zero_conditioning
    }

    /// Exact waveform change from the trained FiLM transform.
    pub fn total_effect(&self) -> &Pcm {
        &self.total_effect
    }

    /// Waveform change caused by the response to zero-valued features.
    pub fn zero_conditioning_effect(&self) -> &Pcm {
        &self.zero_conditioning_effect
    }

    /// Exact waveform change from the provided features beyond the
    /// zero-conditioning response.
    pub fn feature_effect(&self) -> &Pcm {
        &self.feature_effect
    }

    /// Bounded modulation statistics at the decoder body/head boundary.
    pub const fn modulation(&self) -> &VaeDecoderBodyFilmModulationStats {
        &self.modulation
    }
}

/// Per-window summary of bounded decoder-body FiLM scale and shift values.
#[derive(Clone, Debug, PartialEq)]
pub struct VaeDecoderBodyFilmModulationStats {
    pub(super) body_channels: usize,
    pub(super) frames: usize,
    pub(super) scale_delta: VaeFilmValueStats,
    pub(super) shift: VaeFilmValueStats,
    pub(super) zero_conditioning_scale_delta: VaeFilmValueStats,
    pub(super) zero_conditioning_shift: VaeFilmValueStats,
    pub(super) feature_scale_delta: VaeFilmValueStats,
    pub(super) feature_shift: VaeFilmValueStats,
}

impl VaeDecoderBodyFilmModulationStats {
    /// Number of modulated decoder body channels.
    pub const fn body_channels(&self) -> usize {
        self.body_channels
    }

    /// Number of post-upsampling frames summarized.
    pub const fn frames(&self) -> usize {
        self.frames
    }

    /// Scale delta for the provided features.
    pub const fn scale_delta(&self) -> VaeFilmValueStats {
        self.scale_delta
    }

    /// Shift for the provided features.
    pub const fn shift(&self) -> VaeFilmValueStats {
        self.shift
    }

    /// Scale delta for zero-valued features.
    pub const fn zero_conditioning_scale_delta(&self) -> VaeFilmValueStats {
        self.zero_conditioning_scale_delta
    }

    /// Shift for zero-valued features.
    pub const fn zero_conditioning_shift(&self) -> VaeFilmValueStats {
        self.zero_conditioning_shift
    }

    /// Feature-dependent scale delta after removing the zero-feature response.
    pub const fn feature_scale_delta(&self) -> VaeFilmValueStats {
        self.feature_scale_delta
    }

    /// Feature-dependent shift after removing the zero-feature response.
    pub const fn feature_shift(&self) -> VaeFilmValueStats {
        self.feature_shift
    }
}

/// Same-checkpoint waveform and latent-space attribution for decoder-input FiLM.
#[derive(Clone, Debug, PartialEq)]
pub struct VaeDecoderInputFilmAttribution {
    waveform_without_input_film: Pcm,
    waveform_with_zero_conditioning: Pcm,
    total_effect: Pcm,
    zero_conditioning_effect: Pcm,
    feature_effect: Pcm,
    modulation: VaeDecoderInputFilmModulationStats,
}

impl VaeDecoderInputFilmAttribution {
    pub(in crate::vae) fn new(
        waveform_without_input_film: Pcm,
        waveform_with_zero_conditioning: Pcm,
        total_effect: Pcm,
        zero_conditioning_effect: Pcm,
        feature_effect: Pcm,
        modulation: VaeDecoderInputFilmModulationStats,
    ) -> Self {
        Self {
            waveform_without_input_film,
            waveform_with_zero_conditioning,
            total_effect,
            zero_conditioning_effect,
            feature_effect,
            modulation,
        }
    }

    /// Decoded waveform with FiLM replaced by the identity transform.
    pub fn waveform_without_input_film(&self) -> &Pcm {
        &self.waveform_without_input_film
    }

    /// Decoded waveform with zero-valued features applied through input FiLM.
    pub fn waveform_with_zero_conditioning(&self) -> &Pcm {
        &self.waveform_with_zero_conditioning
    }

    /// Exact waveform change from the trained FiLM transform.
    pub fn total_effect(&self) -> &Pcm {
        &self.total_effect
    }

    /// Waveform change caused by the response to zero-valued features.
    pub fn zero_conditioning_effect(&self) -> &Pcm {
        &self.zero_conditioning_effect
    }

    /// Exact waveform change from the provided features beyond the
    /// zero-conditioning response.
    pub fn feature_effect(&self) -> &Pcm {
        &self.feature_effect
    }

    /// Bounded modulation statistics at the decoder latent boundary.
    pub const fn modulation(&self) -> &VaeDecoderInputFilmModulationStats {
        &self.modulation
    }
}

/// Per-window summary of bounded decoder-input FiLM scale and shift values.
#[derive(Clone, Debug, PartialEq)]
pub struct VaeDecoderInputFilmModulationStats {
    pub(super) latent_dim: usize,
    pub(super) frames: usize,
    pub(super) scale_delta: VaeFilmValueStats,
    pub(super) shift: VaeFilmValueStats,
    pub(super) zero_conditioning_scale_delta: VaeFilmValueStats,
    pub(super) zero_conditioning_shift: VaeFilmValueStats,
    pub(super) feature_scale_delta: VaeFilmValueStats,
    pub(super) feature_shift: VaeFilmValueStats,
}

impl VaeDecoderInputFilmModulationStats {
    /// Number of modulated latent channels.
    pub const fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    /// Number of latent-rate frames summarized.
    pub const fn frames(&self) -> usize {
        self.frames
    }

    /// Scale delta for the provided features.
    pub const fn scale_delta(&self) -> VaeFilmValueStats {
        self.scale_delta
    }

    /// Shift for the provided features.
    pub const fn shift(&self) -> VaeFilmValueStats {
        self.shift
    }

    /// Scale delta for zero-valued features.
    pub const fn zero_conditioning_scale_delta(&self) -> VaeFilmValueStats {
        self.zero_conditioning_scale_delta
    }

    /// Shift for zero-valued features.
    pub const fn zero_conditioning_shift(&self) -> VaeFilmValueStats {
        self.zero_conditioning_shift
    }

    /// Difference between provided-feature and zero-feature scale deltas.
    pub const fn feature_scale_delta(&self) -> VaeFilmValueStats {
        self.feature_scale_delta
    }

    /// Difference between provided-feature and zero-feature shifts.
    pub const fn feature_shift(&self) -> VaeFilmValueStats {
        self.feature_shift
    }
}

/// Finite summary for one bounded FiLM value family.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct VaeFilmValueStats {
    pub(super) min: f64,
    pub(super) mean: f64,
    pub(super) max: f64,
    pub(super) rms: f64,
}

impl VaeFilmValueStats {
    /// Minimum value over latent channels and frames.
    pub const fn min(self) -> f64 {
        self.min
    }

    /// Arithmetic mean over latent channels and frames.
    pub const fn mean(self) -> f64 {
        self.mean
    }

    /// Maximum value over latent channels and frames.
    pub const fn max(self) -> f64 {
        self.max
    }

    /// Root-mean-square magnitude over latent channels and frames.
    pub const fn rms(self) -> f64 {
        self.rms
    }
}
