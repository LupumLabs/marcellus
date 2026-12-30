use helena::{Error, Result};
use serde::{Deserialize, Serialize};

const MAX_FINE_DETAIL_ABS: f64 = 1.0;
const MAX_FINE_DETAIL_PARTIALS: usize = 128;
const MAX_HARMONIC_STRETCH: f64 = 4.0;
const MAX_LATENT_SKIP_GAIN: f64 = 1.0;
/// Cap on the pointwise-conv depth of a dedicated fine-detail refiner.
const MAX_FINE_DETAIL_MLP_LAYERS: usize = 8;

/// Optional deterministic fine-detail branch emitted by the decoder head.
///
/// `Disabled` preserves the original filtered-noise-only output. `DirectWaveform`
/// reserves an additional `channels * samples_per_frame` head slice, applies a
/// bounded `tanh`, then phase-shuffles it into a waveform residual.
/// `HarmonicSource` reserves `channels * partials` frame-rate envelope logits and
/// lets the fixed synth render them against a deterministic oscillator bank.
/// [`VaeConfig`](super::super::super::VaeConfig) validates the cross-boundary channel,
/// hop, and Nyquist invariants before any training or checkpoint reload uses a branch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
pub enum DecoderFineDetailConfig {
    /// No direct waveform branch; the decoder emits only noise-band amplitudes.
    #[default]
    Disabled,
    /// A bounded direct waveform residual at the synth's audio rate.
    DirectWaveform {
        /// Output channel count; must equal the synth's channel count.
        channels: usize,
        /// Residual samples per amplitude frame; must equal the synth hop.
        samples_per_frame: usize,
        /// Absolute residual cap after `tanh`; must be in `(0, 1]`.
        max_abs: f64,
    },
    /// A bounded deterministic harmonic residual at the synth's audio rate.
    /// Requested and f32 oscillator frequencies must be below Nyquist.
    /// Rendering requires F32 or F64 device precision.
    HarmonicSource {
        /// Output channel count; must equal the synth's channel count.
        channels: usize,
        /// Harmonic oscillator count per channel.
        partials: usize,
        /// Residual samples per amplitude frame; must equal the synth hop.
        samples_per_frame: usize,
        /// Frequency of the first partial in Hz.
        fundamental_hz: f64,
        /// Partial spacing exponent: `1.0` is harmonic, larger values stretch upward.
        stretch: f64,
        /// Absolute residual cap after summing partials; must be in `(0, 1]`.
        max_abs: f64,
    },
}

impl DecoderFineDetailConfig {
    /// Disabled fine-detail branch.
    pub const fn disabled() -> Self {
        Self::Disabled
    }

    /// Direct waveform residual branch.
    pub const fn direct_waveform(channels: usize, samples_per_frame: usize, max_abs: f64) -> Self {
        Self::DirectWaveform {
            channels,
            samples_per_frame,
            max_abs,
        }
    }

    /// Deterministic harmonic residual branch.
    pub const fn harmonic_source(
        channels: usize,
        partials: usize,
        samples_per_frame: usize,
        fundamental_hz: f64,
        stretch: f64,
        max_abs: f64,
    ) -> Self {
        Self::HarmonicSource {
            channels,
            partials,
            samples_per_frame,
            fundamental_hz,
            stretch,
            max_abs,
        }
    }

    /// Whether the fine-detail branch is disabled.
    pub const fn is_disabled(self) -> bool {
        matches!(self, Self::Disabled)
    }

    /// Extra head channels required by this branch, saturating for unchecked configs.
    pub fn head_channels(self) -> usize {
        match self {
            Self::Disabled => 0,
            Self::DirectWaveform {
                channels,
                samples_per_frame,
                ..
            } => channels.saturating_mul(samples_per_frame),
            Self::HarmonicSource {
                channels, partials, ..
            } => channels.saturating_mul(partials),
        }
    }

    pub(super) fn checked_head_channels(self) -> Option<usize> {
        match self {
            Self::Disabled => Some(0),
            Self::DirectWaveform {
                channels,
                samples_per_frame,
                ..
            } => channels.checked_mul(samples_per_frame),
            Self::HarmonicSource {
                channels, partials, ..
            } => channels.checked_mul(partials),
        }
    }

    /// Highest oscillator frequency requested by a harmonic branch.
    pub fn highest_harmonic_hz(self) -> Option<f64> {
        match self {
            Self::HarmonicSource {
                partials,
                fundamental_hz,
                stretch,
                ..
            } => Self::highest_partial_hz(partials, fundamental_hz, stretch),
            Self::Disabled | Self::DirectWaveform { .. } => None,
        }
    }

    fn highest_partial_hz(partials: usize, fundamental_hz: f64, stretch: f64) -> Option<f64> {
        let hz = fundamental_hz * (partials as f64).powf(stretch);
        hz.is_finite().then_some(hz)
    }

    pub(in crate::vae) fn validate_harmonic_rate(
        partials: usize,
        samples_per_frame: usize,
        fundamental_hz: f64,
        stretch: f64,
        synth_hop: usize,
        synth_sample_rate: u32,
    ) -> Result<()> {
        if samples_per_frame != synth_hop {
            return Err(Error::validation(format!(
                "harmonic source fine_detail samples_per_frame {samples_per_frame} \
                 must equal synth hop {synth_hop} so the residual and noise synth have the \
                 same sample length"
            )));
        }
        let highest =
            Self::highest_partial_hz(partials, fundamental_hz, stretch).ok_or_else(|| {
                Error::validation(
                    "harmonic source fine_detail highest partial frequency overflows f64",
                )
            })?;
        let nyquist = synth_sample_rate as f64 / 2.0;
        // The oscillator bank uploads f32 frequencies even on an F64 device.
        let oscillator = f64::from(highest as f32);
        if highest >= nyquist || oscillator >= nyquist {
            return Err(Error::validation(format!(
                "harmonic source fine_detail highest partial {highest} Hz and its f32 \
                 oscillator {oscillator} Hz must be below synth Nyquist {nyquist} Hz"
            )));
        }
        Ok(())
    }

    /// Check the branch's own shape and bounded-output invariants. Composition
    /// and standalone rendering also validate playback against the synth.
    pub fn validate(self) -> Result<()> {
        match self {
            Self::Disabled => Ok(()),
            Self::DirectWaveform {
                channels,
                samples_per_frame,
                max_abs,
            } => {
                if channels == 0 || samples_per_frame == 0 {
                    return Err(Error::validation(
                        "direct waveform fine_detail needs positive channels and samples_per_frame",
                    ));
                }
                if !max_abs.is_finite() || max_abs <= 0.0 || max_abs > MAX_FINE_DETAIL_ABS {
                    return Err(Error::validation(format!(
                        "direct waveform fine_detail max_abs must be finite and in (0, {MAX_FINE_DETAIL_ABS}]"
                    )));
                }
                self.checked_head_channels().ok_or_else(|| {
                    Error::validation(
                        "direct waveform fine_detail channels * samples_per_frame overflows usize",
                    )
                })?;
                Ok(())
            }
            Self::HarmonicSource {
                channels,
                partials,
                samples_per_frame,
                fundamental_hz,
                stretch,
                max_abs,
            } => {
                if channels == 0 || samples_per_frame == 0 {
                    return Err(Error::validation(
                        "harmonic source fine_detail needs positive channels and samples_per_frame",
                    ));
                }
                if partials == 0 || partials > MAX_FINE_DETAIL_PARTIALS {
                    return Err(Error::validation(format!(
                        "harmonic source fine_detail partials must be in 1..={MAX_FINE_DETAIL_PARTIALS}"
                    )));
                }
                if !fundamental_hz.is_finite() || fundamental_hz <= 0.0 {
                    return Err(Error::validation(
                        "harmonic source fine_detail fundamental_hz must be finite and positive",
                    ));
                }
                if !stretch.is_finite() || stretch <= 0.0 || stretch > MAX_HARMONIC_STRETCH {
                    return Err(Error::validation(format!(
                        "harmonic source fine_detail stretch must be finite and in (0, {MAX_HARMONIC_STRETCH}]"
                    )));
                }
                if !max_abs.is_finite() || max_abs <= 0.0 || max_abs > MAX_FINE_DETAIL_ABS {
                    return Err(Error::validation(format!(
                        "harmonic source fine_detail max_abs must be finite and in (0, {MAX_FINE_DETAIL_ABS}]"
                    )));
                }
                self.checked_head_channels().ok_or_else(|| {
                    Error::validation(
                        "harmonic source fine_detail channels * partials overflows usize",
                    )
                })?;
                self.highest_harmonic_hz().ok_or_else(|| {
                    Error::validation(
                        "harmonic source fine_detail highest partial frequency overflows f64",
                    )
                })?;
                Ok(())
            }
        }
    }
}

/// How the decoder produces the fine-detail residual logits.
///
/// `Shared` (the default) reads them as a slice of the carrier-owned output
/// projection. `Mlp` adds nonlinear capacity after that same compressed slice.
/// `BodyMlp` owns the projection from the decoder body's final features, so carrier
/// logits cannot become an information bottleneck for the residual. `LatentSkipMlp`
/// adds an unrestricted direct latent projection to the refined shared logits.
/// `IdentityLatentSkipMlp` has the same topology but starts that projection at zero,
/// preserving the `Mlp` function until optimization learns a contribution.
/// `BoundedLatentSkipMlp` instead starts a signed scalar gate at zero and bounds
/// both the projected logits and effective gain, preserving `Mlp` while leaving the
/// gate trainable on the first step. `BiasFreeBoundedLatentSkipMlp` additionally
/// removes the direct projection's input-independent parameter.
/// `PhaseExpandedBoundedLatentSkipMlp` projects distinct logits for each ordered
/// output frame rather than repeating one latent-rate projection. All dedicated
/// layers are pointwise (kernel 1), adding no temporal context or streaming state.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
pub enum DecoderFineDetailHead {
    /// Fine-detail logits are a linear slice of the shared amplitude head.
    #[default]
    Shared,
    /// A dedicated pointwise MLP refines the fine-detail logits in place, mapping the
    /// fine-detail slice width in and out with `silu` between layers.
    Mlp {
        /// Hidden widths of the refiner. Non-empty, so the stack always inserts at
        /// least one `silu`: an empty stack composes to a single linear map,
        /// indistinguishable from `Shared`.
        hidden: Vec<usize>,
    },
    /// A dedicated pointwise MLP projects directly from the decoder body's final
    /// feature width to the fine-detail width. The shared output projection omits
    /// the fine-detail slice in this state.
    BodyMlp {
        /// Hidden widths of the dedicated projection. Non-empty, so the branch has
        /// at least one nonlinear layer before its output projection.
        hidden: Vec<usize>,
    },
    /// Refine the shared fine-detail slice, then add a pointwise projection of the
    /// raw decoder latent repeated to the output-frame rate. This preserves the
    /// historical unrestricted initializer and weight-normalization policy.
    LatentSkipMlp {
        /// Hidden widths of the shared-slice refiner. The latent skip remains one
        /// linear projection so this variant isolates information access.
        hidden: Vec<usize>,
    },
    /// Refine the shared fine-detail slice, then add a zero-initialized pointwise
    /// projection of the raw decoder latent repeated to the output-frame rate.
    IdentityLatentSkipMlp {
        /// Hidden widths of the shared-slice refiner. The latent skip remains one
        /// raw linear projection so it can learn directly away from zero.
        hidden: Vec<usize>,
    },
    /// Refine the shared fine-detail slice, then add a bounded projection of the raw
    /// decoder latent through an identity-initialized signed scalar gate.
    BoundedLatentSkipMlp {
        /// Hidden widths of the shared-slice refiner. The direct path remains one
        /// linear projection followed by its bounded mix.
        hidden: Vec<usize>,
        /// Maximum absolute gain applied to the bounded projected logits.
        max_gain: DecoderLatentSkipGain,
    },
    /// The bounded latent skip with a structurally bias-free direct projection.
    /// Decoder-wide bias policy still applies to the shared body and refiner.
    BiasFreeBoundedLatentSkipMlp {
        /// Hidden widths of the shared-slice refiner. The direct path remains one
        /// bias-free linear projection followed by its bounded mix.
        hidden: Vec<usize>,
        /// Maximum absolute gain applied to the bounded projected logits.
        max_gain: DecoderLatentSkipGain,
    },
    /// The bounded latent skip with channel-to-time expansion. One latent frame
    /// projects distinct logits for each decoder output frame in its upsample span.
    PhaseExpandedBoundedLatentSkipMlp {
        /// Hidden widths of the shared-slice refiner. The direct path remains one
        /// linear projection followed by bounded channel-to-time expansion.
        hidden: Vec<usize>,
        /// Maximum absolute gain applied to the bounded projected logits.
        max_gain: DecoderLatentSkipGain,
    },
}

/// Maximum absolute gain of an identity-initialized latent-skip mix.
///
/// The direct projection is bounded with `tanh` before this gain is applied, so a
/// value in `(0, 1]` caps its additive logit perturbation by the same value. The
/// learned gain is signed: zero is then an interior point with non-zero derivative,
/// which permits exact identity initialization without a dead gate.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "f64", into = "f64")]
pub struct DecoderLatentSkipGain(f64);

impl DecoderLatentSkipGain {
    /// Validate a maximum absolute gain in `(0, 1]`.
    pub fn new(max_gain: f64) -> Result<Self> {
        if !max_gain.is_finite() || max_gain <= 0.0 || max_gain > MAX_LATENT_SKIP_GAIN {
            return Err(Error::validation(format!(
                "bounded latent skip max_gain must be finite and in (0, {MAX_LATENT_SKIP_GAIN}]"
            )));
        }
        Ok(Self(max_gain))
    }

    /// Configured maximum absolute gain.
    pub const fn get(self) -> f64 {
        self.0
    }
}

impl TryFrom<f64> for DecoderLatentSkipGain {
    type Error = Error;

    fn try_from(value: f64) -> Result<Self> {
        Self::new(value)
    }
}

impl From<DecoderLatentSkipGain> for f64 {
    fn from(value: DecoderLatentSkipGain) -> Self {
        value.get()
    }
}

/// Learned scalar gain of a bounded latent-skip mix.
///
/// This pairs the configured absolute bound with the effective signed gain so
/// evaluation cannot report one without the other. The value is derived from
/// `max_gain * tanh(raw_gain)` and is therefore finite and bounded by
/// [`maximum_absolute`](Self::maximum_absolute).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DecoderBoundedLatentSkipGain {
    maximum_absolute: DecoderLatentSkipGain,
    effective: f64,
}

impl DecoderBoundedLatentSkipGain {
    pub(in crate::vae::decoder) fn from_raw(
        raw_gain: f32,
        maximum_absolute: DecoderLatentSkipGain,
    ) -> Result<Self> {
        if !raw_gain.is_finite() {
            return Err(Error::NonFinite {
                context: "bounded latent-skip raw gain",
            });
        }
        Ok(Self {
            maximum_absolute,
            effective: f64::from(raw_gain).tanh() * maximum_absolute.get(),
        })
    }

    /// Configured maximum absolute gain.
    pub const fn maximum_absolute(self) -> DecoderLatentSkipGain {
        self.maximum_absolute
    }

    /// Effective signed gain applied by the learned gate.
    pub const fn effective(self) -> f64 {
        self.effective
    }

    /// Absolute fraction of the configured gain range currently in use.
    pub fn absolute_fraction_of_maximum(self) -> f64 {
        self.effective.abs() / self.maximum_absolute.get()
    }
}

impl DecoderFineDetailHead {
    /// Dedicated refiner from its hidden widths.
    pub fn mlp(hidden: Vec<usize>) -> Self {
        Self::Mlp { hidden }
    }

    /// Dedicated MLP projected from the decoder body's final features.
    pub fn body_mlp(hidden: Vec<usize>) -> Self {
        Self::BodyMlp { hidden }
    }

    /// Shared-slice MLP with an additive projection from the raw decoder latent.
    pub fn latent_skip_mlp(hidden: Vec<usize>) -> Self {
        Self::LatentSkipMlp { hidden }
    }

    /// Shared-slice MLP with an identity-preserving latent projection.
    pub fn identity_latent_skip_mlp(hidden: Vec<usize>) -> Self {
        Self::IdentityLatentSkipMlp { hidden }
    }

    /// Shared-slice MLP with an identity-initialized bounded latent mix.
    pub fn bounded_latent_skip_mlp(hidden: Vec<usize>, max_gain: DecoderLatentSkipGain) -> Self {
        Self::BoundedLatentSkipMlp { hidden, max_gain }
    }

    /// Shared-slice MLP with an identity-initialized, bias-free bounded latent mix.
    pub fn bias_free_bounded_latent_skip_mlp(
        hidden: Vec<usize>,
        max_gain: DecoderLatentSkipGain,
    ) -> Self {
        Self::BiasFreeBoundedLatentSkipMlp { hidden, max_gain }
    }

    /// Shared-slice MLP with a bounded, phase-expanded latent projection.
    pub fn phase_expanded_bounded_latent_skip_mlp(
        hidden: Vec<usize>,
        max_gain: DecoderLatentSkipGain,
    ) -> Self {
        Self::PhaseExpandedBoundedLatentSkipMlp { hidden, max_gain }
    }

    /// Whether the fine-detail logits come straight from the shared amplitude head.
    pub fn is_shared(&self) -> bool {
        matches!(self, Self::Shared)
    }

    /// Whether the branch owns its projection from decoder body features.
    pub fn uses_body_features(&self) -> bool {
        matches!(self, Self::BodyMlp { .. })
    }

    /// Whether the branch adds a direct projection of the decoder latent.
    pub fn uses_latent_skip(&self) -> bool {
        matches!(
            self,
            Self::LatentSkipMlp { .. }
                | Self::IdentityLatentSkipMlp { .. }
                | Self::BoundedLatentSkipMlp { .. }
                | Self::BiasFreeBoundedLatentSkipMlp { .. }
                | Self::PhaseExpandedBoundedLatentSkipMlp { .. }
        )
    }

    /// Whether one latent frame projects distinct ordered output-frame logits.
    pub fn uses_phase_expanded_latent_skip(&self) -> bool {
        matches!(self, Self::PhaseExpandedBoundedLatentSkipMlp { .. })
    }

    /// Whether the direct latent projection starts identically zero.
    pub fn uses_identity_latent_skip(&self) -> bool {
        matches!(self, Self::IdentityLatentSkipMlp { .. })
    }

    pub(super) fn bounded_latent_skip_gain(&self) -> Option<DecoderLatentSkipGain> {
        match self {
            Self::BoundedLatentSkipMlp { max_gain, .. }
            | Self::BiasFreeBoundedLatentSkipMlp { max_gain, .. }
            | Self::PhaseExpandedBoundedLatentSkipMlp { max_gain, .. } => Some(*max_gain),
            _ => None,
        }
    }

    pub(super) fn latent_skip_projection_bias(&self, decoder_bias: bool) -> bool {
        !matches!(self, Self::BiasFreeBoundedLatentSkipMlp { .. }) && decoder_bias
    }

    /// The refiner's hidden widths (empty for [`Shared`](Self::Shared)).
    pub(super) fn hidden(&self) -> &[usize] {
        match self {
            Self::Shared => &[],
            Self::Mlp { hidden }
            | Self::BodyMlp { hidden }
            | Self::LatentSkipMlp { hidden }
            | Self::IdentityLatentSkipMlp { hidden }
            | Self::BoundedLatentSkipMlp { hidden, .. }
            | Self::BiasFreeBoundedLatentSkipMlp { hidden, .. }
            | Self::PhaseExpandedBoundedLatentSkipMlp { hidden, .. } => hidden,
        }
    }

    /// Check the refiner's own scalar invariants, independent of the surrounding
    /// decoder. The cross-boundary rules (a refiner needs a fine-detail branch to
    /// refine; the pointwise convs must satisfy the per-conv caps) live in
    /// [`super::DecoderConfig::validate`], which owns the slice width and conv policy.
    pub(super) fn validate(&self) -> Result<()> {
        match self {
            Self::Shared => Ok(()),
            Self::Mlp { hidden }
            | Self::BodyMlp { hidden }
            | Self::LatentSkipMlp { hidden }
            | Self::IdentityLatentSkipMlp { hidden }
            | Self::BoundedLatentSkipMlp { hidden, .. }
            | Self::BiasFreeBoundedLatentSkipMlp { hidden, .. }
            | Self::PhaseExpandedBoundedLatentSkipMlp { hidden, .. } => {
                if hidden.is_empty() {
                    return Err(Error::validation(
                        "fine_detail_head mlp needs at least one hidden width (an empty refiner \
                         is a linear map, use the shared head instead)",
                    ));
                }
                if hidden.len() > MAX_FINE_DETAIL_MLP_LAYERS {
                    return Err(Error::validation(format!(
                        "fine_detail_head mlp hidden layer count must be <= {MAX_FINE_DETAIL_MLP_LAYERS}"
                    )));
                }
                if hidden.contains(&0) {
                    return Err(Error::validation(
                        "fine_detail_head mlp hidden widths must be positive",
                    ));
                }
                Ok(())
            }
        }
    }
}
