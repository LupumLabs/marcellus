use std::num::{NonZeroU64, NonZeroUsize};

use crate::error::{Error, Result};
use crate::latent::KindTag;
use crate::manifest::SourceKind;
use crate::seams::{GuidanceScale, Temperature};
use crate::time::SampleRate;

use super::super::raw::{
    Alignment, RawAudioCodec, RawDataEncoder, RawGeneration, RawGenerator, RawSegmentation,
    RawSourceData, RawTargetAudio, RawTraining,
};

impl RawSourceData {
    pub(super) fn resolve(&self) -> Result<SourceDataSpec> {
        require_non_empty(&self.path, "source_data.path")?;
        Ok(SourceDataSpec {
            kind: self.kind,
            path: self.path.clone(),
            alignment: self.alignment,
        })
    }
}

/// Validated source-data section.
#[derive(Clone, Debug)]
pub struct SourceDataSpec {
    kind: SourceKind,
    path: String,
    alignment: Alignment,
}

impl SourceDataSpec {
    /// Source modality, parsed once.
    pub fn kind(&self) -> SourceKind {
        self.kind
    }

    /// Filesystem path to the source dataset (non-empty).
    pub fn path(&self) -> &str {
        &self.path
    }

    /// How source items correspond to target audio.
    pub fn alignment(&self) -> Alignment {
        self.alignment
    }
}

impl RawTargetAudio {
    pub(super) fn resolve(&self, sample_rate: SampleRate) -> Result<TargetAudioSpec> {
        require_non_empty(&self.path, "target_audio.path")?;
        let segmentation = Segmentation::resolve(&self.segmentation, sample_rate)?;
        Ok(TargetAudioSpec {
            path: self.path.clone(),
            segmentation,
        })
    }
}

/// Validated target-audio section.
#[derive(Clone, Debug)]
pub struct TargetAudioSpec {
    path: String,
    segmentation: Segmentation,
}

impl TargetAudioSpec {
    /// Filesystem path to the target-audio dataset (non-empty).
    pub fn path(&self) -> &str {
        &self.path
    }

    /// Validated windowing for training.
    pub fn segmentation(&self) -> &Segmentation {
        &self.segmentation
    }
}

/// Validated audio windowing.
///
/// Constructed only as part of
/// [`RawExperimentConfig::resolve`](crate::config::RawExperimentConfig::resolve),
/// which proves
/// its invariants: both durations finite, window strictly positive, overlap
/// non-negative and strictly less than the window, and at the section's
/// sample rate, a window that rounds to at least one frame with an overlap
/// rounding to strictly fewer frames than the window. The frame arithmetic is
/// carried alongside the seconds so a consumer need not re-derive it.
#[derive(Clone, Copy, Debug)]
pub struct Segmentation {
    window_seconds: f32,
    overlap_seconds: f32,
    window_frames: NonZeroU64,
    overlap_frames: u64,
}

impl Segmentation {
    pub(super) fn resolve(raw: &RawSegmentation, sample_rate: SampleRate) -> Result<Self> {
        let window_seconds =
            require_positive_finite(raw.window_seconds, "segmentation.window_seconds")?;
        let overlap_seconds =
            require_non_negative_finite(raw.overlap_seconds, "segmentation.overlap_seconds")?;
        if overlap_seconds >= window_seconds {
            return Err(Error::validation(
                "segmentation.overlap_seconds must be smaller than window_seconds",
            ));
        }

        let sr = sample_rate.get() as f32;
        let window_frames = (window_seconds * sr).round() as u64;
        let overlap_frames = (overlap_seconds * sr).round() as u64;
        let window_frames = NonZeroU64::new(window_frames).ok_or_else(|| {
            Error::validation(
                "segmentation.window_seconds is too small for the sample rate (rounds to zero frames)",
            )
        })?;
        if overlap_frames >= window_frames.get() {
            return Err(Error::validation(
                "segmentation.overlap_seconds rounds to at least a full window at this sample rate",
            ));
        }
        Ok(Self {
            window_seconds,
            overlap_seconds,
            window_frames,
            overlap_frames,
        })
    }

    /// Window length in seconds (strictly positive).
    pub fn window_seconds(&self) -> f32 {
        self.window_seconds
    }

    /// Overlap in seconds (non-negative, below the window).
    pub fn overlap_seconds(&self) -> f32 {
        self.overlap_seconds
    }

    /// Window length in samples at the section's sample rate (nonzero).
    pub fn window_frames(&self) -> NonZeroU64 {
        self.window_frames
    }

    /// Overlap in samples at the section's sample rate (below the window).
    pub fn overlap_frames(&self) -> u64 {
        self.overlap_frames
    }
}

impl RawDataEncoder {
    pub(super) fn resolve(&self) -> Result<DataEncoderSpec> {
        require_non_empty(&self.kind, "data_encoder.type")?;
        let latent_dim = NonZeroUsize::new(self.latent_dim).ok_or_else(|| {
            Error::validation("data_encoder.latent_dim must be greater than zero")
        })?;
        Ok(DataEncoderSpec {
            kind: self.kind.clone(),
            latent_dim,
            extra: self.extra.clone(),
        })
    }
}

/// Validated data-encoder section.
///
/// `extra` is carried verbatim; the resolver that builds the concrete encoder
/// vets it against its recognized keys with
/// [`reject_unknown_extra`](crate::config::reject_unknown_extra).
#[derive(Clone, Debug)]
pub struct DataEncoderSpec {
    kind: String,
    latent_dim: NonZeroUsize,
    extra: crate::latent::Metadata,
}

impl DataEncoderSpec {
    /// Encoder plugin key (non-empty).
    pub fn kind(&self) -> &str {
        &self.kind
    }

    /// Width of each conditioning latent the encoder emits (nonzero).
    pub fn latent_dim(&self) -> NonZeroUsize {
        self.latent_dim
    }

    /// Encoder-specific extra settings, for the resolver to interpret.
    pub fn extra(&self) -> &crate::latent::Metadata {
        &self.extra
    }
}

impl RawAudioCodec {
    pub(super) fn resolve(&self) -> Result<AudioCodecSpec> {
        require_non_empty(&self.kind, "audio_codec.type")?;
        Ok(AudioCodecSpec {
            kind: self.kind.clone(),
            latent_kind: self.latent_type,
            freeze: self.freeze,
            extra: self.extra.clone(),
        })
    }
}

/// Validated audio-codec section.
///
/// The latent kind is a [`KindTag`] (parsed once, threaded thereafter), not a
/// free string.
#[derive(Clone, Debug)]
pub struct AudioCodecSpec {
    kind: String,
    latent_kind: KindTag,
    freeze: bool,
    extra: crate::latent::Metadata,
}

impl AudioCodecSpec {
    /// Codec plugin key (non-empty).
    pub fn kind(&self) -> &str {
        &self.kind
    }

    /// Latent kind the codec produces.
    pub fn latent_kind(&self) -> KindTag {
        self.latent_kind
    }

    /// Whether the codec is frozen during training.
    pub fn freeze(&self) -> bool {
        self.freeze
    }

    /// Codec-specific extra settings, for the resolver to interpret.
    pub fn extra(&self) -> &crate::latent::Metadata {
        &self.extra
    }
}

impl RawGenerator {
    pub(super) fn resolve(&self) -> Result<GeneratorSpec> {
        require_non_empty(&self.kind, "conditional_generator.type")?;
        Ok(GeneratorSpec {
            kind: self.kind.clone(),
            extra: self.extra.clone(),
        })
    }
}

/// Validated conditional-generator section.
#[derive(Clone, Debug)]
pub struct GeneratorSpec {
    kind: String,
    extra: crate::latent::Metadata,
}

impl GeneratorSpec {
    /// Generator plugin key (non-empty).
    pub fn kind(&self) -> &str {
        &self.kind
    }

    /// Architecture-specific settings, for the resolver to interpret.
    pub fn extra(&self) -> &crate::latent::Metadata {
        &self.extra
    }
}

impl RawTraining {
    pub(super) fn resolve(&self) -> Result<TrainingSpec> {
        let batch_size = NonZeroUsize::new(self.batch_size)
            .ok_or_else(|| Error::validation("training.batch_size must be greater than zero"))?;
        let max_steps = NonZeroU64::new(self.max_steps)
            .ok_or_else(|| Error::validation("training.max_steps must be greater than zero"))?;
        if !self.learning_rate.is_finite() || self.learning_rate <= 0.0 {
            return Err(Error::validation(format!(
                "training.learning_rate must be finite and positive, got {}",
                self.learning_rate
            )));
        }
        Ok(TrainingSpec {
            batch_size,
            learning_rate: self.learning_rate,
            max_steps,
            seed: self.seed,
        })
    }
}

/// Validated training section.
#[derive(Clone, Debug)]
pub struct TrainingSpec {
    batch_size: NonZeroUsize,
    learning_rate: f64,
    max_steps: NonZeroU64,
    seed: u64,
}

impl TrainingSpec {
    /// Number of items per optimizer step (nonzero).
    pub fn batch_size(&self) -> NonZeroUsize {
        self.batch_size
    }

    /// Optimizer learning rate (finite, positive).
    pub fn learning_rate(&self) -> f64 {
        self.learning_rate
    }

    /// Total optimizer steps to run (nonzero).
    pub fn max_steps(&self) -> NonZeroU64 {
        self.max_steps
    }

    /// Seed for reproducible training.
    pub fn seed(&self) -> u64 {
        self.seed
    }
}

/// Validated default generation knobs.
///
/// The old `GenerationConfig { temperature, guidance_scale, num_candidates }`
/// mapped onto the domain vocabulary. A `0.0` temperature *is* determinism, so
/// it becomes `temperature: None` rather than a `Temperature`. The old
/// "seeded but temperature zero" ambiguity is unrepresentable (mirroring
/// [`SeedPolicy`](crate::seams::SeedPolicy)). A positive temperature resolves to
/// `Some(Temperature)`.
#[derive(Clone, Copy, Debug)]
pub struct GenerationDefaults {
    temperature: Option<Temperature>,
    guidance: GuidanceScale,
    candidates: NonZeroUsize,
}

impl GenerationDefaults {
    pub(super) fn resolve(raw: &RawGeneration) -> Result<Self> {
        // 0.0 (and only 0.0) is the deterministic sentinel; negatives and
        // non-finite values are still rejected. A positive value must satisfy
        // `Temperature`'s own invariant.
        let temperature = if raw.temperature == 0.0 {
            None
        } else if !raw.temperature.is_finite() || raw.temperature < 0.0 {
            return Err(Error::validation(format!(
                "generation.temperature must be finite and non-negative, got {}",
                raw.temperature
            )));
        } else {
            Some(Temperature::new(raw.temperature)?)
        };
        let guidance = GuidanceScale::new(raw.guidance_scale).map_err(|_| {
            Error::validation(format!(
                "generation.guidance_scale must be finite and non-negative, got {}",
                raw.guidance_scale
            ))
        })?;
        let candidates = usize::try_from(raw.num_candidates)
            .ok()
            .and_then(NonZeroUsize::new)
            .ok_or_else(|| Error::validation("generation.num_candidates must be at least one"))?;
        Ok(Self {
            temperature,
            guidance,
            candidates,
        })
    }

    /// Default sampling temperature, or `None` for the deterministic path.
    pub fn temperature(&self) -> Option<Temperature> {
        self.temperature
    }

    /// Default classifier-free guidance strength.
    pub fn guidance(&self) -> GuidanceScale {
        self.guidance
    }

    /// Default candidate count per request (at least one).
    pub fn candidates(&self) -> NonZeroUsize {
        self.candidates
    }
}

pub(super) fn require_non_empty(value: &str, field: &str) -> Result<()> {
    if value.trim().is_empty() {
        return Err(Error::validation(format!("{field} must not be empty")));
    }
    Ok(())
}

pub(super) fn require_positive_finite(value: f32, field: &str) -> Result<f32> {
    if !value.is_finite() || value <= 0.0 {
        return Err(Error::validation(format!(
            "{field} must be finite and positive, got {value}"
        )));
    }
    Ok(value)
}

pub(super) fn require_non_negative_finite(value: f32, field: &str) -> Result<f32> {
    if !value.is_finite() || value < 0.0 {
        return Err(Error::validation(format!(
            "{field} must be finite and non-negative, got {value}"
        )));
    }
    Ok(value)
}
