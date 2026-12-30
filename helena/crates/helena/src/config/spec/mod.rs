//! The validated experiment spec: raw document resolved into domain types.
//!
//! [`ExperimentSpec`] is obtainable only through
//! [`RawExperimentConfig::resolve`], so holding one is proof its invariants
//! hold. Where the raw document carried primitives that could be nonsensical (a
//! zero sample rate, a zero latent dim, a `0.0` temperature entangled with a
//! seed), the spec carries the domain vocabulary that makes those states
//! unrepresentable: [`SampleRate`], `NonZero` dims, a validated
//! [`Segmentation`], and [`GenerationDefaults`] whose optional temperature *is*
//! the determinism decision.

use crate::error::Result;
use crate::time::SampleRate;

use super::raw::RawExperimentConfig;

mod recipe;
mod sections;

pub use recipe::Recipe;
pub use sections::{
    AudioCodecSpec, DataEncoderSpec, GenerationDefaults, GeneratorSpec, Segmentation,
    SourceDataSpec, TargetAudioSpec, TrainingSpec,
};
use sections::{require_non_empty, require_positive_finite};

impl RawExperimentConfig {
    /// Resolve a parsed config into a validated [`ExperimentSpec`] (PRD FR-004).
    ///
    /// The only path from a raw document to the validated spec. Proves: a
    /// nonzero [`SampleRate`], a positive finite clip duration, non-empty
    /// component keys, positive optimizer settings, a segmentation that
    /// advances at frame resolution, and a positive candidate count. Consumes
    /// `self`, but *retains* the raw document inside the spec so the
    /// [`Recipe`](super::Recipe) can be minted deterministically across
    /// load/save cycles. Returns [`Error::Validation`](crate::Error::Validation)
    /// describing the first
    /// problem found.
    pub fn resolve(self) -> Result<ExperimentSpec> {
        require_non_empty(&self.project, "project")?;
        require_non_empty(&self.experiment_name, "experiment_name")?;
        let sample_rate = SampleRate::try_from(self.sample_rate)?;
        let clip_duration_seconds =
            require_positive_finite(self.clip_duration_seconds, "clip_duration_seconds")?;

        let source_data = self.source_data.resolve()?;
        let target_audio = self.target_audio.resolve(sample_rate)?;
        let data_encoder = self.data_encoder.resolve()?;
        let audio_codec = self.audio_codec.resolve()?;
        let generator = self.conditional_generator.resolve()?;
        let training = self.training.resolve()?;
        let generation = GenerationDefaults::resolve(&self.generation)?;

        Ok(ExperimentSpec {
            sample_rate,
            clip_duration_seconds,
            source_data,
            target_audio,
            data_encoder,
            audio_codec,
            generator,
            training,
            generation,
            raw: self,
        })
    }
}

/// A validated experiment specification.
///
/// Constructed only by [`RawExperimentConfig::resolve`]. Fields are private;
/// accessors return domain-typed, proven values. The originating raw document
/// is retained (private) so [`recipe`](Self::recipe) is a byte-stable
/// projection across load/save cycles.
#[derive(Clone, Debug)]
pub struct ExperimentSpec {
    sample_rate: SampleRate,
    clip_duration_seconds: f32,
    source_data: SourceDataSpec,
    target_audio: TargetAudioSpec,
    data_encoder: DataEncoderSpec,
    audio_codec: AudioCodecSpec,
    generator: GeneratorSpec,
    training: TrainingSpec,
    generation: GenerationDefaults,
    raw: RawExperimentConfig,
}

impl ExperimentSpec {
    /// Project namespace the experiment belongs to.
    pub fn project(&self) -> &str {
        &self.raw.project
    }

    /// Experiment name, unique within the project.
    pub fn experiment_name(&self) -> &str {
        &self.raw.experiment_name
    }

    /// The validated (nonzero) target sample rate.
    pub fn sample_rate(&self) -> SampleRate {
        self.sample_rate
    }

    /// The nominal clip length (strictly positive, finite).
    pub fn clip_duration_seconds(&self) -> f32 {
        self.clip_duration_seconds
    }

    /// Source-data section.
    pub fn source_data(&self) -> &SourceDataSpec {
        &self.source_data
    }

    /// Target-audio section, including validated segmentation.
    pub fn target_audio(&self) -> &TargetAudioSpec {
        &self.target_audio
    }

    /// Data-encoder section.
    pub fn data_encoder(&self) -> &DataEncoderSpec {
        &self.data_encoder
    }

    /// Audio-codec section.
    pub fn audio_codec(&self) -> &AudioCodecSpec {
        &self.audio_codec
    }

    /// Conditional-generator section.
    pub fn generator(&self) -> &GeneratorSpec {
        &self.generator
    }

    /// Training section.
    pub fn training(&self) -> &TrainingSpec {
        &self.training
    }

    /// Default generation knobs recorded with the config.
    pub fn generation(&self) -> &GenerationDefaults {
        &self.generation
    }

    /// The training-determining projection of this spec (refoundation A6).
    ///
    /// A borrow of the raw document *minus* its generation section, so the two
    /// invariants of the recipe hold by construction: editing an inference-only
    /// `generation.*` knob leaves the recipe unchanged (a checkpoint stays
    /// loadable across sampling settings, the GEN-14 contract), while any
    /// training-determining field moves it. Basing the projection on the raw
    /// document keeps the derived
    /// [`RecipeFingerprint`](super::RecipeFingerprint) byte-stable across
    /// load/save cycles.
    pub fn recipe(&self) -> super::Recipe<'_> {
        super::Recipe::new(&self.raw)
    }

    /// The full-provenance fingerprint of the originating config (PRD
    /// NFR-010): the [`ConfigFingerprint`](super::ConfigFingerprint) over the
    /// retained raw document, generation section included. The provenance-side
    /// counterpart to [`recipe_fingerprint`](Self::recipe_fingerprint), reached
    /// without a consumer having to hold the raw document separately.
    pub fn config_fingerprint(&self) -> Result<super::ConfigFingerprint> {
        super::ConfigFingerprint::of(&self.raw)
    }

    /// The recipe fingerprint that gates checkpoint reload (GEN-14): the
    /// [`RecipeFingerprint`](super::RecipeFingerprint) over
    /// [`recipe`](Self::recipe), so it is invariant under inference-knob edits.
    pub fn recipe_fingerprint(&self) -> Result<super::RecipeFingerprint> {
        super::RecipeFingerprint::of(&self.recipe())
    }
}
