use serde::Serialize;

use super::super::raw::{
    RawAudioCodec, RawDataEncoder, RawExperimentConfig, RawGenerator, RawSourceData,
    RawTargetAudio, RawTraining,
};

/// A `Serialize`-only view of a raw config, the recipe projection.
///
/// Excludes the `generation` section: inference knobs never invalidate trained
/// weights (refoundation A6). Held as a borrow of the raw document so the
/// derived fingerprint is byte-stable across load/save cycles.
#[derive(Debug, Serialize)]
pub struct Recipe<'a> {
    project: &'a str,
    experiment_name: &'a str,
    sample_rate: u32,
    clip_duration_seconds: f32,
    source_data: &'a RawSourceData,
    target_audio: &'a RawTargetAudio,
    data_encoder: &'a RawDataEncoder,
    audio_codec: &'a RawAudioCodec,
    conditional_generator: &'a RawGenerator,
    training: &'a RawTraining,
    // `generation` is deliberately absent.
}

impl<'a> Recipe<'a> {
    pub(super) fn new(raw: &'a RawExperimentConfig) -> Self {
        Self {
            project: &raw.project,
            experiment_name: &raw.experiment_name,
            sample_rate: raw.sample_rate,
            clip_duration_seconds: raw.clip_duration_seconds,
            source_data: &raw.source_data,
            target_audio: &raw.target_audio,
            data_encoder: &raw.data_encoder,
            audio_codec: &raw.audio_codec,
            conditional_generator: &raw.conditional_generator,
            training: &raw.training,
        }
    }
}
