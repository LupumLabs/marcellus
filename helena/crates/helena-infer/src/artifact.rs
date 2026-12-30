//! Writing generated-artifact metadata sidecars (PRD §18.2, NFR-010).
//!
//! Every exported waveform is accompanied by a JSON record carrying the
//! provenance needed to reproduce it and the `synthetic` label (PRD NFR-040).
//! Under the refoundation the record is a [`GeneratedArtifact`] built only
//! through [`GeneratedArtifact::stamp`], whose [`Stamp`] input demands every
//! NFR-010 fact as a *typed* value. [`ArtifactContext`] holds the run/experiment
//! facts the pipeline itself does not carry; the pipeline
//! ([`crate::GenerationPipeline`]) derives the rest (source fingerprint, codec
//! sample rate and latent kind, and the generation record) so those cannot drift
//! from what was actually generated.

use std::io::Write;
use std::path::Path;

use helena::diffusion::GuidanceSchedule;
use helena::{
    CodecInfo, ConfigFingerprint, Error, GeneratedArtifact, GenerationParams, GenerationRecord,
    KindTag, Result, SampleRate, SourceFingerprint, Stamp,
};

/// Run/experiment context needed to stamp a generated artifact (PRD §18.2) that
/// the pipeline itself does not hold.
///
/// [`crate::GenerationPipeline::generate_run`] fills in everything it can derive
/// from the call — the [`SourceFingerprint`] (from the real source batch), the
/// generation record (from the call params), and the codec's sample rate and
/// latent kind (read from the codec's [`helena::Clocked`] clock and the kind
/// type parameter) — so those cannot drift from what was actually generated.
/// This struct supplies the rest: the run identifiers, the typed
/// [`ConfigFingerprint`], the codec's name/version identity (which the codec
/// seam does not expose), and the sampler's [`GuidanceSchedule`] (a
/// generator-construction property the trait-erased generator does not surface,
/// so the caller that built it must record it).
#[derive(Clone, Debug)]
pub struct ArtifactContext {
    /// Project name.
    pub project: String,
    /// The run that produced the model.
    pub run_id: String,
    /// The source item generated from.
    pub source_item_id: String,
    /// The checkpoint file the generator loaded.
    pub model_checkpoint: String,
    /// Typed fingerprint of the experiment config (PRD NFR-010).
    pub config: ConfigFingerprint,
    /// Codec backend name (e.g. `"vae"`, `"pcm"`).
    pub codec_name: String,
    /// Codec backend version or checkpoint identity.
    pub codec_version: String,
    /// Guidance schedule the sampler applied, recorded for replay (PRD NFR-012).
    /// [`GuidanceSchedule::Constant`] for the baseline path and unguided sampling.
    pub guidance_schedule: GuidanceSchedule,
}

impl ArtifactContext {
    /// Assemble the complete [`Stamp`] from this context plus the facts the
    /// pipeline derived: the source fingerprint, the codec's sample rate and
    /// latent kind, and the generation call.
    pub(crate) fn into_stamp(
        self,
        source: SourceFingerprint,
        sample_rate: SampleRate,
        latent_kind: KindTag,
        generation: GenerationRecord,
    ) -> Stamp {
        Stamp {
            project: self.project,
            run_id: self.run_id,
            source_item_id: self.source_item_id,
            model_checkpoint: self.model_checkpoint,
            config: self.config,
            source,
            codec: CodecInfo {
                name: self.codec_name,
                version: self.codec_version,
                sample_rate,
                latent_kind,
            },
            generation,
        }
    }
}

/// Build a [`GenerationRecord`] from a generation call and the schedule the
/// sampler ran under. A thin convenience over [`GenerationRecord::new`] so
/// pipeline callers need not name the duration/guidance/seed newtypes to record
/// a call.
pub fn generation_record(
    params: &GenerationParams,
    guidance_schedule: GuidanceSchedule,
) -> GenerationRecord {
    GenerationRecord::new(params, guidance_schedule)
}

/// Serialize a [`GeneratedArtifact`] to a pretty-printed JSON sidecar.
///
/// Written atomically via [`helena_io::write_atomic`]: staged into a sibling
/// temp file and renamed into place, so a crash never leaves a half-written
/// record, and a symlink or hardlink at `path` is replaced rather than written
/// through.
pub fn write_artifact(artifact: &GeneratedArtifact, path: impl AsRef<Path>) -> Result<()> {
    let bytes = serde_json::to_vec_pretty(artifact)?;
    helena_io::write_atomic(path, |file| file.write_all(&bytes)).map_err(io_err)
}

/// Lift a rim [`helena_io::IoError`] into the workspace [`Error`], preserving the
/// structured `Io`/`Json` variants and naming a bounded-read or path rejection.
fn io_err(err: helena_io::IoError) -> Error {
    match err {
        helena_io::IoError::Io(e) => Error::Io(e),
        helena_io::IoError::Json(e) => Error::Json(e),
        other => Error::validation(other.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use helena::{
        ClipDuration, GuidanceScale, RawExperimentConfig, Seed, SeedPolicy, SourceBatch,
        Temperature, Tensor,
    };

    fn config_fingerprint() -> ConfigFingerprint {
        let raw = RawExperimentConfig::from_json_str(
            &serde_json::to_string(&serde_json::json!({
                "project": "helena",
                "experiment_name": "t",
                "sample_rate": 8000,
                "clip_duration_seconds": 1.0,
                "source_data": { "type": "tabular", "path": "src" },
                "target_audio": { "path": "audio" },
                "data_encoder": { "type": "vector", "latent_dim": 2 },
                "audio_codec": { "type": "pcm", "latent_type": "continuous" },
                "conditional_generator": { "type": "mlp" },
                "training": { "batch_size": 1, "learning_rate": 0.001, "max_steps": 1, "seed": 0 }
            }))
            .unwrap(),
        )
        .unwrap();
        ConfigFingerprint::of(&raw).unwrap()
    }

    #[test]
    fn writes_artifact_with_synthetic_flag() {
        let batch = SourceBatch::new(vec![Tensor::vector([0.5, -0.5])]);
        let params = GenerationParams {
            duration: ClipDuration::new(12.0).unwrap(),
            seed: SeedPolicy::Seeded {
                seed: Seed(123),
                temperature: Temperature::new(0.8).unwrap(),
            },
            guidance: GuidanceScale::new(1.5).unwrap(),
        };
        let context = ArtifactContext {
            project: "helena".into(),
            run_id: "2026-06-26T14-00-00Z_demo".into(),
            source_item_id: "item_0001".into(),
            model_checkpoint: "checkpoint_step_100000.helw".into(),
            config: config_fingerprint(),
            codec_name: "neural_codec".into(),
            codec_version: "0.1".into(),
            guidance_schedule: GuidanceSchedule::Monotone,
        };
        let stamp = context.into_stamp(
            SourceFingerprint::of(&batch).unwrap(),
            SampleRate::try_from(44_100).unwrap(),
            KindTag::Continuous,
            generation_record(&params, GuidanceSchedule::Monotone),
        );
        let artifact = GeneratedArtifact::stamp(stamp);

        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("artifact.json");
        write_artifact(&artifact, &path).unwrap();
        let back = std::fs::read_to_string(&path).unwrap();
        assert!(back.contains("\"synthetic\": true"));
        assert!(back.contains("\"artifact_type\": \"generated_audio\""));
        // The guidance schedule is persisted, not just reported to stdout, so a
        // guided sample is reproducible from its sidecar (PRD NFR-012).
        assert!(back.contains("\"guidance_schedule\""));
        assert!(back.contains("\"monotone\""));

        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
    }
}
