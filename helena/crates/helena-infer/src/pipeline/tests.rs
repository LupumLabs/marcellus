use std::num::NonZeroU32;

use helena::diffusion::GuidanceSchedule;
use helena::{
    ChannelLayout, ClipDuration, Conditioning, ConfigFingerprint, Continuous, FrameSeq,
    GenerationParams, GuidanceScale, KindTag, Latent, LatentGenerator, RawExperimentConfig, Result,
    SampleRate, Seed, SeedPolicy, SourceBatch, Temperature, TimeBase,
};
use helena_data::PcmCodec;
use helena_data::encoders::VectorEncoder;

use crate::artifact::ArtifactContext;

use super::*;

const RATE: u32 = 16_000;
const FRAME_SIZE: u32 = 4;

fn time_base() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(RATE).unwrap(),
        NonZeroU32::new(FRAME_SIZE).unwrap(),
    )
}

fn codec() -> PcmCodec {
    PcmCodec::new(
        SampleRate::try_from(RATE).unwrap(),
        ChannelLayout::Mono,
        NonZeroU32::new(FRAME_SIZE).unwrap(),
    )
}

/// A generator that ignores its conditioning and emits a fixed latent whose
/// width matches the [`PcmCodec`] row width, on the codec's clock.
struct ConstGenerator {
    latent: Latent<Continuous>,
}

impl ConstGenerator {
    fn new(frames: usize) -> Self {
        // Row width `FRAME_SIZE * channels(=1)` so PcmCodec decodes it exactly.
        let width = FRAME_SIZE as usize;
        let values: Vec<f32> = (0..frames * width).map(|i| i as f32 * 0.01).collect();
        Self {
            latent: Latent::new(FrameSeq::new(frames, width, values).unwrap(), time_base()),
        }
    }
}

impl LatentGenerator<Continuous> for ConstGenerator {
    fn generate(
        &self,
        _cond: &Conditioning,
        _params: &GenerationParams,
    ) -> Result<Latent<Continuous>> {
        Ok(self.latent.clone())
    }
}

struct PanicGenerator;

impl LatentGenerator<Continuous> for PanicGenerator {
    fn generate(
        &self,
        _cond: &Conditioning,
        _params: &GenerationParams,
    ) -> Result<Latent<Continuous>> {
        panic!("generation must not run for an invalid source");
    }
}

fn config_fingerprint() -> ConfigFingerprint {
    let raw = RawExperimentConfig::from_json_str(
        &serde_json::to_string(&serde_json::json!({
            "project": "helena",
            "experiment_name": "t",
            "sample_rate": RATE,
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

fn context() -> ArtifactContext {
    ArtifactContext {
        project: "helena".into(),
        run_id: "run_0".into(),
        source_item_id: "item_0".into(),
        model_checkpoint: "ckpt.helw".into(),
        config: config_fingerprint(),
        codec_name: "pcm".into(),
        codec_version: "1".into(),
        guidance_schedule: GuidanceSchedule::Monotone,
    }
}

fn params() -> GenerationParams {
    GenerationParams {
        duration: ClipDuration::new(3.0).unwrap(),
        seed: SeedPolicy::Seeded {
            seed: Seed(42),
            temperature: Temperature::new(0.7).unwrap(),
        },
        guidance: GuidanceScale::new(1.5).unwrap(),
    }
}

#[test]
fn runs_end_to_end() {
    let pipe = GenerationPipeline::new(VectorEncoder, ConstGenerator::new(3), codec());
    let source = SourceBatch::new(vec![helena::Tensor::vector([0.5, 0.5])]);
    let pcm = pipe
        .generate(
            &source,
            &GenerationParams::deterministic(ClipDuration::new(1.0).unwrap()),
        )
        .unwrap();
    // 3 latent frames * FRAME_SIZE samples/frame, mono.
    assert_eq!(pcm.frames(), 3 * FRAME_SIZE as usize);
    assert_eq!(pcm.rate().get(), RATE);
}

#[test]
fn emits_artifact_with_derived_fingerprints_and_params() {
    let pipe = GenerationPipeline::new(VectorEncoder, ConstGenerator::new(2), codec());
    let source = SourceBatch::new(vec![helena::Tensor::vector([0.5, 0.5])]);

    let run = pipe.generate_run(&source, &params(), context()).unwrap();
    let GeneratedRun {
        pcm,
        latent,
        artifact,
    } = run;

    assert_eq!(pcm.frames(), 2 * FRAME_SIZE as usize);
    assert_eq!(latent.tag(), KindTag::Continuous);
    assert_eq!(latent.frames(), helena::Frames(2));

    // Source fingerprint is derived from the real batch, not a caller string.
    assert_eq!(
        artifact.source(),
        helena::SourceFingerprint::of(&source).unwrap()
    );
    // Codec sample rate is read from the decoder's clock.
    assert_eq!(artifact.codec().sample_rate.get(), RATE);
    assert_eq!(artifact.codec().latent_kind, KindTag::Continuous);
    assert_eq!(artifact.codec().name, "pcm");

    // The generation call reconstructs losslessly, including the schedule.
    let recorded = artifact.generation().params();
    assert_eq!(recorded.seed.seed(), Some(Seed(42)));
    assert_eq!(recorded.guidance, GuidanceScale::new(1.5).unwrap());
    assert_eq!(
        artifact.generation().guidance_schedule(),
        &GuidanceSchedule::Monotone
    );
    assert_eq!(artifact.config(), config_fingerprint());
}

#[test]
fn rejects_non_finite_source_before_generating() {
    let pipe = GenerationPipeline::new(VectorEncoder, PanicGenerator, codec());
    let source = SourceBatch::new(vec![helena::Tensor::vector([0.0, f32::NAN])]);
    // The source fingerprint rejects non-finite features before the (panicking)
    // generator runs.
    assert!(matches!(
        pipe.generate_run(
            &source,
            &GenerationParams::deterministic(ClipDuration::new(1.0).unwrap()),
            context()
        ),
        Err(helena::Error::NonFinite { .. })
    ));
}

#[test]
fn generate_is_replayable_for_a_fixed_generator() {
    let pipe = GenerationPipeline::new(VectorEncoder, ConstGenerator::new(4), codec());
    let source = SourceBatch::new(vec![helena::Tensor::vector([0.1, 0.2])]);
    let params = GenerationParams::deterministic(ClipDuration::new(1.0).unwrap());

    let a = pipe.generate(&source, &params).unwrap();
    let b = pipe.generate(&source, &params).unwrap();
    // Bit-identical replay: same samples.
    assert_eq!(a.samples(), b.samples());
}

#[test]
fn artifact_round_trips_through_sidecar() {
    let pipe = GenerationPipeline::new(VectorEncoder, ConstGenerator::new(2), codec());
    let source = SourceBatch::new(vec![helena::Tensor::vector([0.1, 0.2])]);
    let (_pcm, artifact) = pipe
        .generate_with_artifact(
            &source,
            &GenerationParams::deterministic(ClipDuration::new(1.0).unwrap()),
            context(),
        )
        .unwrap();

    let json = serde_json::to_string(&artifact).unwrap();
    let back: helena::GeneratedArtifact = serde_json::from_str(&json).unwrap();
    assert_eq!(back, artifact);
    assert_eq!(back.source(), artifact.source());
}
