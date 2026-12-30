use std::num::NonZeroU32;

use burn::tensor::Device;

use helena::diffusion::GuidanceSchedule;
use helena::{
    AudioDecoder, ChannelLayout, ClipDuration, Clocked, ConfigFingerprint, Continuous, Error,
    GenerationParams, Latent, Pcm, RawExperimentConfig, Result, SampleRate, SourceBatch, Tensor,
    TimeBase,
};
use helena_infer::encoders::VectorEncoder;
use helena_infer::{ArtifactContext, GenerationPipeline};
use helena_model::{MlpGenerator, MlpGeneratorConfig};

/// A continuous decoder that folds each latent frame's mean to one PCM sample
/// (stride 1), on a shared clock with the generator.
struct MeanCodec {
    time_base: TimeBase,
}

impl Clocked for MeanCodec {
    fn time_base(&self) -> TimeBase {
        self.time_base
    }
}

impl AudioDecoder<Continuous> for MeanCodec {
    fn decode(&self, latent: &Latent<Continuous>) -> Result<Pcm> {
        if latent.time_base() != self.time_base {
            return Err(Error::ClockMismatch {
                left: latent.time_base(),
                right: self.time_base,
            });
        }
        let seq = latent.repr();
        let samples = (0..seq.frames())
            .map(|f| {
                let row = seq.frame(f);
                (row.iter().sum::<f32>() / row.len() as f32).tanh()
            })
            .collect();
        Pcm::new(self.time_base.sample_rate(), ChannelLayout::Mono, samples)
    }
}

/// A 50 Hz latent clock at 16 kHz (stride 320), shared by the generator and the
/// [`MeanCodec`]. At 50 frames/second, a 0.1 s clip is exactly 5 latent frames.
pub fn mean_time_base() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(16_000).unwrap(),
        NonZeroU32::new(320).unwrap(),
    )
}

fn seeded_device() -> Device {
    let device = helena_model::cpu_device();
    device.seed(0);
    device
}

fn mean_generator(device: &Device) -> MlpGenerator {
    MlpGeneratorConfig::new(2, 8, 4, mean_time_base())
        .init(device)
        .unwrap()
}

fn mean_pipeline() -> GenerationPipeline<VectorEncoder, MlpGenerator, MeanCodec, Continuous> {
    let device = seeded_device();
    GenerationPipeline::new(
        VectorEncoder,
        mean_generator(&device),
        MeanCodec {
            time_base: mean_time_base(),
        },
    )
}

fn source() -> SourceBatch {
    SourceBatch::new(vec![Tensor::vector([0.5, -0.5])])
}

fn config_fingerprint() -> ConfigFingerprint {
    let raw = RawExperimentConfig::from_json_str(
        &serde_json::to_string(&serde_json::json!({
            "project": "helena",
            "experiment_name": "t",
            "sample_rate": 16_000,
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

fn context(run_id: &str, codec_name: &str) -> ArtifactContext {
    ArtifactContext {
        project: "helena".into(),
        run_id: run_id.into(),
        source_item_id: "item_0".into(),
        model_checkpoint: "ckpt".into(),
        config: config_fingerprint(),
        codec_name: codec_name.into(),
        codec_version: "0.1".into(),
        guidance_schedule: GuidanceSchedule::Constant,
    }
}

/// Deterministic params at a fixed duration — the replayable baseline call.
fn deterministic(seconds: f32) -> GenerationParams {
    GenerationParams::deterministic(ClipDuration::new(seconds).unwrap())
}

mod export;
mod mean_codec;
mod pcm_codec;
mod replay;
