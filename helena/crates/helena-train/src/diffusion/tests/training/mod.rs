use std::num::{NonZeroU32, NonZeroU64};
use std::path::Path;

use burn::module::Module;
use helena::{
    Conditioning, Continuous, FrameSeq, GlobalLatent, Latent, LatentNorm, SampleRate,
    TemporalLatent, Tensor as HostTensor, TimeBase,
};
use helena_model::{MlpConfig, MlpDenoiser, MlpDenoiserConfig};

use super::*;
use crate::trainer::TrainBatch;

const REPRO_DIMS: (usize, usize, usize, usize) = (2, 2, 8, 16);

fn nz(n: u64) -> NonZeroU64 {
    NonZeroU64::new(n).expect("nonzero")
}

fn time_base() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        NonZeroU32::new(480).unwrap(),
    )
}

fn persisted_base(dir: &Path) -> std::path::PathBuf {
    let (latent_dim, cond_dim, time_dim, hidden_dim) = REPRO_DIMS;
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let path = dir.join("base.helmlp");
    MlpDenoiserConfig::new(latent_dim, cond_dim, time_dim, hidden_dim)
        .init(&device)
        .into_model()
        .valid()
        .save_weights(&path)
        .unwrap();
    path
}

fn reload(path: &Path) -> MlpDenoiser {
    let (latent_dim, cond_dim, time_dim, hidden_dim) = REPRO_DIMS;
    let device = helena_model::cpu_device().autodiff();
    let model = MlpConfig::new(latent_dim + time_dim + cond_dim, hidden_dim, latent_dim)
        .load_weights(path, &device)
        .unwrap();
    MlpDenoiser::from_model(model, cond_dim, time_dim).unwrap()
}

fn identity_norm(dim: usize) -> LatentNorm {
    LatentNorm::new(vec![0.0; dim], vec![1.0; dim], LatentNorm::DEFAULT_EPS).unwrap()
}

/// A single-item `z_global` conditioning of width `cond.len()`.
fn conditioning(cond: &[f32]) -> Conditioning {
    let global =
        GlobalLatent::new(HostTensor::new([1, cond.len()], cond.to_vec()).unwrap()).unwrap();
    Conditioning::new().with_global(global)
}

fn batch(cond: &[f32], target: &[f32], frames: usize, latent_dim: usize) -> TrainBatch {
    TrainBatch {
        conditioning: conditioning(cond),
        target: Latent::<Continuous>::new(
            FrameSeq::new(frames, latent_dim, target.to_vec()).unwrap(),
            time_base(),
        ),
    }
}

#[allow(clippy::too_many_arguments)]
fn batch_with_temporal(
    cond: &[f32],
    target: &[f32],
    frames: usize,
    latent_dim: usize,
    temporal: &[f32],
    steps: usize,
    source_dim: usize,
) -> TrainBatch {
    let global =
        GlobalLatent::new(HostTensor::new([1, cond.len()], cond.to_vec()).unwrap()).unwrap();
    let temporal =
        TemporalLatent::new(HostTensor::new([steps, source_dim], temporal.to_vec()).unwrap())
            .unwrap();
    TrainBatch {
        conditioning: Conditioning::new()
            .with_global(global)
            .with_temporal(temporal),
        target: Latent::<Continuous>::new(
            FrameSeq::new(frames, latent_dim, target.to_vec()).unwrap(),
            time_base(),
        ),
    }
}

fn trainer(cond_dim: usize, latent_dim: usize, norm: LatentNorm) -> DiffusionTrainer<MlpDenoiser> {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    DiffusionTrainerConfig::new(latent_dim, cond_dim, 8, 32)
        .with_learning_rate(1e-2)
        .with_cond_dropout_prob(0.1)
        .init(norm, helena::diffusion::CosineSchedule::default(), &device)
        .unwrap()
}

mod bridge;
mod conditioning_cases;
mod determinism;
mod fit;
