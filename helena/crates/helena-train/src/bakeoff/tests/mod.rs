use super::*;

use std::num::{NonZeroU32, NonZeroUsize};

use helena::{
    ClipDuration, FrameSeq, GlobalLatent, GuidanceScale, SampleRate, SeedPolicy, Temperature,
};
use helena_model::{Denoiser, DenoiserConfig, MlpDenoiserConfig};

fn latent_clock(fps: u32) -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(fps).unwrap(),
        NonZeroU32::new(1).unwrap(),
    )
}

/// A single-item `z_global` conditioning of width `cond.len()`.
fn cond(values: &[f32]) -> CoreConditioning {
    let global =
        GlobalLatent::new(Tensor::new([1, values.len()], values.to_vec()).unwrap()).unwrap();
    CoreConditioning::new().with_global(global)
}

/// A continuous `[1, 2]` target.
fn target2(values: [f32; 2]) -> Latent<Continuous> {
    Latent::<Continuous>::new(
        FrameSeq::new(1, 2, values.to_vec()).unwrap(),
        latent_clock(2),
    )
}

/// Stochastic generation params at a positive temperature.
fn stochastic_params() -> GenerationParams {
    GenerationParams {
        duration: ClipDuration::new(1.0).unwrap(),
        seed: SeedPolicy::Seeded {
            seed: Seed(0),
            temperature: Temperature::new(1.0).unwrap(),
        },
        guidance: GuidanceScale::NEUTRAL,
    }
}

fn mlp_denoiser() -> impl Denoiser + Clone {
    MlpDenoiserConfig {
        latent_dim: 2,
        cond_dim: 2,
        time_dim: 4,
        hidden_dim: 8,
    }
    .build_denoiser(&helena_model::cpu_device())
}

fn prior() -> DiffusionPrior<impl Denoiser + Clone> {
    DiffusionPrior {
        denoiser: mlp_denoiser(),
        normalization: LatentNorm::new(vec![0.0; 2], vec![1.0; 2], LatentNorm::DEFAULT_EPS)
            .unwrap(),
        schedule: CosineSchedule::default(),
        time_base: latent_clock(2),
    }
}

fn bootstrap() -> ClusterBootstrap {
    ClusterBootstrap::new(NonZeroUsize::new(64).unwrap(), 0.95, 0).unwrap()
}

fn one_batch() -> TrainBatch {
    TrainBatch {
        conditioning: cond(&[1.0, -1.0]),
        target: target2([0.2, -0.1]),
    }
}

mod per_snr;
mod step_gap;
