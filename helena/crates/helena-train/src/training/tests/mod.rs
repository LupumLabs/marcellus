use std::num::{NonZeroU32, NonZeroU64};

use helena::{
    Conditioning, Continuous, Error, FrameSeq, GlobalLatent, Latent, RecipeFingerprint, SampleRate,
    Tensor as HostTensor, TimeBase,
};

use crate::trainer::{TrainBatch, TrainStep, Trainer};

use super::*;

fn nz(n: u64) -> NonZeroU64 {
    NonZeroU64::new(n).expect("nonzero")
}

fn time_base() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        NonZeroU32::new(480).unwrap(),
    )
}

/// A latent clock at `frames_per_second = fps` (stride 1), the old bare `latent_hz`.
fn latent_clock(fps: u32) -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(fps).unwrap(),
        NonZeroU32::new(1).unwrap(),
    )
}

fn recipe(tag: &str) -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(helena::provenance::sha256_hex(
        tag.as_bytes()
    )))
    .expect("valid sha256 fingerprint")
}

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

mod bridge;
mod checkpoint;
mod loop_run;
mod validation;
