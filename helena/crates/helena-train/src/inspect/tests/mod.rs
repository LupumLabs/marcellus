use std::num::NonZeroU32;

use helena::{
    AnyLatent, Conditioning, Continuous, Error, FrameSeq, GlobalLatent, Latent, SampleRate,
    TemporalLatent, Tensor, TimeBase, TokenGrid, Tokens,
};

use super::*;

fn moments(stats: &LatentStats) -> Moments {
    stats.moments.expect("finite values present")
}

fn time_base() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        NonZeroU32::new(480).unwrap(),
    )
}

/// A single-item `z_global` conditioning of width `values.len()`.
fn global(values: impl Into<Vec<f32>>) -> GlobalLatent {
    let values = values.into();
    GlobalLatent::new(Tensor::new([1, values.len()], values).unwrap()).unwrap()
}

/// A continuous edge latent from `[frames, dim]` values.
fn continuous(frames: usize, dim: usize, values: Vec<f32>) -> AnyLatent {
    AnyLatent::Continuous(Latent::<Continuous>::new(
        FrameSeq::new(frames, dim, values).unwrap(),
        time_base(),
    ))
}

/// A token edge latent from per-codebook streams.
fn tokens(streams: Vec<Vec<u32>>) -> AnyLatent {
    AnyLatent::Tokens(Latent::<Tokens>::new(
        TokenGrid::new(streams).unwrap(),
        time_base(),
    ))
}

mod conditioning;
mod continuous;
mod output;
mod properties;
mod tokens;
