use std::num::NonZeroUsize;

use helena::{ChannelLayout, Error, Pcm, SampleRate};
use helena_dsp::{FrameSpec, SpectralLadder};

use super::*;

fn nz(n: usize) -> NonZeroUsize {
    NonZeroUsize::new(n).unwrap()
}

fn rate() -> SampleRate {
    SampleRate::try_from(16_000).unwrap()
}

/// A mono clip at the 16 kHz test rate.
fn mono(samples: Vec<f32>) -> Pcm {
    Pcm::new(rate(), ChannelLayout::Mono, samples).unwrap()
}

fn sine(frames: usize, freq: f32) -> Pcm {
    use std::f32::consts::TAU;
    let sr = 16_000.0;
    let samples = (0..frames)
        .map(|i| (TAU * freq * i as f32 / sr).sin())
        .collect();
    mono(samples)
}

/// A ladder of a single rung at `window` (75% overlap), the form the
/// single-resolution tests need now that the ladder is the metric's argument.
fn one(window: usize) -> SpectralLadder {
    SpectralLadder::new(vec![FrameSpec::from_window(nz(window)).unwrap()]).unwrap()
}

/// A small two-rung ladder (windows 16 and 32) for the short test clips.
fn small_set() -> SpectralLadder {
    SpectralLadder::new(vec![
        FrameSpec::from_window(nz(16)).unwrap(),
        FrameSpec::from_window(nz(32)).unwrap(),
    ])
    .unwrap()
}

mod metric;
mod properties;
mod responsiveness;
mod validation;
