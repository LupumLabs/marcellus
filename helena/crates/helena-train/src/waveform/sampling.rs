use std::num::NonZeroUsize;

use helena::{Error, Result};
use rand::Rng;
use rand::rngs::StdRng;

/// How a coordinate MLP sees a waveform target during optimization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WaveformMlpSampling {
    /// Train on every frame in the target each optimization step.
    Full,
    /// Train on a deterministic seeded sample of target frames per step.
    FramesPerStep(NonZeroUsize),
}

impl WaveformMlpSampling {
    /// A full-target optimization step.
    pub const fn full() -> Self {
        Self::Full
    }

    /// A sampled optimization step.
    pub const fn frames_per_step(frames: NonZeroUsize) -> Self {
        Self::FramesPerStep(frames)
    }

    /// Stable lowercase report name.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Full => "full",
            Self::FramesPerStep(_) => "sampled",
        }
    }

    /// Frame rows materialized per optimization step for a target of `target_frames`.
    pub fn effective_frames_per_step(self, target_frames: usize) -> Result<usize> {
        if target_frames == 0 {
            return Err(Error::validation(
                "waveform_mlp target must contain at least one frame",
            ));
        }
        match self {
            Self::Full => Ok(target_frames),
            Self::FramesPerStep(frames) => {
                let frames = frames.get();
                if frames > target_frames {
                    return Err(Error::validation(format!(
                        "waveform_mlp sampled frames_per_step {frames} exceeds target frame count {target_frames}"
                    )));
                }
                Ok(frames)
            }
        }
    }
}

/// Step-local stochastic policy for waveform MLP training.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WaveformMlpTrainingPolicy {
    sampling: WaveformMlpSampling,
    seed: u64,
}

impl WaveformMlpTrainingPolicy {
    /// Build a policy with an explicit sampling mode and host RNG seed.
    pub const fn new(sampling: WaveformMlpSampling, seed: u64) -> Self {
        Self { sampling, seed }
    }

    /// Full-target training with an explicit seed for API symmetry.
    pub const fn full(seed: u64) -> Self {
        Self {
            sampling: WaveformMlpSampling::Full,
            seed,
        }
    }

    /// Sampling mode used by this trainer.
    pub const fn sampling(self) -> WaveformMlpSampling {
        self.sampling
    }

    /// Seed for host-side frame sampling.
    pub const fn seed(self) -> u64 {
        self.seed
    }
}

pub(super) fn sampled_frame_indices_for_policy(
    sampling: WaveformMlpSampling,
    rng: &mut StdRng,
    target_frames: usize,
) -> Result<Option<Vec<usize>>> {
    let frames_per_step = match sampling {
        WaveformMlpSampling::Full => return Ok(None),
        WaveformMlpSampling::FramesPerStep(frames) => frames.get(),
    };
    if frames_per_step > target_frames {
        return Err(Error::validation(format!(
            "waveform_mlp sampled frames_per_step {frames_per_step} exceeds target frame count {target_frames}"
        )));
    }
    let start = rng.random_range(0..target_frames);
    let stride = random_coprime_stride(rng, target_frames);
    let mut indices = Vec::with_capacity(frames_per_step);
    let mut frame = start;
    for offset in 0..frames_per_step {
        indices.push(frame);
        if offset + 1 < frames_per_step {
            frame = wrapping_mod_add(frame, stride, target_frames);
        }
    }
    Ok(Some(indices))
}

fn random_coprime_stride(rng: &mut StdRng, frames: usize) -> usize {
    if frames <= 1 {
        return 1;
    }
    let mut stride = rng.random_range(1..frames);
    for _ in 1..frames {
        if gcd(stride, frames) == 1 {
            return stride;
        }
        stride += 1;
        if stride == frames {
            stride = 1;
        }
    }
    1
}

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn wrapping_mod_add(value: usize, increment: usize, modulus: usize) -> usize {
    debug_assert!(increment < modulus);
    if value >= modulus - increment {
        value - (modulus - increment)
    } else {
        value + increment
    }
}
