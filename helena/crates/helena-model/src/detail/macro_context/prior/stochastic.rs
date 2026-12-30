use burn::prelude::*;
use helena::{Error, Result};
use rand::Rng;
use rand_chacha::ChaCha12Rng;
use rand_core::SeedableRng;
use rand_distr::StandardNormal;
use serde::{Deserialize, Serialize};

use super::{CODE_FRAMES_PER_TOKEN, LOCATION_MLP_CHANNELS, MODEL_CHANNELS, joint_code_channels};
use crate::detail::MAX_HAAR_MACRO_PRIOR_LANES;

const MAX_STANDARD_NOISE: f32 = 4.0;
pub(super) const STOCHASTIC_INNOVATION_VALUES: usize = MODEL_CHANNELS;

/// Versioned host-side innovation law shared by training and inference.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum HaarMacroInnovationDrawPolicy {
    /// `rand_chacha` 0.9.0 ChaCha12, `rand_core` 0.9.5 seed expansion, and
    /// `rand_distr` 0.5.1 `StandardNormal<f32>`, clamped to `[-4, 4]`.
    #[serde(
        rename = "haar_macro_innovation_chacha12_rand_chacha_0_9_0_rand_core_0_9_5_rand_distr_0_5_1_normal_f32_clamp_v1"
    )]
    ChaCha12NormalF32ClampV1,
}

/// The only innovation law accepted by the stochastic physical topology.
pub const HAAR_MACRO_INNOVATION_DRAW_POLICY: HaarMacroInnovationDrawPolicy =
    HaarMacroInnovationDrawPolicy::ChaCha12NormalF32ClampV1;

/// Semantic seed for one caller-owned innovation stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct HaarMacroInnovationSeed(u64);

impl HaarMacroInnovationSeed {
    /// Bind a seed to the versioned innovation capability.
    pub const fn new(seed: u64) -> Self {
        Self(seed)
    }

    /// Seed expanded by the versioned draw policy.
    pub const fn get(self) -> u64 {
        self.0
    }
}

/// Closed vocabulary of stochastic physical output supports.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HaarMacroStochasticPhysicalSupport {
    /// Schema-8 open normalized interval `(-8, 8)`.
    Cap8V1,
    /// Schema-9 open normalized interval `(-64, 64)`.
    Cap64V1,
}

impl HaarMacroStochasticPhysicalSupport {
    /// Positive endpoint excluded from this support.
    pub const fn limit(self) -> f32 {
        match self {
            Self::Cap8V1 => 8.0,
            Self::Cap64V1 => 64.0,
        }
    }

    pub(super) fn interior_maximum(self) -> f32 {
        f32::from_bits(self.limit().to_bits() - 1)
    }
}

/// Extra learned scalars in the stochastic innovation projection.
pub const HAAR_MACRO_STOCHASTIC_INNOVATION_PARAMETER_DELTA: usize =
    STOCHASTIC_INNOVATION_VALUES * LOCATION_MLP_CHANNELS;

/// Learned weights in the bias-free `1 -> 32 -> 32 -> 16` local filter.
pub const HAAR_MACRO_LOCAL_INNOVATION_PARAMETER_DELTA: usize =
    32 * 5 + 32 * 32 * 5 + joint_code_channels() * 32 * 5;

/// Host-owned bounded standardized noise for one predicted macro token.
#[derive(Clone, Debug, PartialEq)]
pub struct HaarMacroNoise {
    pub(super) batch: usize,
    pub(super) values: Vec<f32>,
}

/// Host-owned bounded innovation for one implicit physical sample.
#[derive(Clone, Debug, PartialEq)]
pub struct HaarMacroInnovation {
    batch: usize,
    values: Vec<f32>,
}

/// Replayable bounded innovation capability with a fixed serialized draw law.
#[derive(Clone)]
pub struct HaarMacroInnovationStream {
    rng: ChaCha12Rng,
}

impl HaarMacroInnovationStream {
    /// Start a stream from one semantic seed.
    pub fn new(seed: HaarMacroInnovationSeed) -> Self {
        Self {
            rng: ChaCha12Rng::seed_from_u64(seed.get()),
        }
    }

    /// Draw one complete batch-major, coordinate-minor innovation.
    pub fn draw(&mut self, batch: usize) -> Result<HaarMacroInnovation> {
        let count = batch
            .checked_mul(HaarMacroInnovation::values_per_batch())
            .ok_or_else(|| {
                Error::validation("macro prior innovation draw count overflows usize")
            })?;
        let mut values = Vec::new();
        values.try_reserve_exact(count).map_err(|error| {
            Error::validation(format!(
                "cannot allocate macro prior innovation draw: {error}"
            ))
        })?;
        for _ in 0..count {
            values.push(self.rng.sample::<f32, _>(StandardNormal).clamp(-4.0, 4.0));
        }
        HaarMacroInnovation::new(batch, values)
    }

    /// Draw sample one completely before sample two.
    pub fn draw_pair(
        &mut self,
        batch: usize,
    ) -> Result<(HaarMacroInnovation, HaarMacroInnovation)> {
        let first = self.draw(batch)?;
        let second = self.draw(batch)?;
        Ok((first, second))
    }

    /// Versioned law implemented by this stream.
    pub const fn policy(&self) -> HaarMacroInnovationDrawPolicy {
        HAAR_MACRO_INNOVATION_DRAW_POLICY
    }
}

impl HaarMacroInnovation {
    /// Batch lanes represented by this validated innovation.
    pub const fn batch(&self) -> usize {
        self.batch
    }

    /// Innovation coordinates required for each batch lane.
    pub const fn values_per_batch() -> usize {
        STOCHASTIC_INNOVATION_VALUES
    }

    /// Borrow batch-major, coordinate-minor validated values.
    pub fn values(&self) -> &[f32] {
        &self.values
    }

    /// Validate explicit caller-owned innovation before device allocation.
    pub fn new(batch: usize, values: Vec<f32>) -> Result<Self> {
        if !(1..=MAX_HAAR_MACRO_PRIOR_LANES).contains(&batch) {
            return Err(Error::validation(format!(
                "macro prior innovation batch must be in 1..={MAX_HAAR_MACRO_PRIOR_LANES}, got {batch}"
            )));
        }
        let expected = batch
            .checked_mul(Self::values_per_batch())
            .ok_or_else(|| Error::validation("macro prior innovation shape overflows usize"))?;
        if values.len() != expected {
            return Err(Error::shape(
                vec![batch, Self::values_per_batch()],
                vec![values.len()],
            ));
        }
        if let Some((index, value)) = values
            .iter()
            .copied()
            .enumerate()
            .find(|(_, value)| !value.is_finite() || value.abs() > MAX_STANDARD_NOISE)
        {
            return Err(Error::validation(format!(
                "macro prior innovation at index {index} must be finite and within [-{MAX_STANDARD_NOISE}, {MAX_STANDARD_NOISE}], got {value}"
            )));
        }
        Ok(Self { batch, values })
    }

    /// Zero-innovation diagnostic for a positive bounded batch.
    pub fn zeros(batch: usize) -> Result<Self> {
        if !(1..=MAX_HAAR_MACRO_PRIOR_LANES).contains(&batch) {
            return Err(Error::validation(format!(
                "macro prior innovation batch must be in 1..={MAX_HAAR_MACRO_PRIOR_LANES}, got {batch}"
            )));
        }
        let count = batch
            .checked_mul(Self::values_per_batch())
            .ok_or_else(|| Error::validation("macro prior innovation shape overflows usize"))?;
        let mut values = Vec::new();
        values.try_reserve_exact(count).map_err(|error| {
            Error::validation(format!("cannot allocate macro prior innovation: {error}"))
        })?;
        values.resize(count, 0.0);
        Self::new(batch, values)
    }

    pub(super) fn into_tensor(self, expected_batch: usize, device: &Device) -> Result<Tensor<2>> {
        if self.batch != expected_batch {
            return Err(Error::shape(vec![expected_batch], vec![self.batch]));
        }
        Ok(Tensor::from_data(
            TensorData::new(self.values, [self.batch, Self::values_per_batch()]),
            device,
        ))
    }
}

impl HaarMacroNoise {
    /// Standardized coordinates required for each batch element.
    pub fn values_per_batch() -> usize {
        joint_code_channels() * CODE_FRAMES_PER_TOKEN
    }

    /// Validate explicit caller-owned noise before device allocation.
    pub fn new(batch: usize, values: Vec<f32>) -> Result<Self> {
        if !(1..=MAX_HAAR_MACRO_PRIOR_LANES).contains(&batch) {
            return Err(Error::validation(format!(
                "macro prior noise batch must be in 1..={MAX_HAAR_MACRO_PRIOR_LANES}, got {batch}"
            )));
        }
        let expected = batch
            .checked_mul(joint_code_channels())
            .and_then(|value| value.checked_mul(CODE_FRAMES_PER_TOKEN))
            .ok_or_else(|| Error::validation("macro prior noise shape overflows usize"))?;
        if values.len() != expected {
            return Err(Error::shape(
                vec![batch, expected / batch],
                vec![values.len()],
            ));
        }
        if let Some((index, value)) = values
            .iter()
            .copied()
            .enumerate()
            .find(|(_, value)| !value.is_finite() || value.abs() > MAX_STANDARD_NOISE)
        {
            return Err(Error::validation(format!(
                "macro prior noise at index {index} must be finite and within [-{MAX_STANDARD_NOISE}, {MAX_STANDARD_NOISE}], got {value}"
            )));
        }
        Ok(Self { batch, values })
    }

    /// Deterministic mean-path noise for a positive batch.
    pub fn zeros(batch: usize) -> Result<Self> {
        if !(1..=MAX_HAAR_MACRO_PRIOR_LANES).contains(&batch) {
            return Err(Error::validation(format!(
                "macro prior noise batch must be in 1..={MAX_HAAR_MACRO_PRIOR_LANES}, got {batch}"
            )));
        }
        let values = batch
            .checked_mul(joint_code_channels())
            .and_then(|value| value.checked_mul(CODE_FRAMES_PER_TOKEN))
            .ok_or_else(|| Error::validation("macro prior noise shape overflows usize"))?;
        let mut noise = Vec::new();
        noise.try_reserve_exact(values).map_err(|error| {
            Error::validation(format!("cannot allocate macro prior noise: {error}"))
        })?;
        noise.resize(values, 0.0);
        Self::new(batch, noise)
    }
}
