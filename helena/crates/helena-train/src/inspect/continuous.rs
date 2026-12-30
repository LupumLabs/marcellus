use helena::Tensor;
use helena::stats::MomentAccumulator;
use serde::{Deserialize, Serialize};

/// First- and second-order summary of finite `f32` values.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Moments {
    pub min: f32,
    pub max: f32,
    pub mean: f64,
    /// Population standard deviation.
    pub std: f64,
    pub l2_norm: f64,
    pub mean_abs: f64,
}

/// Folds the shared moment core plus the L2/absolute aggregates inspection adds,
/// and tallies non-finite values rather than rejecting them.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct LatentAccumulator {
    moments: MomentAccumulator,
    non_finite: usize,
    sum_abs: f64,
    sum_sq: f64,
}

impl LatentAccumulator {
    fn push(&mut self, v: f32) {
        if !self.moments.push(v) {
            self.non_finite += 1;
            return;
        }
        let x = v as f64;
        self.sum_abs += x.abs();
        self.sum_sq += x * x;
    }

    pub(super) fn push_values(&mut self, values: &[f32]) {
        for &v in values {
            self.push(v);
        }
    }

    pub(super) fn finish(&self) -> LatentStats {
        let moments = (!self.moments.is_empty()).then(|| Moments {
            min: self.moments.min(),
            max: self.moments.max(),
            mean: self.moments.mean(),
            std: self.moments.std(),
            l2_norm: self.sum_sq.sqrt(),
            mean_abs: self.sum_abs / self.moments.count() as f64,
        });
        LatentStats {
            count: self.moments.count() as usize + self.non_finite,
            non_finite: self.non_finite,
            moments,
        }
    }
}

/// Distribution summary of a continuous latent.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct LatentStats {
    pub count: usize,
    pub non_finite: usize,
    pub moments: Option<Moments>,
}

impl LatentStats {
    /// Summarize a flat slice of `f32` values.
    pub fn of_values(values: &[f32]) -> Self {
        let mut acc = LatentAccumulator::default();
        acc.push_values(values);
        acc.finish()
    }

    /// Summarize a host tensor's elements.
    pub fn of_tensor(tensor: &Tensor) -> Self {
        Self::of_values(tensor.data())
    }

    /// Finite elements used for moments.
    pub fn finite(&self) -> usize {
        self.count - self.non_finite
    }
}
