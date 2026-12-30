use helena::{Error, Result};

use super::SweepStepCount;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(in crate::commands::sweep) struct SweepRange {
    low: f32,
    high: f32,
}

impl SweepRange {
    pub(in crate::commands::sweep::controls) fn new(low: f32, high: f32) -> Result<Self> {
        if !low.is_finite() || !high.is_finite() {
            return Err(Error::validation("--low and --high must be finite"));
        }
        if low == high {
            return Err(Error::validation(
                "--low and --high must differ to form a sweep",
            ));
        }
        Ok(Self { low, high })
    }

    pub(in crate::commands::sweep) fn low(self) -> f32 {
        self.low
    }

    pub(in crate::commands::sweep) fn high(self) -> f32 {
        self.high
    }

    pub(in crate::commands::sweep) fn value_at(self, index: usize, steps: SweepStepCount) -> f32 {
        if index == 0 {
            return self.low;
        }
        if index == steps.last_index() {
            return self.high;
        }

        self.low + (self.high - self.low) * (index as f32 / steps.last_index() as f32)
    }
}
