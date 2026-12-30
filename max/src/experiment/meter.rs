//! Range checks for the captured circuit measurements.

use super::{
    TransientError,
    estimate::{Estimate, exact},
};
use std::ops::{Add, Div, Mul, Sub};

/// A nonzero factor can underflow before a later factor restores the scale.
/// Keep that failure through the whole expression, including additions.
#[derive(Clone, Copy)]
pub(super) struct Meter(Option<Estimate>);

pub(super) fn meter(value: f64) -> Meter {
    Meter::from(exact(value))
}

impl Meter {
    pub(super) fn tighten(self, equivalent: Self) -> Self {
        match (self.0, equivalent.0) {
            (Some(term), Some(other)) => Self(Some(term.tighten(other))),
            _ => self,
        }
    }

    pub(super) fn reading(self) -> Result<f64, TransientError> {
        self.reading_at(0.0)
    }

    pub(super) fn reading_at(self, reference: f64) -> Result<f64, TransientError> {
        let term = self.0.ok_or(TransientError::Resolution)?;
        // The caller diagnoses nonfinite readings in the appropriate units.
        if term.value.is_finite() && !term.resolved(term.value.abs().max(reference.abs())) {
            return Err(TransientError::Resolution);
        }
        Ok(term.value)
    }

    pub(super) fn joules(self) -> Result<f64, TransientError> {
        let value = self.reading()?;
        if value.is_finite() {
            Ok(value)
        } else {
            Err(TransientError::Energy)
        }
    }
}

fn scaled(term: Estimate, exact_zero: bool) -> Option<Estimate> {
    (!term.value.is_subnormal() && (term.value != 0.0 || exact_zero)).then_some(term)
}

impl From<Estimate> for Meter {
    fn from(term: Estimate) -> Self {
        Self(Some(term))
    }
}

impl From<u8> for Meter {
    fn from(value: u8) -> Self {
        meter(f64::from(value))
    }
}

impl Add for Meter {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self(self.0.zip(rhs.0).map(|(x, y)| x + y))
    }
}

impl Sub for Meter {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self(self.0.zip(rhs.0).map(|(x, y)| x - y))
    }
}

impl Mul for Meter {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self(
            self.0
                .zip(rhs.0)
                .and_then(|(x, y)| scaled(x * y, x.value == 0.0 || y.value == 0.0)),
        )
    }
}

impl Div for Meter {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        Self(
            self.0
                .zip(rhs.0)
                .and_then(|(x, y)| scaled(x / y, x.value == 0.0)),
        )
    }
}
