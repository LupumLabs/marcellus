//! Exact signed accumulation on the binary64-product lattice.

use super::{Register, product::product};
use crate::binary64::{Finite, Nonnegative};
use std::cmp::Ordering;

#[derive(Debug)]
pub(super) struct Capacity;

pub(super) fn add(target: &mut Register<66>, value: &Register<66>) -> Result<(), Capacity> {
    if target.overflowing_add(value) {
        Err(Capacity)
    } else {
        Ok(())
    }
}

pub(super) struct SignedSum {
    pub(super) positive: Register<66>,
    pub(super) negative: Register<66>,
}

impl SignedSum {
    pub(super) fn product(
        &mut self,
        rate: Nonnegative,
        value: Finite,
        subtract: bool,
    ) -> Result<(), Capacity> {
        let magnitude = product(rate, value.magnitude());
        if value.is_negative() != subtract {
            add(&mut self.negative, &magnitude)
        } else {
            add(&mut self.positive, &magnitude)
        }
    }

    pub(super) fn magnitude(mut self) -> Register<66> {
        if matches!(self.positive.compare(&self.negative), Ordering::Less) {
            self.negative.subtract(&self.positive);
            self.negative
        } else {
            self.positive.subtract(&self.negative);
            self.positive
        }
    }
}
