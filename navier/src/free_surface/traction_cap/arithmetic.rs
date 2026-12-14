//! Fixed-width products and sums for the four cleared-denominator inequalities.

use super::{Refusal, Stage};
use crate::reference::Register;
use std::cmp::Ordering;

const LIMBS: usize = 16;
pub(super) type Natural = Register<LIMBS>;

pub(super) fn product(factors: [u64; 14], stage: Stage) -> Result<Natural, Refusal> {
    let mut limbs = [0; LIMBS];
    limbs[0] = 1;
    let mut result = Natural::from_limbs(limbs);
    let mut index = 0;
    while index < 14 {
        let (next, carry) = result.mul_word(factors[index]);
        if carry != 0 {
            return Err(Refusal::ArithmeticCapacity(stage));
        }
        result = next;
        index += 1;
    }
    Ok(result)
}

pub(super) fn add(left: &Natural, right: &Natural, stage: Stage) -> Result<Natural, Refusal> {
    let mut result = left.clone();
    if result.overflowing_add(right) {
        Err(Refusal::ArithmeticCapacity(stage))
    } else {
        Ok(result)
    }
}

pub(super) fn compare(left: &Natural, right: &Natural) -> Ordering {
    let mut index = LIMBS;
    while index != 0 {
        index -= 1;
        if left.limbs()[index] < right.limbs()[index] {
            return Ordering::Less;
        }
        if left.limbs()[index] > right.limbs()[index] {
            return Ordering::Greater;
        }
    }
    Ordering::Equal
}
