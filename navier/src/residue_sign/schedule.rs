use core::num::NonZeroU64;

use super::kernel::{self, RoundBranch};
use super::source::AdmittedSource;
use super::{Budget, Magnitude, Modulus, Refusal, Sign, add_mod, magnitude_word, mul_mod};

struct ReplayLane {
    modulus: u64,
    weighted: u64,
}

/// Each lane is canonical and covers the same source integer.
pub(super) struct AdmittedSchedule {
    lanes: Vec<ReplayLane>,
    all_zero: bool,
    round_bound: u32,
}

impl AdmittedSchedule {
    pub(super) fn new(
        schedule: &[Modulus],
        source: &AdmittedSource<'_>,
        budget: &mut Budget,
    ) -> Result<Self, Refusal> {
        let (lower_bits, upper_bits) = check_ranges(schedule, budget)?;
        check_inverses(schedule, budget)?;
        check_coverage(schedule, lower_bits, source.bound(), budget)?;

        let mut lanes = Vec::new();
        lanes
            .try_reserve_exact(schedule.len())
            .map_err(|_| Refusal::Allocation)?;
        let mut all_zero = true;
        for row in schedule {
            let row = budget.read_modulus_row(row)?;
            let m = NonZeroU64::new(row.modulus).ok_or(Refusal::ReplayInvariant)?;
            let residue = source.residue(m, budget)?;
            all_zero &= residue == 0;
            lanes.push(ReplayLane {
                modulus: m.get(),
                weighted: mul_mod(m.get(), residue, row.cofactor_inverse)?,
            });
        }

        Ok(Self {
            lanes,
            all_zero,
            round_bound: upper_bits + 2,
        })
    }

    pub(super) fn sign(mut self, budget: &mut Budget) -> Result<Sign, Refusal> {
        if self.all_zero {
            return Ok(Sign::Zero);
        }

        let width = self.lanes.len() as u64;
        let grid = (8 * width).next_power_of_two();
        let bits = grid.trailing_zeros();
        let mut flipped = false;
        for _ in 0..self.round_bound {
            budget.begin_round(width)?;
            let mut anchor = 0;
            for lane in &mut self.lanes {
                let ReplayLane { modulus, weighted } = *lane;
                let digit = fractional_digit(modulus, weighted, bits)?;
                anchor = add_mod(grid, anchor, digit)?;
                // Retain the next weighted residue in the same traversal.
                lane.weighted = add_mod(modulus, weighted, weighted)?;
            }

            let branch = kernel::classify(grid, anchor, width).ok_or(Refusal::ReplayInvariant)?;
            match (branch, flipped) {
                (RoundBranch::Positive, false) | (RoundBranch::Negative, true) => {
                    return Ok(Sign::Positive);
                }
                (RoundBranch::Negative, false) | (RoundBranch::Positive, true) => {
                    return Ok(Sign::Negative);
                }
                (RoundBranch::Midpoint, _) => flipped = !flipped,
                (RoundBranch::Seam, _) => {}
            }
        }
        Err(Refusal::ReplayInvariant)
    }
}

fn check_ranges(schedule: &[Modulus], budget: &mut Budget) -> Result<(u32, u32), Refusal> {
    let mut lower = 0;
    let mut upper = 0;
    for (index, row) in schedule.iter().enumerate() {
        let row = budget.read_modulus_row(row)?;
        if row.modulus < 2 {
            return Err(Refusal::InvalidModulus { index });
        }
        if row.cofactor_inverse >= row.modulus {
            return Err(Refusal::InvalidInverse { index });
        }
        let bits = u64::BITS - row.modulus.leading_zeros();
        lower += bits - 1;
        upper += bits;
    }
    Ok((lower, upper))
}

fn check_inverses(schedule: &[Modulus], budget: &mut Budget) -> Result<(), Refusal> {
    for (index, row) in schedule.iter().enumerate() {
        let row = budget.read_modulus_row(row)?;
        let m = row.modulus;
        let mut cofactor = 1;
        for (other_index, other) in schedule.iter().enumerate() {
            if other_index != index {
                let modulus = budget.read_modulus(other)?;
                cofactor = mul_mod(m, cofactor, modulus % m)?;
            }
        }
        if mul_mod(m, cofactor, row.cofactor_inverse)? != 1 {
            return Err(Refusal::InvalidInverse { index });
        }
    }
    Ok(())
}

fn check_coverage(
    schedule: &[Modulus],
    lower_bits: u32,
    bound: &Magnitude,
    budget: &mut Budget,
) -> Result<(), Refusal> {
    let (twice, carry) = bound.mul_word(2);
    // At most one word of product width per modulus.
    if carry != 0 {
        return Err(Refusal::InsufficientCoverage);
    }
    let bits = twice
        .highest_bit()
        .map_or(0, |bit| 64 * bit.limb() + bit.bit() as usize + 1);
    if lower_bits as usize >= bits {
        return Ok(());
    }

    let mut product = magnitude_word(1);
    for row in schedule {
        let modulus = budget.read_modulus(row)?;
        let (next, carry) = product.mul_word(modulus);
        if carry != 0 {
            return Err(Refusal::ReplayInvariant);
        }
        product = next;
        if product
            .limbs()
            .iter()
            .rev()
            .cmp(twice.limbs().iter().rev())
            .is_gt()
        {
            return Ok(());
        }
    }
    Err(Refusal::InsufficientCoverage)
}

fn fractional_digit(modulus: u64, mut remainder: u64, bits: u32) -> Result<u64, Refusal> {
    let mut digit = 0;
    for _ in 0..bits {
        let (bit, next) =
            kernel::quotient_step(modulus, remainder).ok_or(Refusal::ReplayInvariant)?;
        // The grid is at most eight times MAX_MODULI.
        digit = 2 * digit + bit;
        remainder = next;
    }
    Ok(digit)
}
