//! Exact affine squared-discrepancy account from completed residual evidence.
//!
//! The account is `4 E0 + C`, where `E0` is the original squared X discrepancy
//! and `C = 4 (Qp + Qt) + 8 H Qk`. Its trajectory interpretation requires the
//! separate same-reference evolution theorem; the allowance alone is not an
//! unconditional trajectory-error certificate.

use super::*;

const DURATION_LIMBS: usize = 17;

/// Fixed precharged limb-work credits for one atomic construction batch.
/// Three products have at most 160 by 17 limbs; zeros do not reduce the debit.
pub const EVOLUTION_WORK_BOUND: u64 = 1_048_576;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvolutionEnergyRefusal {
    Budget,
    Cancelled,
    Capacity,
}

/// Immutable affine account borrowing the completed original-owner charge.
/// No numeric initial-discrepancy evaluator or reference-authority token is
/// supplied. Dropping this view never changes its originating charge.
#[derive(Debug)]
#[must_use = "the bound borrows its originating completed charge"]
pub struct EvolutionEnergyBound<'q, 'r, 'o> {
    charge: &'q SquaredResidualCharge<'r, 'o>,
    allowance: Register<160>,
    denominator: NonZeroRegister<160>,
}

/// Additional source live values beyond the borrowed charge, including 32 KiB
/// for bounded arithmetic/initializer values. This is not a compiler/ABI
/// stack-allocation bound.
pub const EVOLUTION_WORKSPACE_BYTES: usize =
    std::mem::size_of::<EvolutionEnergyBound<'static, 'static, 'static>>() + 32 * 1024;
const _: () = assert!(EVOLUTION_WORKSPACE_BYTES <= 40 * 1024);

impl<'q, 'r, 'o> EvolutionEnergyBound<'q, 'r, 'o> {
    pub const fn initial_squared_multiplier(&self) -> u32 {
        4
    }

    /// The exact nonnegative C in `4 E0 + C`, with no floating conversion.
    pub const fn residual_allowance(&self) -> SquaredRatio<'_> {
        SquaredRatio {
            numerator: &self.allowance,
            denominator: &self.denominator,
        }
    }

    pub const fn charge(&self) -> &'q SquaredResidualCharge<'r, 'o> {
        self.charge
    }
}

fn shifted_duration_word(value: u64, shift: usize) -> Calc<Register<DURATION_LIMBS>> {
    let index = shift / 64;
    let offset = (shift % 64) as u32;
    if index >= DURATION_LIMBS {
        return Err(arithmetic::Capacity);
    }
    let mut limbs = [0; DURATION_LIMBS];
    limbs[index] = value << offset;
    if offset != 0 {
        let high = value >> (64 - offset);
        if index + 1 < DURATION_LIMBS {
            limbs[index + 1] = high;
        } else if high != 0 {
            return Err(arithmetic::Capacity);
        }
    }
    Ok(Register::from_limbs(limbs))
}

/// Exact positive binary64 H=N_H/D_H, using the existing canonical decoder.
/// Seventeen limbs cover every finite binary64 numerator/denominator.
fn duration_ratio(word: u64) -> Calc<(Register<DURATION_LIMBS>, Register<DURATION_LIMBS>)> {
    let value = match parts(word) {
        Some(value) if !value.negative && value.mantissa != 0 => value,
        _ => return Err(arithmetic::Capacity),
    };
    if value.exponent >= 0 {
        Ok((
            shifted_duration_word(value.mantissa, value.exponent as usize)?,
            arithmetic::natural(1)?,
        ))
    } else {
        Ok((
            arithmetic::natural(value.mantissa)?,
            shifted_duration_word(1, (-value.exponent) as usize)?,
        ))
    }
}

fn allowance(
    charge: &SquaredResidualCharge<'_, '_>,
) -> Calc<(Register<160>, NonZeroRegister<160>)> {
    // The original stored duration is authoritative; recorded clocks are not.
    let (duration_numerator, duration_denominator) =
        duration_ratio(charge.receipt.duration.to_bits())?;
    let momentum = arithmetic::add(&charge.components[0], &charge.components[1])?;
    let momentum = arithmetic::mul_word(&momentum, 4)?;
    let momentum: Register<160> = arithmetic::multiply(&momentum, &duration_denominator)?;
    let kinematic: Register<160> =
        arithmetic::multiply(&charge.components[2], &duration_numerator)?;
    let kinematic = arithmetic::mul_word(&kinematic, 8)?;
    let numerator = arithmetic::add(&momentum, &kinematic)?;
    let denominator = arithmetic::multiply(charge.denominator.register(), &duration_denominator)?;
    let denominator = match NonZeroRegister::new(denominator) {
        Some(value) => value,
        None => return Err(arithmetic::Capacity),
    };
    Ok((numerator, denominator))
}

impl<'r, 'o> SquaredResidualCharge<'r, 'o> {
    /// Precharges one bounded atomic batch, then forms the exact common-D
    /// numerator `4(P+T)D_H + 8 N_H K` and denominator `D D_H`.
    ///
    /// Insufficient work leaves the budget unchanged. As with residual
    /// assessment, cancellation is observed after the fixed debit. Every
    /// refusal leaves this charge and its owner borrow intact and usable.
    /// A 160-limb overflow refuses; no guaranteed-fit claim is made.
    pub fn evolution_energy_bound<'q>(
        &'q self,
        budget: &mut Budget,
    ) -> Result<EvolutionEnergyBound<'q, 'r, 'o>, EvolutionEnergyRefusal> {
        match budget.charge_core(EVOLUTION_WORK_BOUND) {
            Ok(()) => (),
            Err(BudgetCoreFailure::Work) => return Err(EvolutionEnergyRefusal::Budget),
            Err(BudgetCoreFailure::Cancelled) => return Err(EvolutionEnergyRefusal::Cancelled),
        }
        let (allowance, denominator) = match allowance(self) {
            Ok(value) => value,
            Err(_) => return Err(EvolutionEnergyRefusal::Capacity),
        };
        Ok(EvolutionEnergyBound {
            charge: self,
            allowance,
            denominator,
        })
    }
}

#[cfg(test)]
mod tests;
