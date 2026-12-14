//! Substep operands synthesised from a checked reference and a barrier
//! schedule.
//!
//! Cell `i` of width `W` with accepted `V_i`, `D_i`, `eps_i` is split into
//! `s` substeps of width `h = W/s`. From `r0 = 0`, the admitted initial
//! error, substep `j` with barrier `b_j` gets
//!
//! ```text
//! alpha  = up(C D + (C (V + b))^2/(4 nu))
//! E      = up(T_n(h alpha))
//! r_next = up(E r0 + eps (E - 1)/alpha)          alpha > 0
//! r_next = up(r0 + eps h)                        alpha = 0
//! ```
//!
//! with `up(x) = ceil(x 2^k)/2^k`, the least multiple of `2^-k` at or above
//! `x`. Each argument is an exact rational (a quotient is a product by an
//! exact reciprocal) and `up` is one exact integer ceiling, so every rounding
//! is outward: `alpha` meets the rate check, `E >= T_n(h alpha)` is what
//! the Taylor check admits, and `alpha r_next >= alpha E r0 + eps (E - 1)` is
//! the handoff.
//!
//! The synthesiser adds no premise. Every substep goes through
//! [`check_continuation_substep`], the records through
//! [`ContinuationChain::new`] and the chain through
//! [`ContinuationChain::bind_reference`]; their refusals propagate, and the
//! result is as `Conditional` as a supplied chain.

use super::super::CertificateRefusal;
use super::super::OPERAND_BITS;
use super::super::arithmetic::CertificateRational;
use super::super::problem::TerminalProblem3;
use super::super::reference::{ReferenceResidualCertificate, ReferencedChain};
use super::super::verdict::admitted;
use super::{
    CONTINUATION_TAYLOR_BITS, CONTINUATION_TAYLOR_ORDER, ContinuationChain, ContinuationRestart,
    ContinuationSubstep, ConvectionFactor, at_most, check_continuation_substep, convection_binding,
    restart_checks,
};
use std::num::NonZeroU32;

/// Finest rounding grid `2^-k` for which `2^k` fits `OPERAND_BITS`.
/// The checker also requires each reduced numerator to fit (`OperandWidth`).
pub const SYNTHESIS_GRID_BITS: u32 = OPERAND_BITS - 1;

/// Why [`SynthesisPlan::new`] refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum SynthesisPlanRefusal {
    #[error("Taylor order is outside 1..={CONTINUATION_TAYLOR_ORDER}")]
    TaylorOrder,
    #[error("synthesis grid exponent is outside 1..={SYNTHESIS_GRID_BITS}")]
    Grid,
    #[error("synthesis barrier schedule is empty")]
    EmptySchedule,
    #[error("synthesis barrier {substep}: {refusal}")]
    Barrier {
        /// Index of the barrier, from zero.
        substep: usize,
        /// The barrier is too wide or negative.
        #[source]
        refusal: CertificateRefusal,
    },
}

/// How to split the reference cells and round the synthesised operands.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SynthesisPlan {
    substeps_per_cell: NonZeroU32,
    taylor_order: u32,
    grid_bits: u32,
    barriers: Vec<CertificateRational>,
}

impl SynthesisPlan {
    /// `barriers` holds one `b_j` per substep, in time order. Checks the
    /// Taylor order, grid, and nonempty schedule, then each barrier's
    /// width and sign.
    pub fn new(
        substeps_per_cell: NonZeroU32,
        taylor_order: u32,
        grid_bits: u32,
        barriers: Vec<CertificateRational>,
    ) -> Result<Self, SynthesisPlanRefusal> {
        if taylor_order == 0 || taylor_order > CONTINUATION_TAYLOR_ORDER {
            return Err(SynthesisPlanRefusal::TaylorOrder);
        }
        if grid_bits == 0 || grid_bits > SYNTHESIS_GRID_BITS {
            return Err(SynthesisPlanRefusal::Grid);
        }
        if barriers.is_empty() {
            return Err(SynthesisPlanRefusal::EmptySchedule);
        }
        for (substep, barrier) in barriers.iter().enumerate() {
            let refused = |refusal| SynthesisPlanRefusal::Barrier { substep, refusal };
            admitted(barrier).map_err(refused)?;
            if barrier.is_negative() {
                return Err(refused(CertificateRefusal::NegativeOperand));
            }
        }
        Ok(Self {
            substeps_per_cell,
            taylor_order,
            grid_bits,
            barriers,
        })
    }
    /// `s`, the substeps of one reference cell.
    pub fn substeps_per_cell(&self) -> NonZeroU32 {
        self.substeps_per_cell
    }
    /// `n` in `T_n`, shared by every substep.
    pub fn taylor_order(&self) -> u32 {
        self.taylor_order
    }
    /// `k`: `alpha`, `E` and `r_next` are rounded up to `2^-k`.
    pub fn grid_bits(&self) -> u32 {
        self.grid_bits
    }
    /// One barrier `b_i` per substep, in order.
    pub fn barriers(&self) -> &[CertificateRational] {
        &self.barriers
    }
}

/// Why [`synthesise_chain`] refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum SynthesisRefusal {
    /// The barrier count differs from the reference cell count times the split.
    #[error("synthesis barrier schedule does not have one barrier per substep")]
    ScheduleShape,
    /// The partition capacity or the storage for the resulting chain could not be reserved.
    #[error("cannot allocate storage for the synthesised chain")]
    Allocation,
    /// Substep `substep` (from zero) could not be formed or was refused by
    /// [`check_continuation_substep`].
    #[error("synthesised substep {substep}: {refusal}")]
    Substep {
        /// Index of the substep, from zero.
        substep: usize,
        /// The refusal of that substep.
        refusal: CertificateRefusal,
    },
    /// The problem identity, convection binding, restart, reference forcing,
    /// ceiling, partition arithmetic, chain admission or reference binding
    /// was refused.
    #[error(transparent)]
    Chain(#[from] CertificateRefusal),
}

/// Synthesises, checks and binds the chain of `plan` on the cells of
/// `residual` at the factor `C`. Checks the barrier count (`ScheduleShape`)
/// and the problem identity (`Chain(ReferenceMismatch)`), then the convection
/// binding, restart constants, reference forcing and each `V + b` against the
/// restart ceiling before reserving storage or computing any substep. Each
/// substep goes through [`check_continuation_substep`] before
/// [`ContinuationChain::new`] and [`ContinuationChain::bind_reference`].
pub fn synthesise_chain(
    problem: &TerminalProblem3,
    residual: &ReferenceResidualCertificate,
    factor: &ConvectionFactor,
    plan: &SynthesisPlan,
    restart: ContinuationRestart,
) -> Result<ReferencedChain, SynthesisRefusal> {
    let reference = residual.reference();
    let split = plan.substeps_per_cell.get() as usize;
    let cells = reference.cells();
    let residuals = residual.cells();
    let record_count = plan.barriers.len();
    if cells.len().checked_mul(split) != Some(record_count) || residuals.len() != cells.len() {
        return Err(SynthesisRefusal::ScheduleShape);
    }
    if problem.id() != reference.problem() {
        return Err(CertificateRefusal::ReferenceMismatch.into());
    }
    let radius = reference.analytic_radius();
    let order = reference.support().order();
    convection_binding(problem, radius, order, factor)?;
    let nu = CertificateRational::exact(problem.viscosity());
    restart_checks(&nu, &restart)?;
    if !reference.forcing_within(&restart.forcing)? {
        return Err(CertificateRefusal::ForcingExceeded.into());
    }
    for (substep, barrier) in plan.barriers.iter().enumerate() {
        let reach = cells[substep / split]
            .velocity()
            .add(barrier)
            .map_err(CertificateRefusal::from)?;
        if !at_most(&reach, &restart.ceiling)? {
            return Err(CertificateRefusal::CeilingExceeded { substep }.into());
        }
    }

    let time_count = record_count
        .checked_add(1)
        .ok_or(SynthesisRefusal::Allocation)?;
    let width = reference
        .width()
        .multiply(&CertificateRational::new(
            1,
            u128::from(plan.substeps_per_cell.get()),
        )?)
        .map_err(CertificateRefusal::from)?;
    let mut incoming = reference.initial_error();
    let mut now = CertificateRational::zero();
    let mut times = Vec::new();
    let mut records = Vec::new();
    push_bounded(&mut times, now.clone(), time_count)?;
    for (substep, barrier) in plan.barriers.iter().enumerate() {
        let cell = &cells[substep / split];
        let eps = &residuals[substep / split];
        let refused = |refusal| SynthesisRefusal::Substep { substep, refusal };
        let operands = Draft {
            nu: &nu,
            width: &width,
            velocity: cell.velocity(),
            derivative: cell.derivative(),
            residual: eps.residual(),
            barrier,
            factor,
            plan,
        }
        .operands(&incoming)
        .map_err(refused)?;
        let record = check_continuation_substep(&nu, &operands).map_err(refused)?;
        incoming = operands.outgoing;
        now = now.add(&width).map_err(CertificateRefusal::from)?;
        push_bounded(&mut times, now.clone(), time_count)?;
        push_bounded(&mut records, record, record_count)?;
    }
    let chain = ContinuationChain::new(problem, radius.clone(), order, times, records, restart)?;
    let residual = residual
        .try_clone()
        .map_err(|_| SynthesisRefusal::Allocation)?;
    Ok(chain.bind_reference(residual)?)
}

fn push_bounded<T>(items: &mut Vec<T>, value: T, limit: usize) -> Result<(), SynthesisRefusal> {
    let len = items.len();
    if len >= limit {
        return Err(SynthesisRefusal::Allocation);
    }
    if len == items.capacity() {
        // Grow geometrically within the checked partition length. A refusal
        // in an early substep needs only the storage used so far.
        let additional = len.max(1).min(limit - len);
        items
            .try_reserve_exact(additional)
            .map_err(|_| SynthesisRefusal::Allocation)?;
    }
    items.push(value);
    Ok(())
}

/// The inputs of one substep.
struct Draft<'a> {
    nu: &'a CertificateRational,
    width: &'a CertificateRational,
    velocity: &'a CertificateRational,
    derivative: &'a CertificateRational,
    residual: &'a CertificateRational,
    barrier: &'a CertificateRational,
    factor: &'a ConvectionFactor,
    plan: &'a SynthesisPlan,
}

impl Draft<'_> {
    fn operands(
        &self,
        incoming: &CertificateRational,
    ) -> Result<ContinuationSubstep, CertificateRefusal> {
        let (k, n) = (self.plan.grid_bits, self.plan.taylor_order);
        let c = self.factor.value();
        let four_nu = self.nu.multiply(&CertificateRational::integer(4))?;
        let inverse = four_nu
            .reciprocal()
            .ok_or(CertificateRefusal::NonPositiveViscosity)?;
        let reach = c.multiply(&self.velocity.add(self.barrier)?)?;
        let rate = c
            .multiply(self.derivative)?
            .add(&reach.square()?.multiply(&inverse)?)?
            .dyadic_ceiling(k)?;
        let exponent = self.width.multiply(&rate)?;
        let one = CertificateRational::integer(1);
        // The checker refuses an out-of-range or wide exponent before it
        // checks the Taylor bound. Keep the unused E and outgoing operands
        // within the admission width so the checker can report that refusal.
        let exponential =
            if at_most(&exponent, &one)? && exponent.fits(CONTINUATION_TAYLOR_BITS / n) {
                exponent.taylor_ceiling(n, k)?
            } else {
                one.clone()
            };
        let excursion = match rate.reciprocal() {
            Some(inverse) => exponential.multiply(incoming)?.add(
                &self
                    .residual
                    .multiply(&exponential.subtract(&one)?)?
                    .multiply(&inverse)?,
            )?,
            None => incoming.add(&self.residual.multiply(self.width)?)?,
        };
        Ok(ContinuationSubstep {
            width: self.width.clone(),
            velocity: self.velocity.clone(),
            derivative: self.derivative.clone(),
            residual: self.residual.clone(),
            incoming: incoming.clone(),
            barrier: self.barrier.clone(),
            outgoing: excursion.dyadic_ceiling(k)?,
            rate,
            exponential,
            taylor_order: n,
            convection: self.factor.clone(),
        })
    }
}

#[cfg(test)]
mod tests;
