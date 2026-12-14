//! Native outward composition of the six finite phase accounts.
//!
//! Every endpoint is an exact integer multiple of 2^-64 Pa. The coefficient
//! quotients remain exact until a signed product with a Q48 phase endpoint is
//! rounded outward. No denominator is shared or multiplied across accounts.

use super::ProbeTransferSample;
use crate::free_surface::phase::{self, PhaseEnclosure, Q48Interval};
use crate::free_surface::response::residual::arithmetic::{
    Capacity, Integer, add, mul_word, natural, widen,
};
use crate::free_surface::response::{Budget, BudgetCoreFailure, DetailSignedPressureRatio, MODES};
use crate::reference::{NonZeroRegister, Register};

/// Fixed numerator capacity of a spatial transfer endpoint.
pub const PROBE_POINT_LIMBS: usize = 164;
/// A returned endpoint denotes its signed numerator times 2^-64 Pa.
pub const PROBE_POINT_FRACTIONAL_BITS: u32 = 64;

const OUTPUTS: usize = 5;
const ENDPOINTS: u64 = (OUTPUTS * MODES * 2 * 2) as u64;

/// Conservative source-work credits for one atomic five-interval query.
/// One credit covers a scalar step or a walk over at most 164 limbs, rather
/// than one raw limb operation. Each of at most 60 divisions consumes 10496
/// bits, with at most three limb walks per bit; eight cover those walks and
/// surrounding captures, products, rounding and sums. The scalar allowance
/// also covers three fixed phase evaluations. Zeros never reduce the debit.
/// The division bound alone is 309841920 limb-scan iterations (a comparison or
/// subtraction iteration can read both operands). This is not a mechanised
/// cost, compiler-stack bound or wall-time guarantee.
pub const PROBE_POINT_WORK: u64 = ENDPOINTS * (8 * PROBE_POINT_LIMBS as u64 * 64 + 128) + 8192;

/// Source-level live storage includes the borrowed six-account sample, the
/// result and 64 KiB for fixed division/capture/arithmetic temporaries. External
/// owners reached through borrows remain caller-owned. No heap is allocated.
/// This does not bound compiler/ABI stack allocation or process RSS.
pub const PROBE_POINT_WORKSPACE_BYTES: usize =
    std::mem::size_of::<ProbePointTransferBounds<'static, 'static, 'static, 'static, 'static>>()
        + std::mem::size_of::<ProbeTransferSample<'static, 'static, 'static, 'static>>()
        + 64 * 1024;
const _: () = assert!(PROBE_POINT_WORKSPACE_BYTES <= 256 * 1024);

/// Query refusal; it makes no assertion about a physical tolerance.
/// No partial group is returned, and the sample and its owners are unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbePointRefusal {
    Budget,
    Cancelled,
    ArithmeticCapacity,
}

impl From<Capacity> for ProbePointRefusal {
    fn from(_: Capacity) -> Self {
        Self::ArithmeticCapacity
    }
}

fn charge(budget: &mut Budget, work: u64) -> Result<(), ProbePointRefusal> {
    match budget.charge_core(work) {
        Ok(()) => Ok(()),
        Err(BudgetCoreFailure::Work) => Err(ProbePointRefusal::Budget),
        Err(BudgetCoreFailure::Cancelled) => Err(ProbePointRefusal::Cancelled),
    }
}

/// An exact outward endpoint in Pa, with a canonical nonnegative zero.
/// Its value is `(-1)^is_negative * numerator / 2^fractional_bits`.
#[derive(Clone, Copy, Debug)]
pub struct ProbePointEndpoint<'a> {
    value: &'a Integer<PROBE_POINT_LIMBS>,
}

impl<'a> ProbePointEndpoint<'a> {
    pub const fn is_negative(self) -> bool {
        self.value.negative
    }
    pub const fn numerator(self) -> &'a Register<PROBE_POINT_LIMBS> {
        &self.value.magnitude
    }
    pub const fn fractional_bits(self) -> u32 {
        PROBE_POINT_FRACTIONAL_BITS
    }
}

/// A closed signed interval in Pa. Both endpoints are outward Q64 values.
#[derive(Debug)]
pub struct ProbePointInterval {
    lower: Integer<PROBE_POINT_LIMBS>,
    upper: Integer<PROBE_POINT_LIMBS>,
}

impl ProbePointInterval {
    const ZERO: Self = Self {
        lower: Integer::ZERO,
        upper: Integer::ZERO,
    };

    pub const fn lower(&self) -> ProbePointEndpoint<'_> {
        ProbePointEndpoint { value: &self.lower }
    }
    pub const fn upper(&self) -> ProbePointEndpoint<'_> {
        ProbePointEndpoint { value: &self.upper }
    }
}

/// Finite pressure/stress changes at the authenticated sample's fixed site.
///
/// The result borrows the actual committed successor and followed handoff via
/// its sample. Five intervals keep discarded-state and successor-rate effects
/// separate from the direct total jumps. Changed loads can contribute to the
/// rate term. There is no new enclosure of a floating readout, absolute field,
/// continuum solution, coordinate conversion or optical quantity.
///
/// Phase intervals already enclose sqrt(2) times cosine/sine. Summing their
/// rectangles is conservative despite physical phase correlations. Each of six
/// terms adds less than one Q64 unit per endpoint through outward rounding:
/// endpoint loss is at most 6*2^-64 Pa, width expansion at most 12*2^-64 Pa,
/// in addition to phase uncertainty. Tiny values have no relative guarantee.
/// This native consumer has no selected-source qualification.
#[derive(Debug)]
#[must_use = "the finite point intervals borrow their actual transfer sample"]
pub struct ProbePointTransferBounds<'p, 'b, 'receipt, 'origin, 'o> {
    sample: &'p ProbeTransferSample<'b, 'receipt, 'origin, 'o>,
    phases: [PhaseEnclosure; MODES],
    intervals: [ProbePointInterval; OUTPUTS],
}

impl<'p, 'b, 'receipt, 'origin, 'o> ProbePointTransferBounds<'p, 'b, 'receipt, 'origin, 'o> {
    pub const fn sample(&self) -> &'p ProbeTransferSample<'b, 'receipt, 'origin, 'o> {
        self.sample
    }
    pub fn phase_enclosure(&self, mode: usize) -> Option<PhaseEnclosure> {
        self.phases.get(mode).copied()
    }
    pub const fn discarded_pressure(&self) -> &ProbePointInterval {
        &self.intervals[0]
    }
    pub const fn discarded_normal_stress(&self) -> &ProbePointInterval {
        &self.intervals[1]
    }
    pub const fn signed_rate_jump(&self) -> &ProbePointInterval {
        &self.intervals[2]
    }
    pub const fn pressure_jump(&self) -> &ProbePointInterval {
        &self.intervals[3]
    }
    pub const fn normal_stress_jump(&self) -> &ProbePointInterval {
        &self.intervals[4]
    }
    /// Bitwise load-word change at the join, not an isolated forcing bound.
    pub const fn load_words_changed(&self) -> bool {
        self.sample.exact_phases[0][0].load_words_changed()
    }
}

impl<'b, 'receipt, 'origin, 'o> ProbeTransferSample<'b, 'receipt, 'origin, 'o> {
    /// Compose all six signed accounts with admitted horizontal phase intervals.
    /// Direct total coefficients are combined before phase uncertainty, retaining
    /// exact within-mode discarded/rate cancellation. Across-phase correlations
    /// may widen the result. No trigonometric or quotient f64 evaluation is used.
    ///
    /// The full fixed allowance is charged first. Insufficient work spends
    /// nothing; cancellation after debit retains that debit. Cancellation is
    /// polled before each bounded division and before publishing the group;
    /// the fixed-width divider itself has no internal cancellation points.
    pub fn point_bounds<'p>(
        &'p self,
        budget: &mut Budget,
    ) -> Result<ProbePointTransferBounds<'p, 'b, 'receipt, 'origin, 'o>, ProbePointRefusal> {
        charge(budget, PROBE_POINT_WORK)?;
        let phases = std::array::from_fn(|m| {
            phase::evaluate(
                self.exact_phases[m][0].words().successor.integer_wave,
                self.location.point(),
            )
        });
        let mut intervals = std::array::from_fn(|_| ProbePointInterval::ZERO);
        for (m, phase) in phases.iter().enumerate() {
            for (p, enclosure) in [phase.cosine(), phase.sine()].into_iter().enumerate() {
                let account = &self.exact_phases[m][p];
                // Use the exact total quotients directly, never the sum of
                // separately widened discarded/rate intervals.
                let coefficients = [
                    account.discarded_pressure(),
                    account.discarded_normal_stress(),
                    account.signed_rate_jump(),
                    account.pressure_jump(),
                    account.normal_stress_jump(),
                ];
                for (interval, coefficient) in intervals.iter_mut().zip(coefficients) {
                    charge(budget, 0)?;
                    let lower = term_endpoint(coefficient, enclosure, false)?;
                    charge(budget, 0)?;
                    let upper = term_endpoint(coefficient, enclosure, true)?;
                    interval.lower = interval.lower.add(&lower)?;
                    interval.upper = interval.upper.add(&upper)?;
                }
            }
        }
        charge(budget, 0)?;
        Ok(ProbePointTransferBounds {
            sample: self,
            phases,
            intervals,
        })
    }
}

fn term_endpoint(
    coefficient: DetailSignedPressureRatio<'_>,
    phase: Q48Interval,
    upper: bool,
) -> Result<Integer<PROBE_POINT_LIMBS>, Capacity> {
    let endpoint = if upper != coefficient.is_negative() {
        phase.upper_q48()
    } else {
        phase.lower_q48()
    };
    let magnitude = coefficient.magnitude();
    scaled_endpoint(
        magnitude.numerator(),
        magnitude.denominator(),
        coefficient.is_negative(),
        endpoint,
        upper,
    )
}

// n < 2^10240, |phase| <= 2^63 (including i64::MIN), and the Q48-to-Q64
// shift is 16. The product is < 2^10319. Division by d >= 1, outward rounding
// and six signed sums need fewer than 10323 bits, below 164*64 = 10496.
// Thus admitted public accounts fit; checked helpers retain defensive refusals.
fn scaled_endpoint<const N: usize>(
    numerator: &Register<160>,
    denominator: &NonZeroRegister<160>,
    negative: bool,
    phase: i64,
    upper: bool,
) -> Result<Integer<N>, Capacity> {
    if numerator.is_zero() || phase == 0 {
        return Ok(Integer::ZERO);
    }
    let product = mul_word(&widen::<160, N>(numerator)?, phase.unsigned_abs())?;
    let product = mul_word(&product, 1 << 16)?;
    let divisor = NonZeroRegister::new(widen::<160, N>(denominator.register())?).ok_or(Capacity)?;
    let (mut quotient, remainder) = product.div_rem(&divisor).into_parts();
    let negative = negative != (phase < 0);
    if !remainder.is_zero() && upper != negative {
        quotient = add(&quotient, &natural(1)?)?;
    }
    Ok(Integer::signed(quotient, negative))
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use num_rational::BigRational as Q;

    fn integer<const N: usize>(value: &Integer<N>) -> BigInt {
        let magnitude = value
            .magnitude
            .limbs()
            .iter()
            .rev()
            .fold(BigInt::from(0), |n, digit| (n << 64) + digit);
        if value.negative {
            -magnitude
        } else {
            magnitude
        }
    }

    #[test]
    fn signed_outward_rounding_matches_independent_rational_floor_and_ceil() {
        for n in [0, 1, 3, 127, u64::MAX] {
            for d in [1, 3, 129, u64::MAX] {
                let numerator = natural::<160>(n).unwrap();
                let denominator = NonZeroRegister::new(natural::<160>(d).unwrap()).unwrap();
                for negative in [false, true] {
                    for phase in [i64::MIN, -137, -1, 0, 1, 137, i64::MAX] {
                        let exact = Q::new(
                            BigInt::from(n)
                                * phase
                                * (BigInt::from(1) << 16_usize)
                                * if negative { -1 } else { 1 },
                            BigInt::from(d),
                        );
                        for upper in [false, true] {
                            let value = scaled_endpoint::<4>(
                                &numerator,
                                &denominator,
                                negative,
                                phase,
                                upper,
                            )
                            .unwrap();
                            let expected = if upper { exact.ceil() } else { exact.floor() };
                            assert_eq!(integer(&value), expected.to_integer());
                            if value.magnitude.is_zero() {
                                assert!(!value.negative);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn full_modal_numerator_and_min_phase_endpoint_fit_six_signed_sums() {
        let numerator = Register::from_limbs([u64::MAX; 160]);
        let denominator = NonZeroRegister::new(natural::<160>(1).unwrap()).unwrap();
        let value =
            scaled_endpoint::<PROBE_POINT_LIMBS>(&numerator, &denominator, false, i64::MIN, false)
                .unwrap();
        let expected = -((BigInt::from(1) << 10240_usize) - BigInt::from(1)) << 79_usize;
        assert_eq!(integer(&value), expected);
        let mut sum = Integer::ZERO;
        for _ in 0..6 {
            sum = sum.add(&value).unwrap();
        }
        assert_eq!(integer(&sum), expected * 6);
    }

    #[test]
    fn private_narrow_capacity_checks_do_not_publish_truncated_arithmetic() {
        let denominator = NonZeroRegister::new(natural::<160>(1).unwrap()).unwrap();
        let mut limbs = [0; 160];
        limbs[1] = 1;
        assert_eq!(
            scaled_endpoint::<1>(&Register::from_limbs(limbs), &denominator, false, 1, true),
            Err(Capacity)
        );
        assert_eq!(
            scaled_endpoint::<1>(
                &natural::<160>(u64::MAX).unwrap(),
                &denominator,
                false,
                i64::MAX,
                true,
            ),
            Err(Capacity)
        );
        let zero =
            scaled_endpoint::<0>(&Register::ZERO, &denominator, true, i64::MIN, true).unwrap();
        assert!(!zero.negative);
        assert!(zero.magnitude.is_zero());
    }
}
