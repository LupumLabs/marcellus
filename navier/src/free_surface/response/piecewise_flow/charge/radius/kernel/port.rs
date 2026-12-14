//! Outward checker for a radius step under a wave-coherent normal port.
//!
//! Per mode the port load is `-(Hc eta + G J eta) - beta v`: height `eta`,
//! phase turn `J`, surface normal velocity `v`. With the kinetic trace
//! constant `C = q / rho` and restoring weight `R` its work on the error is
//! at most `kappa ||U||^2`, where `kappa` is the largest root of
//! `4 kappa (kappa + beta C) = (Hc^2 + G^2) C / R`. The unforced step then
//! gains `exp(kappa D)`. Every acceptance below is a polynomial inequality
//! on exact words: no root, exponential or hyperbolic function is evaluated.
use super::*;
use crate::free_surface::response::{MODES, WAVES};

/// Corner of one mode's response interval, as exact dyadic words. The two
/// response words are premises of the caller; the wave number is checked.
#[derive(Clone, Copy, Debug)]
pub struct PortCornerV1 {
    /// Upper bound of `sqrt(Hc^2 + G^2)`, in Pa/m.
    pub height_response: RadiusWordsV1,
    /// Nonnegative lower bound of `beta`, in Pa s/m. A coefficient that may
    /// be negative has no admissible corner here.
    pub velocity_response: RadiusWordsV1,
    /// Untrusted upper bound of the wave number `q`, in 1/m.
    pub wave_number: RadiusWordsV1,
}

impl PortCornerV1 {
    /// No response. The wave number still needs a valid upper bound.
    pub const fn silent(wave_number: RadiusWordsV1) -> Self {
        Self {
            height_response: RadiusWordsV1::ZERO,
            velocity_response: RadiusWordsV1::ZERO,
            wave_number,
        }
    }
}

/// Untrusted uppers for the rate, `exp(rate * D)`, the two roots of the
/// unforced step and the amplified result.
#[derive(Clone, Copy, Debug)]
pub struct PortCandidates {
    pub rate: RadiusWordsV1,
    pub growth: RadiusWordsV1,
    pub combined_root: RadiusWordsV1,
    pub kinematic_root: RadiusWordsV1,
    pub next: RadiusWordsV1,
}

#[derive(Clone, Copy, Debug)]
pub enum PortRefusal {
    NonfiniteParameter,
    NonpositiveParameter,
    /// The wave-number word of this mode is below `q`.
    InsufficientWaveNumber(usize),
    /// The rate word is below the port rate of this mode.
    InsufficientRate(usize),
    /// `rate * D` exceeds one; the quadratic exponential bound is not used there.
    GrowthRange,
    InsufficientGrowth,
    InsufficientNext,
    Radius(RadiusRefusal),
}

impl From<RadiusRefusal> for PortRefusal {
    fn from(value: RadiusRefusal) -> Self {
        Self::Radius(value)
    }
}

impl From<ChargeRefusal> for PortRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Radius(RadiusRefusal::Arithmetic(value))
    }
}

impl std::fmt::Display for PortRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "port radius refusal: {self:?}")
    }
}

impl std::error::Error for PortRefusal {}

/// Only successful exact checking constructs this result.
#[derive(Clone, Copy, Debug)]
pub struct PortAssessment {
    radius: DimensionalRadius,
    rate: RadiusWordsV1,
    growth: RadiusWordsV1,
    statistics: RadiusStatistics,
}

impl PortAssessment {
    pub const fn radius(&self) -> DimensionalRadius {
        self.radius
    }

    /// Checked upper bound of every mode's port rate, in 1/s.
    pub const fn rate(&self) -> RadiusWordsV1 {
        self.rate
    }

    /// Checked upper bound of `exp(rate * D)`.
    pub const fn growth(&self) -> RadiusWordsV1 {
        self.growth
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}

type Port<T> = Result<T, PortRefusal>;

pub(super) struct Medium {
    pub(super) density: Ratio,
    pub(super) weight: Ratio,
    pub(super) tension: Ratio,
    pub(super) base_square: Ratio,
}

pub(super) fn parameter(ctx: &mut Context, word: u64) -> Port<Ratio> {
    let decoded = parts(word).map_err(|_| PortRefusal::NonfiniteParameter)?;
    let (mantissa, power, negative) = decoded;
    if mantissa == 0 || negative {
        return Err(PortRefusal::NonpositiveParameter);
    }
    let m = ctx.natural::<160>(mantissa)?;
    let one = ctx.natural::<160>(1)?;
    if power >= 0 {
        Ok(Ratio {
            numerator: ctx.shift(&m, power as usize)?,
            denominator: one,
        })
    } else {
        Ok(Ratio {
            numerator: m,
            denominator: ctx.shift(&one, (-power) as usize)?,
        })
    }
}

pub(super) fn scaled(ctx: &mut Context, value: &Ratio, word: u64) -> Port<Ratio> {
    let numerator = ctx.word_nat(&value.numerator, word)?;
    Ok(Ratio {
        numerator,
        denominator: value.denominator.clone(),
    })
}

pub(super) fn unit(ctx: &mut Context) -> Port<Ratio> {
    Ok(Ratio {
        numerator: ctx.natural::<160>(1)?,
        denominator: ctx.natural::<160>(1)?,
    })
}

/// Original words in the order h, rho, mu, g, gamma, k0.
pub(super) fn medium(ctx: &mut Context, parameters: &[u64; 6]) -> Port<Medium> {
    let density = parameter(ctx, parameters[1])?;
    let gravity = parameter(ctx, parameters[3])?;
    let tension = parameter(ctx, parameters[4])?;
    let base = parameter(ctx, parameters[5])?;
    let weight = product(ctx, &density, &gravity)?;
    let base_square = square(ctx, &base)?;
    Ok(Medium {
        density,
        weight,
        tension,
        base_square,
    })
}

/// `Z^2 q <= 4 k (k rho + beta q) R` with `q` the checked upper word. This is
/// `a^2 <= 4 k (k + b)` for `a^2 = Z^2 C / R`, `b = beta C`, `C = q / rho`.
fn rate_check(
    ctx: &mut Context,
    medium: &Medium,
    mode: usize,
    corner: &PortCornerV1,
    rate: &Ratio,
) -> Port<()> {
    let wave = WAVES[mode];
    let count = (wave[0] * wave[0] + wave[1] * wave[1]) as u64;
    let wave_square = scaled(ctx, &medium.base_square, count)?;
    let q = represented(ctx, corner.wave_number)?;
    let q_square = square(ctx, &q)?;
    let covers = at_least(ctx, &q_square, &wave_square)?;
    if !covers {
        return Err(PortRefusal::InsufficientWaveNumber(mode));
    }
    let capillary = product(ctx, &medium.tension, &wave_square)?;
    let restoring = add(ctx, &medium.weight, &capillary)?;
    let response = represented(ctx, corner.height_response)?;
    let response_square = square(ctx, &response)?;
    let demand = product(ctx, &response_square, &q)?;
    let velocity = represented(ctx, corner.velocity_response)?;
    let inertial = product(ctx, rate, &medium.density)?;
    let damped = product(ctx, &velocity, &q)?;
    let shifted = add(ctx, &inertial, &damped)?;
    let quadratic = product(ctx, rate, &shifted)?;
    let weighted = product(ctx, &quadratic, &restoring)?;
    let supply = scaled(ctx, &weighted, 4)?;
    let sufficient = at_least(ctx, &supply, &demand)?;
    if !sufficient {
        return Err(PortRefusal::InsufficientRate(mode));
    }
    Ok(())
}

/// Every mode's rate check, in mode order.
fn rate_checks(
    ctx: &mut Context,
    medium: &Medium,
    corners: &[PortCornerV1; MODES],
    rate: &Ratio,
) -> Port<()> {
    let mut mode = 0;
    while mode < MODES {
        rate_check(ctx, medium, mode, &corners[mode], rate)?;
        mode += 1;
    }
    Ok(())
}

/// `x = k D <= 1` and `g >= 1 + x + x^2 >= exp(x)`.
pub(super) fn growth_check(
    ctx: &mut Context,
    rate: &Ratio,
    duration: &Ratio,
    growth: &Ratio,
) -> Port<()> {
    let x = product(ctx, rate, duration)?;
    let one = unit(ctx)?;
    let ranged = at_least(ctx, &one, &x)?;
    if !ranged {
        return Err(PortRefusal::GrowthRange);
    }
    let x_square = square(ctx, &x)?;
    let linear = add(ctx, &one, &x)?;
    let target = add(ctx, &linear, &x_square)?;
    let sufficient = at_least(ctx, growth, &target)?;
    if !sufficient {
        return Err(PortRefusal::InsufficientGrowth);
    }
    Ok(())
}

/// Checks `next >= growth * (root_1 + root_2 + allowance)` on actual words,
/// with `growth >= exp(rate * D)` and `rate` above the port rate of every mode
/// at the trace constant `q / rho`. The roots are those of the unforced step.
///
/// Success is conditional on the prior bound, on each corner bounding the
/// actual response, and on `allowance` bounding the normal-load defect in the
/// units of the radius. It grants no adequacy of the closure and no history
/// installation authority.
pub fn evaluate_port_radius(
    prior: &DimensionalRadius,
    parameters: &[u64; 6],
    original_duration_word: u64,
    charge: &ExactCellCharge,
    corners: &[PortCornerV1; MODES],
    allowance: &DimensionalRadius,
    candidates: &PortCandidates,
) -> Result<PortAssessment, PortRefusal> {
    validate(prior.words)?;
    validate(allowance.words)?;
    validate(candidates.rate)?;
    validate(candidates.growth)?;
    validate(candidates.combined_root)?;
    validate(candidates.kinematic_root)?;
    validate(candidates.next)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let medium = medium(&mut ctx, parameters)?;
    let rate = represented(&mut ctx, candidates.rate)?;
    rate_checks(&mut ctx, &medium, corners, &rate)?;
    let elapsed = duration(&mut ctx, original_duration_word)?;
    let growth = represented(&mut ctx, candidates.growth)?;
    growth_check(&mut ctx, &rate, &elapsed, &growth)?;
    let target = targets(&mut ctx, prior, original_duration_word, charge)?;
    let first = root_check(&mut ctx, &target.combined, candidates.combined_root)?;
    let second = root_check(&mut ctx, &target.kinematic, candidates.kinematic_root)?;
    let roots = add(&mut ctx, &first, &second)?;
    let extra = represented(&mut ctx, allowance.words)?;
    let sum = add(&mut ctx, &roots, &extra)?;
    let amplified = product(&mut ctx, &growth, &sum)?;
    let exact_zero = zero(&amplified);
    if exact_zero && candidates.next.significand != 0 {
        return Err(PortRefusal::Radius(RadiusRefusal::NonzeroForZero));
    }
    let next = represented(&mut ctx, candidates.next)?;
    let sufficient = at_least(&mut ctx, &next, &amplified)?;
    if !sufficient {
        return Err(PortRefusal::InsufficientNext);
    }
    Ok(PortAssessment {
        radius: DimensionalRadius {
            words: candidates.next,
        },
        rate: candidates.rate,
        growth: candidates.growth,
        statistics: RadiusStatistics {
            maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
            arithmetic_operations: ctx.stats.arithmetic_operations,
            limb_work: ctx.stats.limb_work,
        },
    })
}

pub mod allowance;
pub mod calibration;
pub mod stored;
