//! Bounded exact arithmetic for the four-amplitude fixed-slab poloidal cell.
//!
//! The physical specification is the `FreeSurfacePoloidalTriad*` Lean family:
//! rho=mu=h=L0=1, horizontal periods 2*pi, r=z+1 in `[0,1]`, zero graph and load.
//! The history is q0+(t-start)*rate(q0), with its original four Euler rates
//! fixed throughout the cell. Seven nonzero waves and the raw vertical mean
//! are retained in C=2*epsilon(U)+S. Every ordered tensor entry is squared.
//!
//! `budget` is the raw integral of period^-2*||C||_L2^2/2, in J/m^2. A later
//! paired Young charge has an additional factor 1/2; it is absent here.
//! The strict tolerance decision concerns this work budget only. It admits
//! no exact ODE/CFD solution, physical startup, wind loading, moving geometry,
//! or surface height change. Extracted-call physical denotation is not yet
//! proved for this Rust producer; the separate mathematical certificate does
//! not itself establish source correspondence.
//!
//! Storage and loops have fixed bounds. Checked private 64-limb arithmetic
//! retains capacity refusals; no universal arithmetic-success claim is made.

use super::arithmetic::{self, Natural, Positive, Signed};
use super::{RawRatio, RawSignedRatio, SignedRational, WorkAccuracy, WorkBudget};
use std::cmp::Ordering;

mod tensor;
#[cfg(test)]
mod tests;

const WAVES: [[i32; 2]; 7] = [[1, 0], [0, 2], [1, 2], [1, -2], [2, 2], [1, 4], [2, 0]];
// lcm(1,...,5) * lcm(1,...,13), clearing every time/depth square moment.
const MOMENT_LCM: u64 = 21_621_600;

/// Immutable data for this basis and one actual absolute time interval.
/// Negative zero and unreduced input ratios are permitted.
#[derive(Debug, PartialEq, Eq)]
pub struct PoloidalCellInput {
    pub start_time: RawRatio,
    pub duration: RawRatio,
    pub initial: [RawSignedRatio; 4],
    pub work_tolerance: RawRatio,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoloidalField {
    StartTime,
    Duration,
    Initial(usize),
    WorkTolerance,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoloidalStage {
    EndTime,
    CommonDenominator,
    EulerRate,
    Endpoint,
    Acceleration,
    Tensor,
    Moment,
    Budget,
    Tolerance,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoloidalRefusal {
    ZeroDenominator(PoloidalField),
    ZeroDuration,
    ArithmeticCapacity(PoloidalStage),
    ArithmeticInvariant(PoloidalStage),
    PolynomialBandwidth,
}

/// A result bound to the exact borrowed input. All constructed fields are private.
#[derive(Debug)]
pub struct PoloidalWorkCell<'a> {
    input: &'a PoloidalCellInput,
    end_time: RawRatio,
    rate: [SignedRational; 4],
    endpoint: [SignedRational; 4],
    budget: WorkBudget,
    accuracy: WorkAccuracy,
}

impl<'a> PoloidalWorkCell<'a> {
    pub const fn input(&self) -> &'a PoloidalCellInput {
        self.input
    }
    pub const fn end_time(&self) -> RawRatio {
        self.end_time
    }
    pub const fn rate(&self) -> &[SignedRational; 4] {
        &self.rate
    }
    pub const fn endpoint(&self) -> &[SignedRational; 4] {
        &self.endpoint
    }
    pub const fn budget(&self) -> &WorkBudget {
        &self.budget
    }
    pub const fn accuracy(&self) -> WorkAccuracy {
        self.accuracy
    }
    pub const fn generated_wavevectors(&self) -> [[i32; 2]; 7] {
        WAVES
    }
}

type Check<T> = Result<T, PoloidalRefusal>;
type Affine = [Signed; 2];
type Quadratic = [Signed; 3];

fn checked<T>(value: Result<T, arithmetic::Capacity>, stage: PoloidalStage) -> Check<T> {
    match value {
        Ok(value) => Ok(value),
        Err(_) => Err(PoloidalRefusal::ArithmeticCapacity(stage)),
    }
}
fn natural(word: u64) -> Natural {
    arithmetic::natural(word)
}
fn product(a: &Natural, b: &Natural, stage: PoloidalStage) -> Check<Natural> {
    checked(arithmetic::multiply(a, b), stage)
}
fn times(a: &Natural, b: u64, stage: PoloidalStage) -> Check<Natural> {
    checked(arithmetic::mul_word(a, b), stage)
}
fn positive(a: Natural, stage: PoloidalStage) -> Check<Positive> {
    match Positive::new(a) {
        Some(value) => Ok(value),
        None => Err(PoloidalRefusal::ArithmeticInvariant(stage)),
    }
}
fn signed_ratio(
    numerator: Signed,
    denominator: &Natural,
    stage: PoloidalStage,
) -> Check<SignedRational> {
    let denominator = if numerator.magnitude().is_zero() {
        natural(1)
    } else {
        denominator.clone()
    };
    Ok(SignedRational {
        numerator,
        denominator: positive(denominator, stage)?,
    })
}
fn scale(a: &Signed, coefficient: i64, stage: PoloidalStage) -> Check<Signed> {
    // Every caller supplies a fixed small structural coefficient or wave.
    let magnitude = if coefficient < 0 {
        (-coefficient) as u64
    } else {
        coefficient as u64
    };
    let scaled = checked(a.scale_word(magnitude), stage)?;
    Ok(if coefficient < 0 {
        scaled.negate()
    } else {
        scaled
    })
}
fn add(a: &Signed, b: &Signed, stage: PoloidalStage) -> Check<Signed> {
    checked(a.add(b), stage)
}
fn multiply(a: &Signed, b: &Signed, stage: PoloidalStage) -> Check<Signed> {
    checked(a.multiply(b), stage)
}

fn validate(value: RawRatio, field: PoloidalField) -> Check<RawRatio> {
    if value.denominator == 0 {
        return Err(PoloidalRefusal::ZeroDenominator(field));
    }
    Ok(if value.numerator == 0 {
        RawRatio {
            numerator: 0,
            denominator: 1,
        }
    } else {
        value
    })
}
fn end_word(value: Option<u64>) -> Check<u64> {
    match value {
        Some(value) => Ok(value),
        None => Err(PoloidalRefusal::ArithmeticCapacity(PoloidalStage::EndTime)),
    }
}
fn absolute_end(start: RawRatio, duration: RawRatio) -> Check<RawRatio> {
    let first = end_word(start.numerator.checked_mul(duration.denominator))?;
    let second = end_word(duration.numerator.checked_mul(start.denominator))?;
    let numerator = end_word(first.checked_add(second))?;
    let denominator = end_word(start.denominator.checked_mul(duration.denominator))?;
    Ok(RawRatio {
        numerator,
        denominator,
    })
}
fn validate_initial(input: &PoloidalCellInput) -> Check<()> {
    let mut index = 0;
    while index < 4 {
        if input.initial[index].denominator == 0 {
            return Err(PoloidalRefusal::ZeroDenominator(PoloidalField::Initial(
                index,
            )));
        }
        index += 1;
    }
    Ok(())
}

fn initial_common_denominator(input: &PoloidalCellInput) -> Check<Natural> {
    let mut common = natural(1);
    let mut index = 0;
    while index < 4 {
        common = times(
            &common,
            input.initial[index].denominator,
            PoloidalStage::CommonDenominator,
        )?;
        index += 1;
    }
    Ok(common)
}
fn scaled_initial_component(input: &PoloidalCellInput, component: usize) -> Check<Signed> {
    let mut magnitude = natural(input.initial[component].magnitude);
    let mut index = 0;
    while index < 4 {
        if index != component {
            magnitude = times(
                &magnitude,
                input.initial[index].denominator,
                PoloidalStage::CommonDenominator,
            )?;
        }
        index += 1;
    }
    Ok(Signed::from_parts(
        input.initial[component].negative,
        magnitude,
    ))
}
fn scaled_initial(input: &PoloidalCellInput) -> Check<[Signed; 4]> {
    Ok([
        scaled_initial_component(input, 0)?,
        scaled_initial_component(input, 1)?,
        scaled_initial_component(input, 2)?,
        scaled_initial_component(input, 3)?,
    ])
}

// Exact rate numerators over R=600*M^2, with initial amplitudes U_i/M.
fn euler_rates(initial: &[Signed; 4], common: &Natural) -> Check<[Signed; 4]> {
    let stage = PoloidalStage::EulerRate;
    let ab = multiply(&initial[0], &initial[1], stage)?;
    let ac = multiply(&initial[0], &initial[2], stage)?;
    let bc = multiply(&initial[1], &initial[2], stage)?;
    let db = multiply(&initial[3], &initial[1], stage)?;
    let dc = multiply(&initial[3], &initial[2], stage)?;
    let linear_a = scale(&checked(initial[0].scale(common), stage)?, -2400, stage)?;
    let linear_b = scale(&checked(initial[1].scale(common), stage)?, -4200, stage)?;
    let linear_c = scale(&checked(initial[2].scale(common), stage)?, -4800, stage)?;
    let linear_d = scale(&checked(initial[3].scale(common), stage)?, -17960, stage)?;
    Ok([
        add(&linear_a, &scale(&bc, -450, stage)?, stage)?,
        add(
            &add(&linear_b, &scale(&ac, 450, stage)?, stage)?,
            &scale(&dc, 45, stage)?,
            stage,
        )?,
        add(
            &add(&linear_c, &scale(&ab, -270, stage)?, stage)?,
            &scale(&db, 108, stage)?,
            stage,
        )?,
        add(&linear_d, &scale(&bc, -1680, stage)?, stage)?,
    ])
}

fn affine_endpoint(
    initial: &Signed,
    rate: &Signed,
    lift: &Natural,
    duration: RawRatio,
) -> Check<(Affine, Signed)> {
    let affine = [
        checked(initial.scale(lift), PoloidalStage::Endpoint)?,
        checked(rate.scale_word(duration.numerator), PoloidalStage::Endpoint)?,
    ];
    let endpoint = add(&affine[0], &affine[1], PoloidalStage::Endpoint)?;
    Ok((affine, endpoint))
}
fn affine_endpoints(
    initial: &[Signed; 4],
    rate: &[Signed; 4],
    common: &Natural,
    duration: RawRatio,
) -> Check<([Affine; 4], [Signed; 4])> {
    let lift = times(
        &times(common, duration.denominator, PoloidalStage::Endpoint)?,
        600,
        PoloidalStage::Endpoint,
    )?;
    let (a0, e0) = affine_endpoint(&initial[0], &rate[0], &lift, duration)?;
    let (a1, e1) = affine_endpoint(&initial[1], &rate[1], &lift, duration)?;
    let (a2, e2) = affine_endpoint(&initial[2], &rate[2], &lift, duration)?;
    let (a3, e3) = affine_endpoint(&initial[3], &rate[3], &lift, duration)?;
    Ok(([a0, a1, a2, a3], [e0, e1, e2, e3]))
}

/// Compute four exact initial Euler rates, endpoints, and the full raw budget.
/// Equality with the work tolerance is inconclusive; only a strict inequality
/// produces `BelowTolerance`. Capacity refusals are part of this contract.
pub fn check_poloidal_cell(input: &PoloidalCellInput) -> Check<PoloidalWorkCell<'_>> {
    let start = validate(input.start_time, PoloidalField::StartTime)?;
    let duration = validate(input.duration, PoloidalField::Duration)?;
    if duration.numerator == 0 {
        return Err(PoloidalRefusal::ZeroDuration);
    }
    let tolerance = validate(input.work_tolerance, PoloidalField::WorkTolerance)?;
    let end_time = absolute_end(start, duration)?;
    validate_initial(input)?;
    let common = initial_common_denominator(input)?;
    let initial = scaled_initial(input)?;
    let rden = times(
        &product(&common, &common, PoloidalStage::EulerRate)?,
        600,
        PoloidalStage::EulerRate,
    )?;
    let qden = times(&rden, duration.denominator, PoloidalStage::Endpoint)?;
    let rate = euler_rates(&initial, &common)?;
    let (affine, endpoints) = affine_endpoints(&initial, &rate, &common, duration)?;
    let scales = tensor::TensorScales::new(&rden, &qden)?;
    let moment = tensor::complete_moment(&affine, &rate, &scales)?;
    if moment.is_negative() {
        return Err(PoloidalRefusal::ArithmeticInvariant(PoloidalStage::Budget));
    }
    let numerator = times(
        moment.magnitude(),
        duration.numerator,
        PoloidalStage::Budget,
    )?;
    let denominator = times(
        &product(
            &scales.denominator,
            &scales.denominator,
            PoloidalStage::Budget,
        )?,
        duration.denominator,
        PoloidalStage::Budget,
    )?;
    let denominator = times(&denominator, 4 * MOMENT_LCM, PoloidalStage::Budget)?;
    let left = times(&numerator, tolerance.denominator, PoloidalStage::Tolerance)?;
    let right = times(&denominator, tolerance.numerator, PoloidalStage::Tolerance)?;
    let accuracy = if matches!(arithmetic::compare(&left, &right), Ordering::Less) {
        WorkAccuracy::BelowTolerance
    } else {
        WorkAccuracy::Inconclusive
    };
    let budget_den = if numerator.is_zero() {
        natural(1)
    } else {
        denominator
    };
    Ok(PoloidalWorkCell {
        input,
        end_time,
        rate: [
            signed_ratio(rate[0].clone(), &rden, PoloidalStage::EulerRate)?,
            signed_ratio(rate[1].clone(), &rden, PoloidalStage::EulerRate)?,
            signed_ratio(rate[2].clone(), &rden, PoloidalStage::EulerRate)?,
            signed_ratio(rate[3].clone(), &rden, PoloidalStage::EulerRate)?,
        ],
        endpoint: [
            signed_ratio(endpoints[0].clone(), &qden, PoloidalStage::Endpoint)?,
            signed_ratio(endpoints[1].clone(), &qden, PoloidalStage::Endpoint)?,
            signed_ratio(endpoints[2].clone(), &qden, PoloidalStage::Endpoint)?,
            signed_ratio(endpoints[3].clone(), &qden, PoloidalStage::Endpoint)?,
        ],
        budget: WorkBudget {
            numerator,
            denominator: positive(budget_den, PoloidalStage::Budget)?,
        },
        accuracy,
    })
}
