//! Complete work for the fixed three-mode nonlinear Euler cell.
//!
//! Scope is structural: rho=mu=h=L0=1 in SI units, horizontal periods2*pi,
//! z in(-1,0), U3=0, zero Cartesian load and candidate graph. The quantity
//! compared to `work_tolerance` is an integrated squared work-dual budget in
//! J/m^2. It is neither a height nor a response tolerance. Arithmetic success
//! admits no exact solution, startup compatibility or moving geometry.
//!
//! All storage/work is bounded. The six generated sine modes are retained
//! exactly. The tensor has normalized-time degree2 and depth degree4; its
//! square retains every degree through4 and8 respectively. No mode or power
//! is truncated. Only private constructors can make a result.
//!
//! These original three-mode conventions apply to this parent module's API.
//! The distinct four-amplitude fixed-slab producer is in [`poloidal`]. Its
//! source-derived physical correspondence remains a separate proof obligation.

mod arithmetic;
pub mod curved;
mod paired_witness;
pub mod poloidal;
pub use paired_witness::{
    AffineQ48, LowerTestQ48, ModeTestQ48, PairedWitness, construct_paired_witness,
};
#[cfg(test)]
mod tests;

use arithmetic::{Natural, Positive, Signed};
use std::cmp::Ordering;

const MOMENT_LCM: u64 = 151_200;
const WAVES: [[i32; 2]; 6] = [[1, 0], [0, 2], [1, 2], [1, -2], [2, 2], [1, 4]];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RawRatio {
    pub numerator: u64,
    pub denominator: u64,
}

/// Negative zero and unreduced ratios are permitted as input words only.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RawSignedRatio {
    pub negative: bool,
    pub magnitude: u64,
    pub denominator: u64,
}

/// Immutable data for this fixed physical basis and one absolute time cell.
#[derive(Debug, PartialEq, Eq)]
pub struct TriadCellInput {
    pub start_time: RawRatio,
    pub duration: RawRatio,
    pub initial: [RawSignedRatio; 3],
    pub work_tolerance: RawRatio,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field {
    StartTime,
    Duration,
    Initial(usize),
    WorkTolerance,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    EndTime,
    CommonDenominator,
    EulerRate,
    Endpoint,
    Convection,
    Tensor,
    Moment,
    Budget,
    Tolerance,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    ZeroDenominator(Field),
    ZeroDuration,
    ArithmeticCapacity(Stage),
    ArithmeticInvariant(Stage),
    PolynomialBandwidth,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WorkAccuracy {
    BelowTolerance,
    Inconclusive,
}

/// Canonical zero0/1; otherwise exact signed magnitude with positive denominator.
#[derive(Clone, Debug)]
pub struct SignedRational {
    numerator: Signed,
    denominator: Positive,
}

impl SignedRational {
    pub fn negative(&self) -> bool {
        self.numerator.is_negative()
    }
    pub fn magnitude(&self) -> &Natural {
        self.numerator.magnitude()
    }
    pub fn denominator(&self) -> &Positive {
        &self.denominator
    }
}

/// Canonical zero0/1; a work budget is nonnegative and its denominator positive.
#[derive(Debug)]
pub struct WorkBudget {
    numerator: Natural,
    denominator: Positive,
}

impl WorkBudget {
    pub fn numerator(&self) -> &Natural {
        &self.numerator
    }
    pub fn denominator(&self) -> &Positive {
        &self.denominator
    }
}

/// Input-bound arithmetic result. Every constructed field stays private.
#[derive(Debug)]
pub struct WorkCell<'a> {
    input: &'a TriadCellInput,
    end_time: RawRatio,
    rate: [SignedRational; 3],
    endpoint: [SignedRational; 3],
    budget: WorkBudget,
    accuracy: WorkAccuracy,
}

impl<'a> WorkCell<'a> {
    pub const fn input(&self) -> &'a TriadCellInput {
        self.input
    }
    pub const fn end_time(&self) -> RawRatio {
        self.end_time
    }
    pub const fn rate(&self) -> &[SignedRational; 3] {
        &self.rate
    }
    pub const fn endpoint(&self) -> &[SignedRational; 3] {
        &self.endpoint
    }
    pub const fn budget(&self) -> &WorkBudget {
        &self.budget
    }
    pub const fn accuracy(&self) -> WorkAccuracy {
        self.accuracy
    }
    pub const fn generated_wavevectors(&self) -> [[i32; 2]; 6] {
        WAVES
    }
}

type Check<T> = Result<T, Refusal>;
type Affine = [Signed; 2];
type Quadratic = [Signed; 3];

fn checked<T>(value: Result<T, arithmetic::Capacity>, stage: Stage) -> Check<T> {
    match value {
        Ok(value) => Ok(value),
        Err(_) => Err(Refusal::ArithmeticCapacity(stage)),
    }
}
fn natural(word: u64) -> Natural {
    arithmetic::natural(word)
}
fn product(a: &Natural, b: &Natural, stage: Stage) -> Check<Natural> {
    checked(arithmetic::multiply(a, b), stage)
}
fn times(a: &Natural, b: u64, stage: Stage) -> Check<Natural> {
    checked(arithmetic::mul_word(a, b), stage)
}
fn positive(a: Natural, stage: Stage) -> Check<Positive> {
    match Positive::new(a) {
        Some(value) => Ok(value),
        None => Err(Refusal::ArithmeticInvariant(stage)),
    }
}
fn signed_ratio(numerator: Signed, denominator: &Natural, stage: Stage) -> Check<SignedRational> {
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
fn scale(a: &Signed, k: i64, stage: Stage) -> Check<Signed> {
    // All calls use one of the fixed small structural coefficients.
    let magnitude = if k < 0 { (-k) as u64 } else { k as u64 };
    let out = checked(a.scale_word(magnitude), stage)?;
    Ok(if k < 0 { out.negate() } else { out })
}
fn add(a: &Signed, b: &Signed, stage: Stage) -> Check<Signed> {
    checked(a.add(b), stage)
}
fn multiply(a: &Signed, b: &Signed, stage: Stage) -> Check<Signed> {
    checked(a.multiply(b), stage)
}
fn validate(r: RawRatio, field: Field) -> Check<RawRatio> {
    if r.denominator == 0 {
        return Err(Refusal::ZeroDenominator(field));
    }
    Ok(if r.numerator == 0 {
        RawRatio {
            numerator: 0,
            denominator: 1,
        }
    } else {
        r
    })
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
fn end_word(value: Option<u64>) -> Check<u64> {
    match value {
        Some(value) => Ok(value),
        None => Err(Refusal::ArithmeticCapacity(Stage::EndTime)),
    }
}
fn linear_product(a: &Affine, b: &Affine) -> Check<Quadratic> {
    let first = multiply(&a[0], &b[1], Stage::Convection)?;
    let second = multiply(&a[1], &b[0], Stage::Convection)?;
    Ok([
        multiply(&a[0], &b[0], Stage::Convection)?,
        add(&first, &second, Stage::Convection)?,
        multiply(&a[1], &b[1], Stage::Convection)?,
    ])
}
fn scale_quadratic(a: &Quadratic, k: i64) -> Check<Quadratic> {
    Ok([
        scale(&a[0], k, Stage::Convection)?,
        scale(&a[1], k, Stage::Convection)?,
        scale(&a[2], k, Stage::Convection)?,
    ])
}
fn mode_vector(a: &[Signed; 3], mode: usize, component: usize) -> Check<Signed> {
    let out = match (mode, component) {
        (0, 1) => a[0].clone(),
        (1, 0) => scale(&a[1], -2, Stage::Tensor)?,
        (2, 0) => scale(&a[2], -2, Stage::Tensor)?,
        (2, 1) => a[2].clone(),
        _ => Signed::ZERO,
    };
    Ok(out)
}
fn affine_mode(a: &[Affine; 3], mode: usize, component: usize, time: usize) -> Check<Signed> {
    let out = match (mode, component) {
        (0, 1) => a[0][time].clone(),
        (1, 0) => scale(&a[1][time], -2, Stage::Tensor)?,
        (2, 0) => scale(&a[2][time], -2, Stage::Tensor)?,
        (2, 1) => a[2][time].clone(),
        _ => Signed::ZERO,
    };
    Ok(out)
}

// Twice the full nonlinear coefficients, over Q^2; every generated wave is here.
fn convection(a: &[Affine; 3], mode: usize) -> Check<[Quadratic; 2]> {
    let ab = linear_product(&a[0], &a[1])?;
    let ac = linear_product(&a[0], &a[2])?;
    let bc = linear_product(&a[1], &a[2])?;
    match mode {
        0 => Ok([scale_quadratic(&bc, -8)?, scale_quadratic(&bc, 2)?]),
        1 => Ok([scale_quadratic(&ac, 4)?, scale_quadratic(&ac, -4)?]),
        2 => Ok([scale_quadratic(&ab, -4)?, scale_quadratic(&ab, -2)?]),
        3 => Ok([scale_quadratic(&ab, -4)?, scale_quadratic(&ab, 2)?]),
        4 => Ok([scale_quadratic(&ac, -4)?, [const { Signed::ZERO }; 3]]),
        5 => Ok([[const { Signed::ZERO }; 3], scale_quadratic(&bc, -2)?]),
        _ => Err(Refusal::PolynomialBandwidth),
    }
}

#[derive(Debug)]
struct TensorPolynomial {
    // normalized-time coefficient, then normalized physical depth power.
    coefficients: [[Signed; 5]; 3],
}
impl TensorPolynomial {
    fn zero() -> Self {
        Self {
            coefficients: [const { [const { Signed::ZERO }; 5] }; 3],
        }
    }
    fn insert(&mut self, time: usize, depth: usize, value: &Signed) -> Check<()> {
        if time >= 3 || depth >= 5 {
            return Err(Refusal::PolynomialBandwidth);
        }
        self.coefficients[time][depth] =
            add(&self.coefficients[time][depth], value, Stage::Tensor)?;
        Ok(())
    }
    fn square_moment(&self) -> Check<Signed> {
        let mut sum = Ok(Signed::ZERO);
        let mut pair = 0;
        while pair < 225 {
            sum = match sum {
                Ok(value) => self.add_square_pair(&value, pair),
                Err(error) => Err(error),
            };
            pair += 1;
        }
        sum
    }
    fn add_square_pair(&self, sum: &Signed, pair: usize) -> Check<Signed> {
        let first = pair / 15;
        let second = pair % 15;
        let ti = first / 5;
        let ri = first % 5;
        let tj = second / 5;
        let rj = second % 5;
        let value = multiply(
            &self.coefficients[ti][ri],
            &self.coefficients[tj][rj],
            Stage::Moment,
        )?;
        // Exact enumeration of all15x15 coefficient pairs. Every divisor
        // divides151200; no rounded integration or power truncation.
        let divisor = ((ti + tj + 1) * (ri + rj + 1)) as u64;
        let value = checked(value.scale_word(MOMENT_LCM / divisor), Stage::Moment)?;
        add(sum, &value, Stage::Moment)
    }
}

// Keep tensor coordinates and shared rational scales explicit in the extracted calls.
#[allow(clippy::too_many_arguments)]
fn tensor_component(
    a: &[Affine; 3],
    rate: &[Signed; 3],
    nonlinear: &[Quadratic; 2],
    mode: usize,
    i: usize,
    j: usize,
    rden: &Natural,
    qden: &Natural,
) -> Check<TensorPolynomial> {
    let mut out = TensorPolynomial::zero();
    tensor_time(&mut out, a, rate, nonlinear, mode, i, j, rden, qden, 0)?;
    tensor_time(&mut out, a, rate, nonlinear, mode, i, j, rden, qden, 1)?;
    tensor_time(&mut out, a, rate, nonlinear, mode, i, j, rden, qden, 2)?;
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn tensor_time(
    out: &mut TensorPolynomial,
    a: &[Affine; 3],
    rate: &[Signed; 3],
    nonlinear: &[Quadratic; 2],
    mode: usize,
    i: usize,
    j: usize,
    rden: &Natural,
    qden: &Natural,
    t: usize,
) -> Check<()> {
    let velocity_factor = times(&product(rden, qden, Stage::Tensor)?, 24, Stage::Tensor)?;
    if i < 2 && j < 2 {
        tensor_horizontal_time(out, a, mode, i, j, &velocity_factor, t)
    } else if i == 2 && j == 2 {
        tensor_vertical_time(out, nonlinear, mode, rden, t)
    } else {
        let component = if i < 2 { i } else { j };
        tensor_cross_time(
            out,
            a,
            rate,
            nonlinear,
            mode,
            component,
            rden,
            qden,
            &velocity_factor,
            t,
        )
    }
}

fn tensor_horizontal_time(
    out: &mut TensorPolynomial,
    a: &[Affine; 3],
    mode: usize,
    i: usize,
    j: usize,
    velocity_factor: &Natural,
    t: usize,
) -> Check<()> {
    if t < 2 {
        let first = scale(
            &affine_mode(a, mode, j, t)?,
            i64::from(WAVES[mode][i]),
            Stage::Tensor,
        )?;
        let second = scale(
            &affine_mode(a, mode, i, t)?,
            i64::from(WAVES[mode][j]),
            Stage::Tensor,
        )?;
        let coefficient = checked(
            add(&first, &second, Stage::Tensor)?.scale(velocity_factor),
            Stage::Tensor,
        )?;
        out.insert(t, 1, &coefficient)?;
    }
    Ok(())
}

fn tensor_vertical_time(
    out: &mut TensorPolynomial,
    nonlinear: &[Quadratic; 2],
    mode: usize,
    rden: &Natural,
    t: usize,
) -> Check<()> {
    let x = scale(&nonlinear[0][t], i64::from(WAVES[mode][0]), Stage::Tensor)?;
    let y = scale(&nonlinear[1][t], i64::from(WAVES[mode][1]), Stage::Tensor)?;
    let coefficient = checked(add(&x, &y, Stage::Tensor)?.scale(rden), Stage::Tensor)?;
    out.insert(t, 0, &scale(&coefficient, 3, Stage::Tensor)?)?;
    out.insert(t, 1, &scale(&coefficient, -4, Stage::Tensor)?)?;
    out.insert(t, 4, &coefficient)
}

#[allow(clippy::too_many_arguments)]
fn tensor_cross_time(
    out: &mut TensorPolynomial,
    a: &[Affine; 3],
    rate: &[Signed; 3],
    nonlinear: &[Quadratic; 2],
    mode: usize,
    component: usize,
    rden: &Natural,
    qden: &Natural,
    velocity_factor: &Natural,
    t: usize,
) -> Check<()> {
    if t < 2 {
        let velocity = checked(
            affine_mode(a, mode, component, t)?.scale(velocity_factor),
            Stage::Tensor,
        )?;
        out.insert(t, 0, &velocity)?;
    }
    if t == 0 {
        let rate_factor = times(&product(qden, qden, Stage::Tensor)?, 12, Stage::Tensor)?;
        let temporal = checked(
            mode_vector(rate, mode, component)?.scale(&rate_factor),
            Stage::Tensor,
        )?;
        out.insert(0, 0, &temporal)?;
        out.insert(0, 2, &temporal.negate())?;
    }
    let nonlinear_factor = times(rden, 4, Stage::Tensor)?;
    let coefficient = checked(
        nonlinear[component][t].scale(&nonlinear_factor),
        Stage::Tensor,
    )?;
    out.insert(t, 0, &coefficient)?;
    out.insert(t, 3, &coefficient.negate())?;
    Ok(())
}

fn validate_initial_word(input: &TriadCellInput, index: usize) -> Check<()> {
    if input.initial[index].denominator == 0 {
        return Err(Refusal::ZeroDenominator(Field::Initial(index)));
    }
    Ok(())
}
fn validate_initial(input: &TriadCellInput) -> Check<()> {
    validate_initial_word(input, 0)?;
    validate_initial_word(input, 1)?;
    validate_initial_word(input, 2)
}

fn initial_common_denominator(input: &TriadCellInput) -> Check<Natural> {
    let d01 = product(
        &natural(input.initial[0].denominator),
        &natural(input.initial[1].denominator),
        Stage::CommonDenominator,
    )?;
    product(
        &d01,
        &natural(input.initial[2].denominator),
        Stage::CommonDenominator,
    )
}

fn scaled_initial_component(input: &TriadCellInput, index: usize) -> Check<Signed> {
    let first = (index + 1) % 3;
    let second = (index + 2) % 3;
    let factor = product(
        &natural(input.initial[first].denominator),
        &natural(input.initial[second].denominator),
        Stage::CommonDenominator,
    )?;
    let magnitude = product(
        &natural(input.initial[index].magnitude),
        &factor,
        Stage::CommonDenominator,
    )?;
    Ok(Signed::from_parts(input.initial[index].negative, magnitude))
}
fn scaled_initial(input: &TriadCellInput) -> Check<[Signed; 3]> {
    Ok([
        scaled_initial_component(input, 0)?,
        scaled_initial_component(input, 1)?,
        scaled_initial_component(input, 2)?,
    ])
}

fn euler_rate_component(initial: &[Signed; 3], common: &Natural, index: usize) -> Check<Signed> {
    let multipliers = [-80, -140, -160];
    let nonlinear_multipliers = [-15, 15, -9];
    let linear = checked(initial[index].scale(common), Stage::EulerRate)?;
    let linear = scale(&linear, multipliers[index], Stage::EulerRate)?;
    let first = (index + 1) % 3;
    let second = (index + 2) % 3;
    let nonlinear = multiply(&initial[first], &initial[second], Stage::EulerRate)?;
    let nonlinear = scale(&nonlinear, nonlinear_multipliers[index], Stage::EulerRate)?;
    add(&linear, &nonlinear, Stage::EulerRate)
}
fn euler_rates(initial: &[Signed; 3], common: &Natural) -> Check<[Signed; 3]> {
    Ok([
        euler_rate_component(initial, common, 0)?,
        euler_rate_component(initial, common, 1)?,
        euler_rate_component(initial, common, 2)?,
    ])
}

fn affine_endpoint(
    initial: &Signed,
    rate: &Signed,
    lift: &Natural,
    duration: RawRatio,
) -> Check<(Affine, Signed)> {
    let affine = [
        checked(initial.scale(lift), Stage::Endpoint)?,
        checked(rate.scale_word(duration.numerator), Stage::Endpoint)?,
    ];
    let endpoint = add(&affine[0], &affine[1], Stage::Endpoint)?;
    Ok((affine, endpoint))
}

fn affine_endpoints(
    initial: &[Signed; 3],
    rate: &[Signed; 3],
    common: &Natural,
    duration: RawRatio,
) -> Check<([Affine; 3], [Signed; 3])> {
    let lift = times(
        &product(common, &natural(duration.denominator), Stage::Endpoint)?,
        20,
        Stage::Endpoint,
    )?;
    let (a0, e0) = affine_endpoint(&initial[0], &rate[0], &lift, duration)?;
    let (a1, e1) = affine_endpoint(&initial[1], &rate[1], &lift, duration)?;
    let (a2, e2) = affine_endpoint(&initial[2], &rate[2], &lift, duration)?;
    Ok(([a0, a1, a2], [e0, e1, e2]))
}

fn mode_moment(
    affine: &[Affine; 3],
    rate: &[Signed; 3],
    mode: usize,
    rden: &Natural,
    qden: &Natural,
) -> Check<Signed> {
    let nonlinear = convection(affine, mode)?;
    let mut moment = Ok(Signed::ZERO);
    let mut component = 0;
    while component < 9 {
        moment = match moment {
            Ok(value) => add_component_moment(
                &value, affine, rate, &nonlinear, mode, component, rden, qden,
            ),
            Err(error) => Err(error),
        };
        component += 1;
    }
    moment
}

#[allow(clippy::too_many_arguments)]
fn add_component_moment(
    moment: &Signed,
    affine: &[Affine; 3],
    rate: &[Signed; 3],
    nonlinear: &[Quadratic; 2],
    mode: usize,
    component: usize,
    rden: &Natural,
    qden: &Natural,
) -> Check<Signed> {
    let polynomial = tensor_component(
        affine,
        rate,
        nonlinear,
        mode,
        component / 3,
        component % 3,
        rden,
        qden,
    )?;
    add(moment, &polynomial.square_moment()?, Stage::Moment)
}

fn add_mode_moment(
    moment: &Signed,
    affine: &[Affine; 3],
    rate: &[Signed; 3],
    mode: usize,
    rden: &Natural,
    qden: &Natural,
) -> Check<Signed> {
    add(
        moment,
        &mode_moment(affine, rate, mode, rden, qden)?,
        Stage::Moment,
    )
}

fn complete_moment(
    affine: &[Affine; 3],
    rate: &[Signed; 3],
    rden: &Natural,
    qden: &Natural,
) -> Check<Signed> {
    let mut moment = Ok(Signed::ZERO);
    let mut mode = 0;
    while mode < 6 {
        moment = match moment {
            Ok(value) => add_mode_moment(&value, affine, rate, mode, rden, qden),
            Err(error) => Err(error),
        };
        mode += 1;
    }
    moment
}

/// Compute the actual nonlinear Euler update and complete reconstructed cell budget.
pub fn check_triad_cell(input: &TriadCellInput) -> Check<WorkCell<'_>> {
    let start = validate(input.start_time, Field::StartTime)?;
    let duration = validate(input.duration, Field::Duration)?;
    if duration.numerator == 0 {
        return Err(Refusal::ZeroDuration);
    }
    let tolerance = validate(input.work_tolerance, Field::WorkTolerance)?;
    let end_time = absolute_end(start, duration)?;
    validate_initial(input)?;
    let common = initial_common_denominator(input)?;
    let initial = scaled_initial(input)?;
    let rden = times(
        &product(&common, &common, Stage::EulerRate)?,
        20,
        Stage::EulerRate,
    )?;
    let qden = product(&rden, &natural(duration.denominator), Stage::Endpoint)?;
    let rate = euler_rates(&initial, &common)?;
    let (affine, endpoints) = affine_endpoints(&initial, &rate, &common, duration)?;
    let tensor_den = times(
        &product(&rden, &product(&qden, &qden, Stage::Tensor)?, Stage::Tensor)?,
        24,
        Stage::Tensor,
    )?;
    let moment = complete_moment(&affine, &rate, &rden, &qden)?;
    if moment.is_negative() {
        return Err(Refusal::ArithmeticInvariant(Stage::Budget));
    }
    let numerator = times(moment.magnitude(), duration.numerator, Stage::Budget)?;
    let denominator = times(
        &product(&tensor_den, &tensor_den, Stage::Budget)?,
        duration.denominator,
        Stage::Budget,
    )?;
    let denominator = times(&denominator, 4 * MOMENT_LCM, Stage::Budget)?;
    let left = times(&numerator, tolerance.denominator, Stage::Tolerance)?;
    let right = times(&denominator, tolerance.numerator, Stage::Tolerance)?;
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
    let budget = WorkBudget {
        numerator,
        denominator: positive(budget_den, Stage::Budget)?,
    };
    Ok(WorkCell {
        input,
        end_time,
        rate: [
            signed_ratio(rate[0].clone(), &rden, Stage::EulerRate)?,
            signed_ratio(rate[1].clone(), &rden, Stage::EulerRate)?,
            signed_ratio(rate[2].clone(), &rden, Stage::EulerRate)?,
        ],
        endpoint: [
            signed_ratio(endpoints[0].clone(), &qden, Stage::Endpoint)?,
            signed_ratio(endpoints[1].clone(), &qden, Stage::Endpoint)?,
            signed_ratio(endpoints[2].clone(), &qden, Stage::Endpoint)?,
        ],
        budget,
        accuracy,
    })
}
