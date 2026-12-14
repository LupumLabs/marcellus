//! Exact scalar witnesses for the stationary nonlinear traction-cap bound.
//!
//! This checker validates rational inequalities. It does not validate a candidate,
//! geometry tube, boundary-defect cap, Korn estimate, or physical observation.
//! Those interpretations must refer to the same immutable witness separately.
//! Work and storage are fixed; no floating arithmetic, allocation, or search is used.

mod arithmetic;
#[cfg(test)]
mod tests;

use arithmetic::{Natural, add, compare, product};
use std::cmp::Ordering;

/// Untrusted nonnegative rational words. A zero denominator is refused by the check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RawRatio {
    pub numerator: u64,
    pub denominator: u64,
}

/// Positive physical parameters in SI units, before finite validation.
#[derive(Debug, PartialEq, Eq)]
pub struct Parameters {
    pub depth: RawRatio,
    pub density: RawRatio,
    pub viscosity: RawRatio,
    pub gravity: RawRatio,
    pub surface_tension: RawRatio,
}

/// Scalar evidence for one stationary, event-free comparison interval.
///
/// `initial_power` encloses `initial_radius^(4/3)` and `cap_forcing` encloses
/// `(korn^2 * defect_cap^4 / (density * viscosity))^(1/3)`. `radius_upper`
/// encloses the resulting energy radius. `observation_norm_squared` is the
/// squared physical-kernel norm with the declared horizontal normalization.
/// Its interpretation and the complete boundary cap are separate premises.
#[derive(Debug, PartialEq, Eq)]
pub struct StationaryWitness {
    pub parameters: Parameters,
    pub initial_radius: RawRatio,
    pub initial_power: RawRatio,
    pub korn: RawRatio,
    pub defect_cap: RawRatio,
    pub cap_forcing: RawRatio,
    pub horizon: RawRatio,
    pub radius_upper: RawRatio,
    pub observation_norm_squared: RawRatio,
    pub height_upper: RawRatio,
    pub tolerance: RawRatio,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field {
    Depth,
    Density,
    Viscosity,
    Gravity,
    SurfaceTension,
    InitialRadius,
    InitialPower,
    Korn,
    DefectCap,
    CapForcing,
    Horizon,
    RadiusUpper,
    ObservationNormSquared,
    HeightUpper,
    Tolerance,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    InitialPower,
    CapForcing,
    Radius,
    Height,
}

/// A finite representation or witness refusal, never a physical lower bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    ZeroDenominator(Field),
    NonPositiveParameter(Field),
    InvalidWitness(Stage),
    ArithmeticCapacity(Stage),
}

/// The supplied sound upper bound is strictly below tolerance, or inconclusive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Accuracy {
    BelowTolerance,
    Inconclusive,
}

/// Successful finite evidence, borrowing the complete checked input.
///
/// The borrow prevents changing a witness while its result is retained.
///
/// ```compile_fail
/// use navier::free_surface::traction_cap::{StationaryWitness, check_stationary};
/// fn replace(witness: &mut StationaryWitness) {
///     let checked = check_stationary(witness).unwrap();
///     witness.height_upper.numerator = 0;
///     let _ = checked.witness();
/// }
/// ```
#[derive(Debug)]
pub struct Checked<'w> {
    witness: &'w StationaryWitness,
    accuracy: Accuracy,
}

impl<'w> Checked<'w> {
    pub const fn witness(&self) -> &'w StationaryWitness {
        self.witness
    }

    pub const fn accuracy(&self) -> Accuracy {
        self.accuracy
    }

    pub const fn height_upper(&self) -> RawRatio {
        self.witness.height_upper
    }

    pub const fn radius_upper(&self) -> RawRatio {
        self.witness.radius_upper
    }
}

fn validate(value: RawRatio, field: Field, positive: bool) -> Result<(), Refusal> {
    if value.denominator == 0 {
        return Err(Refusal::ZeroDenominator(field));
    }
    if positive && value.numerator == 0 {
        return Err(Refusal::NonPositiveParameter(field));
    }
    Ok(())
}

fn at_least(left: &Natural, right: &Natural, stage: Stage) -> Result<(), Refusal> {
    if matches!(compare(left, right), Ordering::Less) {
        Err(Refusal::InvalidWitness(stage))
    } else {
        Ok(())
    }
}

fn initial_power(w: &StationaryWitness) -> Result<(), Refusal> {
    let q = w.initial_power;
    let i = w.initial_radius;
    let left = product(
        [
            q.numerator,
            q.numerator,
            q.numerator,
            i.denominator,
            i.denominator,
            i.denominator,
            i.denominator,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
        ],
        Stage::InitialPower,
    )?;
    let right = product(
        [
            i.numerator,
            i.numerator,
            i.numerator,
            i.numerator,
            q.denominator,
            q.denominator,
            q.denominator,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
        ],
        Stage::InitialPower,
    )?;
    at_least(&left, &right, Stage::InitialPower)
}

fn cap_forcing(w: &StationaryWitness) -> Result<(), Refusal> {
    let c = w.cap_forcing;
    let r = w.parameters.density;
    let m = w.parameters.viscosity;
    let k = w.korn;
    let g = w.defect_cap;
    let left = product(
        [
            c.numerator,
            c.numerator,
            c.numerator,
            r.numerator,
            m.numerator,
            k.denominator,
            k.denominator,
            g.denominator,
            g.denominator,
            g.denominator,
            g.denominator,
            1,
            1,
            1,
        ],
        Stage::CapForcing,
    )?;
    let right = product(
        [
            k.numerator,
            k.numerator,
            g.numerator,
            g.numerator,
            g.numerator,
            g.numerator,
            c.denominator,
            c.denominator,
            c.denominator,
            r.denominator,
            m.denominator,
            1,
            1,
            1,
        ],
        Stage::CapForcing,
    )?;
    at_least(&left, &right, Stage::CapForcing)
}

fn radius(w: &StationaryWitness) -> Result<(), Refusal> {
    let y = w.radius_upper;
    let q = w.initial_power;
    let t = w.horizon;
    let c = w.cap_forcing;
    let left = product(
        [
            y.numerator,
            y.numerator,
            y.numerator,
            y.numerator,
            q.denominator,
            q.denominator,
            q.denominator,
            t.denominator,
            t.denominator,
            t.denominator,
            c.denominator,
            c.denominator,
            c.denominator,
            1,
        ],
        Stage::Radius,
    )?;
    // Clear the common denominator q_d*t_d*c_d, then expand (Q + T*C)^3.
    // Every term has at most fourteen u64 factors; no intermediate is truncated.
    let first = product(
        [
            y.denominator,
            y.denominator,
            y.denominator,
            y.denominator,
            q.numerator,
            q.numerator,
            q.numerator,
            t.denominator,
            t.denominator,
            t.denominator,
            c.denominator,
            c.denominator,
            c.denominator,
            1,
        ],
        Stage::Radius,
    )?;
    let second = product(
        [
            y.denominator,
            y.denominator,
            y.denominator,
            y.denominator,
            3,
            q.numerator,
            q.numerator,
            t.denominator,
            t.denominator,
            c.denominator,
            c.denominator,
            t.numerator,
            c.numerator,
            q.denominator,
        ],
        Stage::Radius,
    )?;
    let third = product(
        [
            y.denominator,
            y.denominator,
            y.denominator,
            y.denominator,
            3,
            q.numerator,
            t.denominator,
            c.denominator,
            t.numerator,
            t.numerator,
            c.numerator,
            c.numerator,
            q.denominator,
            q.denominator,
        ],
        Stage::Radius,
    )?;
    let fourth = product(
        [
            y.denominator,
            y.denominator,
            y.denominator,
            y.denominator,
            t.numerator,
            t.numerator,
            t.numerator,
            c.numerator,
            c.numerator,
            c.numerator,
            q.denominator,
            q.denominator,
            q.denominator,
            1,
        ],
        Stage::Radius,
    )?;
    let right = add(&first, &second, Stage::Radius)?;
    let right = add(&right, &third, Stage::Radius)?;
    let right = add(&right, &fourth, Stage::Radius)?;
    at_least(&left, &right, Stage::Radius)
}

fn height(w: &StationaryWitness) -> Result<(), Refusal> {
    let h = w.height_upper;
    let r = w.parameters.density;
    let g = w.parameters.gravity;
    let n = w.observation_norm_squared;
    let y = w.radius_upper;
    let left = product(
        [
            h.numerator,
            h.numerator,
            r.numerator,
            g.numerator,
            n.denominator,
            y.denominator,
            y.denominator,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
        ],
        Stage::Height,
    )?;
    let right = product(
        [
            n.numerator,
            y.numerator,
            y.numerator,
            h.denominator,
            h.denominator,
            r.denominator,
            g.denominator,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
        ],
        Stage::Height,
    )?;
    at_least(&left, &right, Stage::Height)
}

/// Checks the four stationary scalar inequalities against the exact supplied words.
///
/// All fields are validated before witness inequalities, in declaration order.
/// A valid over-tolerance bound returns `Ok` with `Accuracy::Inconclusive`.
/// Physical admissions are not checked or inferred by this function.
pub fn check_stationary(witness: &StationaryWitness) -> Result<Checked<'_>, Refusal> {
    let p = &witness.parameters;
    validate(p.depth, Field::Depth, true)?;
    validate(p.density, Field::Density, true)?;
    validate(p.viscosity, Field::Viscosity, true)?;
    validate(p.gravity, Field::Gravity, true)?;
    validate(p.surface_tension, Field::SurfaceTension, true)?;
    validate(witness.initial_radius, Field::InitialRadius, false)?;
    validate(witness.initial_power, Field::InitialPower, false)?;
    validate(witness.korn, Field::Korn, false)?;
    validate(witness.defect_cap, Field::DefectCap, false)?;
    validate(witness.cap_forcing, Field::CapForcing, false)?;
    validate(witness.horizon, Field::Horizon, false)?;
    validate(witness.radius_upper, Field::RadiusUpper, false)?;
    validate(
        witness.observation_norm_squared,
        Field::ObservationNormSquared,
        false,
    )?;
    validate(witness.height_upper, Field::HeightUpper, false)?;
    validate(witness.tolerance, Field::Tolerance, false)?;
    initial_power(witness)?;
    cap_forcing(witness)?;
    radius(witness)?;
    height(witness)?;
    let left =
        u128::from(witness.height_upper.numerator) * u128::from(witness.tolerance.denominator);
    let right =
        u128::from(witness.tolerance.numerator) * u128::from(witness.height_upper.denominator);
    let accuracy = if left < right {
        Accuracy::BelowTolerance
    } else {
        Accuracy::Inconclusive
    };
    Ok(Checked { witness, accuracy })
}
