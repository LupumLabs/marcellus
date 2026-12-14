//! Exact finite action and joint residual flux for the fixed curved chart.
//!
//! This checkpoint has no continuum work-budget authority. Its immutable case
//! is rho=mu=h=L0=1, absolute time `[0,1]`, eta=t*cos(x)*cos(y)/100, the declared
//! Piola candidate, its time-zero state, and its fixed Cartesian load.

use super::arithmetic::{self, Natural, Signed};

mod action;
mod field;
mod polynomial;
pub use polynomial::ExactTerm;
#[cfg(test)]
mod tests;

/// Untrusted signed magnitude; negative zero is admitted and canonicalized.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signed128 {
    pub negative: bool,
    pub magnitude: u128,
}

/// B(r)=(1/100)*sum(coefficients[n-2]/denominator*r^n), n=2,...,10.
#[derive(Debug, PartialEq, Eq)]
pub struct TestInput {
    pub denominator: u128,
    pub coefficients: [Signed128; 9],
}

/// A deterministic bound on coefficient-pair visits, not a wall-clock limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkLimit {
    pub coefficient_pairs: u64,
}

impl WorkLimit {
    pub const DEFAULT: Self = Self {
        coefficient_pairs: 1_000_000,
    };
}

/// Denominator `2^p[0] * 100^p[1] * test_denominator^p[2] * lcm(1,...,25)^p[3]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoefficientScale {
    powers: [u8; 4],
}

impl CoefficientScale {
    pub const fn powers(self) -> [u8; 4] {
        self.powers
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Input,
    Polynomial,
    Candidate,
    Test,
    Acceleration,
    Action,
    Flux,
    Identity,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Identity {
    CandidateDivergence,
    TestDivergence,
    CandidateBottom(u8),
    TestBottom(u8),
    Kinematics,
    InitialState(u8),
    FluxDerivative(u8),
    FluxTop(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    ZeroDenominator,
    ArithmeticCapacity(Stage),
    PolynomialBandwidth,
    TermCapacity,
    WorkExhausted,
    Identity(Identity),
}

type Check<T> = Result<T, Refusal>;

#[derive(Debug)]
struct Work {
    limit: u64,
    used: u64,
}

impl Work {
    fn charge(&mut self, amount: u64) -> Check<()> {
        if amount > self.limit - self.used {
            return Err(Refusal::WorkExhausted);
        }
        self.used += amount;
        Ok(())
    }
}

/// Read-only exact terms, held privately by an accepted result.
#[derive(Clone, Debug)]
pub struct ExactField {
    polynomial: polynomial::Polynomial,
    coefficient_denominator: Natural,
    jacobian_power: u8,
}

impl ExactField {
    pub fn term_count(&self) -> usize {
        self.polynomial.terms.len()
    }

    pub fn terms(&self) -> &[ExactTerm] {
        &self.polynomial.terms
    }
    pub const fn scale(&self) -> CoefficientScale {
        self.polynomial.scale
    }
    pub const fn jacobian_power(&self) -> u8 {
        self.jacobian_power
    }
    pub fn coefficient_denominator(&self) -> &[u64; 64] {
        self.coefficient_denominator.limbs()
    }
}

/// The accepting call retains its actual immutable coefficient input.
///
/// ```compile_fail
/// use navier::free_surface::complete_work::curved::{TestInput, WorkLimit, check_action};
/// fn replace(input: &mut TestInput) {
///     let checked = check_action(input, WorkLimit::DEFAULT).unwrap();
///     input.denominator = 1;
///     let _ = checked.input();
/// }
/// ```
#[derive(Debug)]
pub struct CheckedAction<'a> {
    input: &'a TestInput,
    candidate: [ExactField; 3],
    initial: [ExactField; 3],
    test: [ExactField; 3],
    strain: [[ExactField; 3]; 3],
    acceleration: [ExactField; 3],
    force: [ExactField; 3],
    load_density: [ExactField; 3],
    pressure: ExactField,
    residual: [ExactField; 3],
    reference_force: [ExactField; 3],
    reference_top: [ExactField; 3],
    flux: [ExactField; 3],
    energy: ExactField,
    action: ExactField,
    minorant: ExactField,
    coefficient_pairs: u64,
}

impl<'a> CheckedAction<'a> {
    pub const fn input(&self) -> &'a TestInput {
        self.input
    }

    /// These are absolute physical-time endpoints, not test normalization data.
    pub const fn start_time(&self) -> super::RawRatio {
        super::RawRatio {
            numerator: 0,
            denominator: 1,
        }
    }

    pub const fn end_time(&self) -> super::RawRatio {
        super::RawRatio {
            numerator: 1,
            denominator: 1,
        }
    }

    /// Cartesian component order is x,y,z; depth is r=z_reference+1.
    pub const fn candidate(&self) -> &[ExactField; 3] {
        &self.candidate
    }
    pub const fn initial_state(&self) -> &[ExactField; 3] {
        &self.initial
    }
    pub const fn test(&self) -> &[ExactField; 3] {
        &self.test
    }
    /// Row is vector component, column is physical derivative direction.
    pub const fn strain(&self) -> &[[ExactField; 3]; 3] {
        &self.strain
    }
    pub const fn acceleration(&self) -> &[ExactField; 3] {
        &self.acceleration
    }
    pub const fn force(&self) -> &[ExactField; 3] {
        &self.force
    }
    /// Fixed Cartesian traction multiplied by actual area / horizontal area.
    pub const fn cartesian_load_density(&self) -> &[ExactField; 3] {
        &self.load_density
    }
    pub const fn auxiliary_pressure(&self) -> &ExactField {
        &self.pressure
    }
    pub const fn bulk_residual(&self) -> &[ExactField; 3] {
        &self.residual
    }
    pub const fn reference_force(&self) -> &[ExactField; 3] {
        &self.reference_force
    }
    pub const fn reference_top(&self) -> &[ExactField; 3] {
        &self.reference_top
    }
    pub const fn flux(&self) -> &[ExactField; 3] {
        &self.flux
    }
    pub const fn energy_integrand(&self) -> &ExactField {
        &self.energy
    }
    pub const fn action_integrand(&self) -> &ExactField {
        &self.action
    }
    pub const fn minorant_integrand(&self) -> &ExactField {
        &self.minorant
    }

    pub const fn coefficient_pairs(&self) -> u64 {
        self.coefficient_pairs
    }
}

fn publish(field: &field::RationalField, denominator: &Natural) -> Check<ExactField> {
    let coefficient_denominator = field.numerator.scale.denominator(denominator)?;
    Ok(ExactField {
        polynomial: field.numerator.clone(),
        coefficient_denominator,
        jacobian_power: field.power,
    })
}

fn publish_vector(
    fields: &[field::RationalField; 3],
    denominator: &Natural,
) -> Check<[ExactField; 3]> {
    Ok([
        publish(&fields[0], denominator)?,
        publish(&fields[1], denominator)?,
        publish(&fields[2], denominator)?,
    ])
}

fn publish_matrix(
    fields: &[[field::RationalField; 3]; 3],
    denominator: &Natural,
) -> Check<[[ExactField; 3]; 3]> {
    Ok([
        publish_vector(&fields[0], denominator)?,
        publish_vector(&fields[1], denominator)?,
        publish_vector(&fields[2], denominator)?,
    ])
}

/// Reconstruct and check the fixed candidate/test action and full joint flux.
/// The producer supplies only B's coefficients. No scalar budget is admitted.
pub fn check_action(input: &TestInput, limit: WorkLimit) -> Check<CheckedAction<'_>> {
    if input.denominator == 0 {
        return Err(Refusal::ZeroDenominator);
    }
    let b = action::build(input, limit)?;
    let d = &b.kernel.denominator;
    Ok(CheckedAction {
        input,
        candidate: publish_vector(&b.candidate, d)?,
        initial: publish_vector(&b.initial, d)?,
        test: publish_vector(&b.test, d)?,
        strain: publish_matrix(&b.strain, d)?,
        acceleration: publish_vector(&b.acceleration, d)?,
        force: publish_vector(&b.force, d)?,
        load_density: publish_vector(&b.load_density, d)?,
        pressure: publish(&b.pressure, d)?,
        residual: publish_vector(&b.residual, d)?,
        reference_force: publish_vector(&b.reference_force, d)?,
        reference_top: publish_vector(&b.reference_top, d)?,
        flux: publish_vector(&b.flux, d)?,
        energy: publish(&b.energy, d)?,
        action: publish(&b.action, d)?,
        minorant: publish(&b.minorant, d)?,
        coefficient_pairs: b.kernel.work.used,
    })
}
