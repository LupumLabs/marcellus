//! A posteriori bounds for the reciprocal frozen-graph Radau stages.

use super::{
    Problem, State, Step, TraceInterval,
    decision::{RADAU_WEIGHT_DENOMINATOR, RADAU_WEIGHT_NUMERATORS},
};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::collections::BTreeSet;

#[path = "certificate/arithmetic.rs"]
mod arithmetic;
#[path = "certificate/mass.rs"]
mod mass;
#[path = "certificate/observation.rs"]
mod observation;
#[path = "certificate/residual.rs"]
mod residual;

pub(super) use arithmetic::{Bounds, UpperSum, dot, sqrt_bounds};
pub(super) use mass::Ldl;
pub(super) use observation::cosine_weights;
pub(super) use residual::Trace;

#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub(super) enum Error {
    #[error("invalid reciprocal graph physical dimensions or weights")]
    InvalidProblem,
    #[error("invalid or repeated reciprocal graph wave")]
    InvalidWave,
    #[error("mass is not positive definite")]
    MassNotPositiveDefinite,
    #[error("viscous form is not nonnegative")]
    ViscousFormNotNonnegative,
    #[error("incomplete reciprocal graph trace")]
    IncompleteTrace,
    #[error("invalid reciprocal graph trace interval")]
    InvalidTraceInterval,
    #[error("incomplete reciprocal graph stage or source")]
    IncompleteState,
    #[error("non-finite reciprocal graph state")]
    NonFiniteState,
    #[error("reciprocal graph observation exceeds femtometre range")]
    ObservationOutOfRange,
}

pub(super) struct Certificate {
    pub residual_square_upper: Q,
    pub endpoint_energy_radius_upper: Q,
    pub point: Observation,
    pub square: Observation,
}

pub(super) struct Observation {
    pub lower: Q,
    pub upper: Q,
    pub radius: Q,
}

impl Observation {
    pub(super) fn femtometres(&self) -> Result<[i64; 2], Error> {
        femtometres(&self.lower, &self.upper)
    }
}

pub(super) fn difference_femtometres(
    full: &Observation,
    projected: &Observation,
) -> Result<[i64; 2], Error> {
    femtometres(
        &(&full.lower - &projected.upper),
        &(&full.upper - &projected.lower),
    )
}

pub(super) fn femtometres(lower: &Q, upper: &Q) -> Result<[i64; 2], Error> {
    let scale = BigInt::from(1_000_000_000_000_000_u64);
    let lo = i64::try_from((lower * &scale).floor().to_integer());
    let hi = i64::try_from((upper * &scale).ceil().to_integer());
    match (lo, hi) {
        (Ok(lo), Ok(hi)) => Ok([lo, hi]),
        _ => Err(Error::ObservationOutOfRange),
    }
}

pub(super) struct ExactState {
    pub(super) velocity: Vec<Q>,
    pub(super) height: Vec<Q>,
}

impl ExactState {
    pub(super) fn decode(state: &State, nv: usize, nh: usize) -> Result<Self, Error> {
        if state.velocity.len() != nv || state.height.len() != nh {
            return Err(Error::IncompleteState);
        }
        let decode = |values: &[f64]| {
            values
                .iter()
                .map(|&value| Q::from_float(value).ok_or(Error::NonFiniteState))
                .collect::<Result<_, _>>()
        };
        Ok(Self {
            velocity: decode(&state.velocity)?,
            height: decode(&state.height)?,
        })
    }
}

pub(super) fn verify(
    problem: &Problem,
    initial: &State,
    step: &Step,
) -> Result<Certificate, Error> {
    verify_stages(problem, initial, &step.trace, &step.stages)
}

pub(super) fn verify_stages(
    problem: &Problem,
    initial: &State,
    trace: &[Vec<TraceInterval>],
    stages: &[State; 2],
) -> Result<Certificate, Error> {
    Audit::new(problem, trace)?.verify(initial, stages, &problem.wind)
}

pub(super) fn observer_bounds(
    waves: &[[i32; 2]],
    restoring: &[Q],
    endpoint: &[Q],
    endpoint_energy_square: &Q,
) -> [Observation; 2] {
    observation::bounds(waves, restoring, endpoint, endpoint_energy_square)
}

/// Checked physical operands reusable across right-hand sides on one chart.
pub(super) struct Audit<'a> {
    pub(super) problem: &'a Problem,
    pub(super) mass: Ldl,
    pub(super) trace: Trace<'a>,
}

impl<'a> Audit<'a> {
    pub(super) fn new(problem: &'a Problem, rows: &'a [Vec<TraceInterval>]) -> Result<Self, Error> {
        let nv = problem.mass.len();
        let nh = problem.restoring.len();
        if nv == 0
            || nh == 0
            || problem.waves.len().checked_mul(2) != Some(nh)
            || problem.duration <= Q::ZERO
            || problem.viscosity.len() != nv
            || problem.wind.iter().any(|load| load.len() != nv)
            || problem
                .restoring
                .as_chunks::<2>()
                .0
                .iter()
                .any(|phases| phases[0] <= Q::ZERO || phases[1] != phases[0])
        {
            return Err(Error::InvalidProblem);
        }
        let mut waves = BTreeSet::new();
        if problem
            .waves
            .iter()
            .any(|&[x, y]| !(x > 0 || (x == 0 && y > 0)) || !waves.insert([x, y]))
        {
            return Err(Error::InvalidWave);
        }

        let mass = Ldl::factor(&problem.mass, true).ok_or(Error::MassNotPositiveDefinite)?;
        Ldl::factor(&problem.viscosity, false).ok_or(Error::ViscousFormNotNonnegative)?;
        let trace = Trace::new(rows, nv, nh)?;
        Ok(Self {
            problem,
            mass,
            trace,
        })
    }

    pub(super) fn verify(
        &self,
        initial: &State,
        stages: &[State; 2],
        wind: &[Vec<Q>; 2],
    ) -> Result<Certificate, Error> {
        let problem = self.problem;
        let nv = problem.mass.len();
        let nh = problem.restoring.len();
        if wind.iter().any(|load| load.len() != nv) {
            return Err(Error::InvalidProblem);
        }
        let source = ExactState::decode(initial, nv, nh)?;
        let stages = [
            ExactState::decode(&stages[0], nv, nh)?,
            ExactState::decode(&stages[1], nv, nh)?,
        ];
        let residual_square_upper = residual::square_upper(self, &source, &stages, wind);

        // With W = diag(M,C), the paired B and B^T terms do zero work in W.
        // Sym(diag(b) A^-1) - diag(b) = (3/8) [[1,-1],[-1,1]], so the
        // b-weighted squared stage error is bounded by the squared dual residual.
        // Radau is stiffly accurate and b_2 = 1/4, giving the endpoint factor 4.
        let endpoint_energy_square = &residual_square_upper
            * Q::new(
                RADAU_WEIGHT_DENOMINATOR.into(),
                RADAU_WEIGHT_NUMERATORS[1].into(),
            );
        let [_, endpoint_energy_radius_upper] = sqrt_bounds(&endpoint_energy_square);
        let [point, square] = observer_bounds(
            &problem.waves,
            &problem.restoring,
            &stages[1].height,
            &endpoint_energy_square,
        );
        Ok(Certificate {
            residual_square_upper,
            endpoint_energy_radius_upper,
            point,
            square,
        })
    }
}

#[cfg(test)]
#[path = "certificate/tests.rs"]
mod tests;
