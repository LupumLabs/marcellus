//! Prospective signed observer bounds for one reciprocal Radau chart.

use super::{
    Matrix, Problem, State, Step,
    advance::{self, Prepared},
    certificate::{self, Audit, Bounds, Certificate, ExactState, Ldl, UpperSum, dot, sqrt_bounds},
    decision::{
        Decision, HEIGHT_TOLERANCE_FM, RADAU_INVERSE_DENOMINATOR, RADAU_INVERSE_NUMERATORS,
        RADAU_WEIGHT_DENOMINATOR, RADAU_WEIGHT_NUMERATORS, classify,
    },
    velocity_descriptor::initial_velocity_factor,
};
use crate::stretching::word_ratio;
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{array::from_fn, io};

#[derive(Debug, thiserror::Error)]
pub(super) enum Error {
    #[error(transparent)]
    Certificate(#[from] certificate::Error),
    #[error(transparent)]
    Candidate(#[from] advance::Error),
    #[error("B4 velocity spaces do not share the nested reciprocal rows")]
    NonNestedB4,
    #[error("B5 velocity perturbation must preserve the retained velocity and every height")]
    InvalidB5Perturbation,
    #[error("invalid signed observer tolerance interval")]
    InvalidDecision,
    #[error("prospective and independent primal observer intervals are disjoint")]
    PrimalDisagreement,
    #[error("combined and separate velocity observer intervals are disjoint")]
    AdditivityDisagreement,
}

impl From<Error> for io::Error {
    fn from(error: Error) -> Self {
        Self::new(io::ErrorKind::InvalidData, error)
    }
}

pub(super) struct ObserverPrediction {
    pub(super) interval: [i64; 2],
    pub(super) decision: Decision,
    pub(super) dual_residual_square_upper: Q,
    pub(super) radius_upper: Q,
    bounds: Bounds,
}

pub(super) struct Prediction {
    pub(super) observers: [ObserverPrediction; 2],
    pub(super) rhs_square_upper: Q,
    pub(super) source_error_square_upper: Q,
    pub(super) velocity_stage_rows: usize,
}

impl Prediction {
    pub(super) fn check_difference(
        &self,
        positive: &Certificate,
        negative: &Certificate,
    ) -> Result<[[i64; 2]; 2], Error> {
        let check =
            |observer: usize, a: &certificate::Observation, b: &certificate::Observation| {
                let lower = &a.lower - &b.upper;
                let upper = &a.upper - &b.lower;
                if !overlaps(&self.observers[observer].bounds, &lower, &upper) {
                    return Err(Error::PrimalDisagreement);
                }
                Ok(certificate::femtometres(&lower, &upper)?)
            };
        Ok([
            check(0, &positive.point, &negative.point)?,
            check(1, &positive.square, &negative.square)?,
        ])
    }

    pub(super) fn check_homogeneous(&self, homogeneous: &Certificate) -> Result<(), Error> {
        for (prospective, primal) in self
            .observers
            .iter()
            .zip([&homogeneous.point, &homogeneous.square])
        {
            if !overlaps(&prospective.bounds, &primal.lower, &primal.upper) {
                return Err(Error::PrimalDisagreement);
            }
        }
        Ok(())
    }

    pub(super) fn check_additivity(&self, parts: [&Self; 2]) -> Result<(), Error> {
        for (i, combined) in self.observers.iter().enumerate() {
            let [a, b] = parts.map(|part| &part.observers[i].bounds.0);
            if !overlaps(&combined.bounds, &(&a[0] + &b[0]), &(&a[1] + &b[1])) {
                return Err(Error::AdditivityDisagreement);
            }
        }
        Ok(())
    }
}

fn overlaps(bounds: &Bounds, lower: &Q, upper: &Q) -> bool {
    &bounds.0[0] <= upper && lower <= &bounds.0[1]
}

/// For the zero extension of B4's source, bound enriched minus retained at the
/// endpoint using only the retained forward stages and the enriched operator.
/// The retained trace must be the restriction of the same exact graph trace.
pub(super) fn b4(
    old: &Problem,
    old_source: &State,
    old_step: &Step,
    enriched: &Prepared<'_>,
) -> Result<(Prediction, Certificate), Error> {
    let retained = old.mass.len();
    let problem = enriched.problem;
    let nv = problem.mass.len();
    if retained == 0
        || retained >= nv
        || old.duration != problem.duration
        || old.waves != problem.waves
        || old.restoring != problem.restoring
        || !diagonal_extension(&old.mass, &problem.mass, retained)
        || !diagonal_extension(&old.viscosity, &problem.viscosity, retained)
        || old.wind.iter().zip(&problem.wind).any(|(old, full)| {
            full.len() != nv || old != &full[..retained] || !zero(&full[retained..])
        })
        || old_step.trace.len() != enriched.trace.len()
        || old_step
            .trace
            .iter()
            .zip(enriched.trace)
            .any(|(old, full)| old != &full[..retained])
    {
        return Err(Error::NonNestedB4);
    }

    let old_certificate = certificate::verify(old, old_source, old_step)?;
    let audit = Audit::new(problem, enriched.trace)?;
    let added_mass: Matrix<_> = problem.mass[retained..]
        .iter()
        .map(|row| row[retained..].to_vec())
        .collect();
    let added_ldl =
        Ldl::factor(&added_mass, true).ok_or(certificate::Error::MassNotPositiveDefinite)?;

    // On the exact retained solution only the new momentum rows are left.
    // Move the positive reciprocal pressure residual to the right-hand side.
    let momentum = old_step.stages.each_ref().map(|stage| {
        let pressure = stage
            .height
            .iter()
            .zip(&problem.restoring)
            .map(|(h, c)| -&problem.duration * c * word_ratio(h.to_bits()))
            .collect();
        let (mut rows, _) = audit.trace.actions(vec![Q::ZERO; nv], pressure);
        rows[..retained].fill(Bounds::ZERO);
        rows
    });
    let stored_square: Q = momentum
        .iter()
        .zip(radau_weights())
        .map(|(r, b)| b * added_ldl.dual_square_upper(r[retained..].to_vec()))
        .sum();

    // Bound the change in omitted pressure from the retained stage error.
    // Sum the squared mass-dual trace rows weighted by the height stiffness.
    let trace_square: Q = enriched
        .trace
        .iter()
        .zip(&problem.restoring)
        .map(|(row, c)| {
            let added = row[retained..]
                .iter()
                .map(|cell| {
                    Bounds([cell.lower, cell.upper].map(|value| word_ratio(value.to_bits())))
                })
                .collect();
            c * added_ldl.dual_square_upper(added)
        })
        .sum();
    let source_error_square =
        problem.duration.pow(2) * trace_square * &old_certificate.residual_square_upper;
    let rhs_square = &stored_square
        + &source_error_square
        + sqrt_upper(&stored_square * &source_error_square) * BigInt::from(2);

    let duals = Duals::new(enriched, &audit)?;
    let prediction = duals.enclose(Forcing {
        momentum,
        rhs_square,
        old_error: Some(OldError {
            retained,
            mass: &added_mass,
            square: source_error_square,
        }),
    })?;
    Ok((prediction, old_certificate))
}

fn diagonal_extension(old: &Matrix<Q>, full: &Matrix<Q>, retained: usize) -> bool {
    old.len() == retained
        && full[..retained]
            .iter()
            .zip(old)
            .all(|(row, old)| row[..retained] == old[..] && zero(&row[retained..]))
        && full[retained..].iter().all(|row| zero(&row[..retained]))
}

fn zero(vector: &[Q]) -> bool {
    vector.iter().all(|entry| entry == &Q::ZERO)
}

/// Both certified observer transpose candidates for one frozen B5 chart.
/// Any subset of the added initial velocity can be tested on these same duals.
pub(super) struct B5<'a> {
    duals: Duals<'a>,
    audit: Audit<'a>,
    retained: usize,
}

impl<'a> B5<'a> {
    pub(super) fn new(enriched: &Prepared<'a>, retained: usize) -> Result<Self, Error> {
        let problem = enriched.problem;
        if retained == 0 || retained >= problem.mass.len() {
            return Err(Error::InvalidB5Perturbation);
        }
        let audit = Audit::new(problem, enriched.trace)?;
        Ok(Self {
            duals: Duals::new(enriched, &audit)?,
            audit,
            retained,
        })
    }

    pub(super) fn audit(&self) -> &Audit<'a> {
        &self.audit
    }

    pub(super) fn predict(&self, delta: &State) -> Result<Prediction, Error> {
        let problem = self.duals.problem;
        let delta = ExactState::decode(delta, problem.mass.len(), problem.restoring.len())?;
        if !zero(&delta.velocity[..self.retained]) || !zero(&delta.height) {
            return Err(Error::InvalidB5Perturbation);
        }
        let weak_delta: Vec<_> = problem
            .mass
            .iter()
            .map(|row| dot(row, &delta.velocity))
            .collect();
        let stage_factors = [false, true].map(initial_velocity_factor);
        // A difference on the same chart cancels the wind. The source term
        // at stage j is (sum_k R_jk) M delta_v and the height source is zero.
        let momentum = stage_factors.map(|factor| {
            weak_delta
                .iter()
                .map(|entry| Bounds::point(entry * BigInt::from(factor)))
                .collect()
        });
        let source_weight: Q = stage_factors
            .into_iter()
            .zip(radau_weights())
            .map(|(factor, b)| b * BigInt::from(factor).pow(2))
            .sum();
        let rhs_square = source_weight * dot(&weak_delta, &delta.velocity);
        self.duals.enclose(Forcing {
            momentum,
            rhs_square,
            old_error: None,
        })
    }
}

struct OldError<'a> {
    retained: usize,
    mass: &'a Matrix<Q>,
    square: Q,
}

struct Forcing<'a> {
    momentum: [Vec<Bounds>; 2],
    rhs_square: Q,
    old_error: Option<OldError<'a>>,
}

struct Duals<'a> {
    problem: &'a Problem,
    velocity_stage_rows: usize,
    observers: [CertifiedDual; 2],
}

impl<'a> Duals<'a> {
    fn new(enriched: &Prepared<'a>, audit: &Audit<'a>) -> Result<Self, Error> {
        let problem = enriched.problem;
        let mut observers: [Vec<Bounds>; 2] =
            from_fn(|_| Vec::with_capacity(problem.restoring.len()));
        for weights in certificate::cosine_weights(&problem.waves) {
            for (observer, weight) in observers.iter_mut().zip(weights) {
                observer.extend([weight, Bounds::ZERO]);
            }
        }
        let solve = |observer: &[Bounds]| {
            let midpoint = |weight: &Bounds| {
                advance::approximate(&((&weight.0[0] + &weight.0[1]) / BigInt::from(2)))
            };
            let approximate = observer
                .iter()
                .map(midpoint)
                .collect::<Result<Vec<_>, _>>()?;
            let stages = enriched.transpose(&approximate)?;
            CertifiedDual::check(audit, observer, &stages)
        };
        Ok(Self {
            problem,
            velocity_stage_rows: enriched.velocity_stage_rows(),
            observers: [solve(&observers[0])?, solve(&observers[1])?],
        })
    }

    fn enclose(&self, forcing: Forcing<'_>) -> Result<Prediction, Error> {
        let [origin, square] = &self.observers;
        Ok(Prediction {
            observers: [origin.enclose(&forcing)?, square.enclose(&forcing)?],
            rhs_square_upper: forcing.rhs_square,
            source_error_square_upper: forcing.old_error.map_or(Q::ZERO, |error| error.square),
            velocity_stage_rows: self.velocity_stage_rows,
        })
    }
}

struct CertifiedDual {
    velocity: [Vec<Q>; 2],
    residual_square_upper: Q,
}

impl CertifiedDual {
    fn check(audit: &Audit<'_>, observer: &[Bounds], stages: &[State; 2]) -> Result<Self, Error> {
        let problem = audit.problem;
        let nv = problem.mass.len();
        let nh = problem.restoring.len();
        let exact = [
            ExactState::decode(&stages[0], nv, nh)?,
            ExactState::decode(&stages[1], nv, nh)?,
        ];
        let residual_square_upper = transpose_residual(audit, observer, &exact);
        Ok(Self {
            velocity: exact.map(|stage| stage.velocity),
            residual_square_upper,
        })
    }

    fn enclose(&self, forcing: &Forcing<'_>) -> Result<ObserverPrediction, Error> {
        let mut bounds = Bounds::ZERO;
        for (stage, rows) in self.velocity.iter().zip(&forcing.momentum) {
            for (multiplier, row) in stage.iter().zip(rows) {
                bounds.add_scaled(row, multiplier);
            }
        }

        // The exact remainder is the weak transpose residual acting on the
        // stage difference. Passivity bounds its weighted energy by the
        // forcing's weighted dual norm. B4 also pays for the old stage error.
        let mut radius = sqrt_upper(&forcing.rhs_square * &self.residual_square_upper);
        if let Some(error) = &forcing.old_error {
            let multiplier_square: Q = self
                .velocity
                .iter()
                .zip(radau_weights())
                .map(|(a, b)| {
                    let added = &a[error.retained..];
                    let mass_square: Q = error
                        .mass
                        .iter()
                        .zip(added)
                        .map(|(row, value)| value * dot(row, added))
                        .sum();
                    mass_square / b
                })
                .sum();
            radius += sqrt_upper(&error.square * multiplier_square);
        }
        bounds.0[0] -= &radius;
        bounds.0[1] += &radius;
        let [lower, upper] = bounds.0.each_ref();
        let interval = certificate::femtometres(lower, upper)?;
        let decision = classify(interval[0], interval[1], HEIGHT_TOLERANCE_FM);
        if decision == Decision::Invalid {
            return Err(Error::InvalidDecision);
        }
        Ok(ObserverPrediction {
            interval,
            decision,
            dual_residual_square_upper: self.residual_square_upper.clone(),
            radius_upper: radius,
            bounds,
        })
    }
}

fn transpose_residual(audit: &Audit<'_>, observer: &[Bounds], stages: &[ExactState; 2]) -> Q {
    let problem = audit.problem;
    let inverse = RADAU_INVERSE_NUMERATORS
        .map(|row| row.map(|n| Q::new(n.into(), RADAU_INVERSE_DENOMINATOR.into())));
    radau_weights()
        .into_iter()
        .enumerate()
        .map(|(j, b)| {
            let transpose_time = |first: &[Q], last: &[Q]| {
                first
                    .iter()
                    .zip(last)
                    .map(|(a, b)| &inverse[0][j] * a + &inverse[1][j] * b)
                    .collect::<Vec<_>>()
            };
            let [first, last] = stages;
            let temporal_velocity = transpose_time(&first.velocity, &last.velocity);
            let temporal_height = transpose_time(&first.height, &last.height);
            let stage = &stages[j];
            let duration = &problem.duration;

            // With s = observer - H^T lambda, the graph terms are
            // +D B^T c in momentum and -D C B a in height.
            let flux_weights = stage.velocity.iter().map(|a| -duration * a).collect();
            let momentum_weights = stage.height.iter().map(|c| duration * c).collect();
            let (mut momentum, flux) = audit.trace.actions(flux_weights, momentum_weights);
            for ((row, mass), viscosity) in momentum
                .iter_mut()
                .zip(&problem.mass)
                .zip(&problem.viscosity)
            {
                row.shift(
                    -dot(mass, &temporal_velocity) - duration * dot(viscosity, &stage.velocity),
                );
            }
            let mut height_square = UpperSum::default();
            for (i, ((time, flux), c)) in temporal_height
                .into_iter()
                .zip(flux)
                .zip(&problem.restoring)
                .enumerate()
            {
                let mut row = if j == 1 {
                    observer[i].clone()
                } else {
                    Bounds::ZERO
                };
                row.shift(-time);
                row.add_scaled(&flux, c);
                height_square.add(row.square_upper() / c);
            }

            // The raw transpose used an unweighted stage pairing. Its dual
            // residual square therefore uses inverse Radau weights and C^-1.
            (audit.mass.dual_square_upper(momentum) + height_square.total()) / b
        })
        .sum()
}

fn radau_weights() -> [Q; 2] {
    RADAU_WEIGHT_NUMERATORS.map(|n| Q::new(n.into(), RADAU_WEIGHT_DENOMINATOR.into()))
}

fn sqrt_upper(square: Q) -> Q {
    let [_, upper] = sqrt_bounds(&square);
    upper
}

#[cfg(test)]
#[path = "velocity_dual/tests.rs"]
mod tests;
