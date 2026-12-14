//! Continuation through B6 and B7 from the same certified moving B5 endpoint.

use super::{
    super::{
        Clock, ExactState, I, Ldl, Physical, Problem, Slab, convection::CertifiedEndpoint,
        height_intervals, invalid, observer_bounds, successor,
    },
    ResetSeparation, TailDelta, TailMethod, TailReceipts, TailReport, TailStep, certificate,
    difference,
    equations::{AuditedFrozenStages, AuditedStages, StageForms},
    frozen_source, solve,
    source::{Family, Posterior},
};
use crate::reciprocal_graph::{State, assembly::Geometry};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::io;

pub(super) struct Projection<'a> {
    pub(super) method: TailMethod,
    pub(super) words: &'a State,
    pub(super) family: &'a Family,
    pub(super) depth_lower: &'a [Q; 2],
    pub(super) mass_factor: &'a Ldl,
}

pub(super) struct TailStart<'a, 'source> {
    pub(super) clock: Clock,
    pub(super) prior: &'a Posterior<'source>,
    pub(super) solution: Projection<'a>,
}

struct Endpoint {
    carried: CertifiedEndpoint,
    exact: ExactState,
    step: TailStep,
    height_radius: Q,
    curl_radius: Q,
}

struct Continuation<'a, 'metric> {
    slab: &'a Slab,
    physical: &'a Physical<'metric>,
}

impl Continuation<'_, '_> {
    fn project(
        &self,
        problem: &Problem,
        clock: Clock,
        prior: &Posterior<'_>,
        solution: Projection<'_>,
    ) -> io::Result<Endpoint> {
        let Projection {
            method,
            words,
            family,
            depth_lower,
            mass_factor,
        } = solution;
        let mid_depth = self.slab.depth() / BigInt::from(2);
        if depth_lower.iter().any(|depth| depth <= &mid_depth) {
            return Err(invalid(
                "wet continuation does not certify the common mid-depth plane",
            ));
        }
        let exact = ExactState::decode(words, problem.mass.len(), problem.restoring.len())?;
        let height_radius = family.endpoint_height_radius.clone();
        let height = height_intervals(&observer_bounds(
            &problem.waves,
            &problem.restoring,
            &exact.height,
            &height_radius.pow(2),
        ))?;
        let velocity: Vec<_> = exact.velocity.iter().map(I::exact).collect();
        let curl_radius =
            &family.endpoint_velocity_radius * self.physical.curl_dual_upper(mass_factor);
        let curl = self.physical.curl(&velocity, &curl_radius);
        let carried = CertifiedEndpoint {
            words: words.clone(),
            energy_radius: family.endpoint_energy_radius.clone(),
            relative_mass_lower: prior.incoming_mass_lower.clone(),
        };
        let step = TailStep {
            clock,
            method,
            admission_words: family.admission_words,
            input_radius: prior.radius.clone(),
            outgoing_radius: carried.energy_radius.clone(),
            outgoing_mass_lower: carried.relative_mass_lower.clone(),
            ball_radius: family.ball_radius.clone(),
            contraction: family.contraction.clone(),
            height,
            curl,
        };
        Ok(Endpoint {
            carried,
            exact,
            step,
            height_radius,
            curl_radius,
        })
    }

    fn moving(
        &self,
        problem: &Problem,
        clock: Clock,
        carried: &CertifiedEndpoint,
    ) -> io::Result<Endpoint> {
        let source = &carried.words;
        let slab = self.slab;
        let prior = Posterior::new(slab, problem, carried)?;
        let incoming = StageForms::new(slab, problem, source)?;
        let mass_factor = factor_incoming(&incoming)?;
        let seed = [source.clone(), source.clone()];
        let (stages, _) = solve::candidate(slab, problem, source, &seed)?;
        let initial = ExactState::decode(source, problem.mass.len(), problem.restoring.len())?;
        let audited = AuditedStages::new(slab, problem, &initial, &stages)?;
        let (nominal, family) = certificate::certify(
            slab,
            problem,
            source,
            &incoming.mass,
            &audited,
            Some(&prior),
        )?;
        let family =
            family.ok_or_else(|| invalid("moving continuation is missing its source enclosure"))?;
        self.project(
            problem,
            clock,
            &prior,
            Projection {
                method: TailMethod::MovingNewton,
                words: &stages[1],
                family: &family,
                depth_lower: &nominal.depth_lower,
                mass_factor: &mass_factor,
            },
        )
    }

    fn frozen(
        &self,
        problem: &Problem,
        clock: Clock,
        carried: &CertifiedEndpoint,
        order: [usize; 2],
    ) -> io::Result<Endpoint> {
        let source = &carried.words;
        let slab = self.slab;
        let prior = Posterior::new(slab, problem, carried)?;
        // The later cells in the larger trial use the fixed-chart Newton
        // derivative. The smaller trial keeps the passive Picard proof.
        match order {
            [2, 1] => {
                let geometry = Geometry::new(&problem.waves, &source.height, slab.depth())?;
                let frozen = successor::solve(slab, &geometry, problem, source)?;
                let enclosure = frozen_source::certify(slab, problem, source, &prior, &frozen)?;
                self.project(
                    problem,
                    clock,
                    &prior,
                    Projection {
                        method: TailMethod::FrozenPicard,
                        words: &frozen.stages[1],
                        family: &enclosure.family,
                        depth_lower: &enclosure.depth_lower,
                        mass_factor: &frozen.mass_factor,
                    },
                )
            }
            [4, 3] => {
                let stages = solve::frozen_candidate(slab, problem, source)?;
                let audited = AuditedFrozenStages::new(slab, problem, source, &stages)?;
                let mass_factor = factor_incoming(&audited.forms)?;
                let (nominal, family) =
                    certificate::frozen::certify(slab, problem, &audited, &prior)?;
                self.project(
                    problem,
                    clock,
                    &prior,
                    Projection {
                        method: TailMethod::FrozenNewton,
                        words: &stages[1],
                        family: &family,
                        depth_lower: &nominal.depth_lower,
                        mass_factor: &mass_factor,
                    },
                )
            }
            _ => Err(invalid(
                "wet continuation requires the admitted 2/1 or 4/3 trial",
            )),
        }
    }

    fn delta(&self, problem: &Problem, left: &Endpoint, right: &Endpoint) -> io::Result<TailDelta> {
        let eta = difference(&left.exact.height, &right.exact.height);
        let velocity: Vec<_> = difference(&left.exact.velocity, &right.exact.velocity)
            .iter()
            .map(I::exact)
            .collect();
        let height = height_intervals(&observer_bounds(
            &problem.waves,
            &problem.restoring,
            &eta,
            &(&left.height_radius + &right.height_radius).pow(2),
        ))?;
        let curl = self
            .physical
            .curl(&velocity, &(&left.curl_radius + &right.curl_radius));
        Ok(TailDelta { height, curl })
    }
}

fn factor_incoming(forms: &StageForms) -> io::Result<Ldl> {
    Ldl::factor(&forms.mass)
        .ok_or_else(|| invalid("wet continuation incoming mass lacks positive pivots"))
}

pub(super) fn measure(
    slab: &Slab,
    physical: &Physical<'_>,
    b5: &Problem,
    order: [usize; 2],
    remaining: TailReceipts<'_, '_>,
    first: TailStart<'_, '_>,
) -> io::Result<TailReport> {
    let [(b6, clock6), (b7, clock7)] = remaining;
    let continuation = Continuation { slab, physical };
    let shared = continuation.project(b5, first.clock, first.prior, first.solution)?;

    let (six, _) = slab.problem(b6, b5.waves.clone())?;
    let moving6 = continuation.moving(&six, clock6, &shared.carried)?;
    let frozen6 = continuation.frozen(&six, clock6, &shared.carried, order)?;
    let (seven, _) = slab.problem(b7, b5.waves.clone())?;
    let moving7 = continuation.moving(&seven, clock7, &moving6.carried)?;
    let frozen7 = continuation.frozen(&seven, clock7, &frozen6.carried, order)?;
    let moving_minus_frozen = continuation.delta(&seven, &moving7, &frozen7)?;

    // The exact B7 receipt coefficients supply a separate reset control.
    let receipt =
        CertifiedEndpoint::exact_in_flat_metric(slab.receipt_state(b7.source(), b5.waves.len()));
    let reset_source = ExactState::decode(&receipt.words, seven.mass.len(), seven.restoring.len())?;
    let height_distance_square = moving6
        .exact
        .height
        .iter()
        .zip(&reset_source.height)
        .zip(&seven.restoring)
        .map(|((carried, reset), c)| c * (carried - reset).pow(2))
        .sum();
    let reset_separation = ResetSeparation {
        height_distance_square,
        carried_radius_square: moving6.carried.energy_radius.pow(2),
    };
    let reset = continuation.moving(&seven, clock7, &receipt)?;
    let moving_minus_reset = continuation.delta(&seven, &moving7, &reset)?;
    Ok(TailReport {
        shared: shared.step,
        moving: [moving6.step, moving7.step],
        frozen: [frozen6.step, frozen7.step],
        reset: reset.step,
        reset_separation,
        moving_minus_frozen,
        moving_minus_reset,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reset_separation_requires_a_strict_height_gap() {
        let witness = ResetSeparation {
            height_distance_square: Q::ZERO,
            carried_radius_square: Q::ZERO,
        };
        assert!(!witness.is_separated());
        let witness = ResetSeparation {
            height_distance_square: Q::ONE,
            carried_radius_square: Q::ONE,
        };
        assert!(!witness.is_separated());
        let witness = ResetSeparation {
            height_distance_square: Q::ONE + Q::new(1.into(), (1_u64 << 60).into()),
            carried_radius_square: Q::ONE,
        };
        assert!(witness.is_separated());
    }
}
