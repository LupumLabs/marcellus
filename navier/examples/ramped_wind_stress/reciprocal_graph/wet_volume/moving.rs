//! The stage-dependent wet Radau advance from the stored nonlinear B4 endpoint.

use super::{
    Clock, ExactState, HeightIntervals, I, Physical, Problem, convection::CertifiedEndpoint,
    height_intervals, invalid, observer_bounds, successor::SolvedChart,
};
use crate::{
    moving_graph_kinematics::spectrum::Spectrum,
    reciprocal_graph::{State, assembly::Slab},
};
use navier::free_surface::response::Receipt;
use num_rational::BigRational as Q;
use std::io;

#[path = "moving/certificate.rs"]
mod certificate;
#[path = "moving/equations.rs"]
mod equations;
#[path = "moving/frozen_source.rs"]
mod frozen_source;
#[path = "moving/solve.rs"]
mod solve;
#[path = "moving/source.rs"]
pub(super) mod source;
#[path = "moving/tail.rs"]
mod tail;

use certificate::Certificate;
use equations::AuditedStages;

type TailReceipts<'a, 'operator> = [(&'a Receipt<'operator>, Clock); 2];

pub(super) enum Initial<'a, 'operator> {
    Stored(&'a State),
    Certified(&'a CertifiedEndpoint),
    Continuing(&'a CertifiedEndpoint, TailReceipts<'a, 'operator>),
}

pub(super) struct Residual {
    pub(super) combined: I,
    /// Momentum and kinematic norms, each multiplied by sqrt(b_j).
    pub(super) stages: [[I; 2]; 2],
}

pub(super) struct EndpointDelta {
    pub(super) height: HeightIntervals,
    pub(super) speed: I,
    pub(super) curl: I,
}

pub(super) struct Report {
    pub(super) arm: &'static str,
    pub(super) order: [usize; 2],
    pub(super) clock: Clock,
    pub(super) velocity_rows: usize,
    pub(super) height_pairs: usize,
    pub(super) iterations: usize,
    pub(super) moving_residual: Residual,
    pub(super) frozen_on_moving_residual: Residual,
    pub(super) stage_displacement_upper: [Q; 2],
    pub(super) certificate: Certificate,
    pub(super) endpoint_height: HeightIntervals,
    pub(super) endpoint_delta: EndpointDelta,
    pub(super) family: Option<Box<FamilyReport>>,
    pub(super) tail: Option<Box<TailReport>>,
}

pub(super) struct TailReport {
    pub(super) shared: TailStep,
    pub(super) moving: [TailStep; 2],
    pub(super) frozen: [TailStep; 2],
    pub(super) reset: TailStep,
    pub(super) reset_separation: ResetSeparation,
    pub(super) moving_minus_frozen: TailDelta,
    pub(super) moving_minus_reset: TailDelta,
}

pub(super) struct ResetSeparation {
    pub(super) height_distance_square: Q,
    pub(super) carried_radius_square: Q,
}

impl ResetSeparation {
    pub(super) fn is_separated(&self) -> bool {
        // The height projection cannot exceed the joint carried radius.
        self.height_distance_square > self.carried_radius_square
    }
}

pub(super) struct TailStep {
    pub(super) clock: Clock,
    pub(super) method: TailMethod,
    pub(super) admission_words: [u64; 3],
    pub(super) input_radius: Q,
    pub(super) outgoing_radius: Q,
    pub(super) outgoing_mass_lower: Q,
    pub(super) ball_radius: Q,
    pub(super) contraction: Q,
    pub(super) height: HeightIntervals,
    pub(super) curl: I,
}

#[derive(Clone, Copy)]
pub(super) enum TailMethod {
    MovingNewton,
    FrozenPicard,
    FrozenNewton,
}

pub(super) struct TailDelta {
    pub(super) height: HeightIntervals,
    pub(super) curl: I,
}

pub(super) struct FamilyReport {
    pub(super) source_radius: Q,
    pub(super) height_displacement: Q,
    pub(super) depth_lower: Q,
    pub(super) mass_change: Q,
    pub(super) moving: source::Family,
    pub(super) frozen: frozen_source::Certificate,
    pub(super) moving_height: HeightIntervals,
    pub(super) frozen_height: HeightIntervals,
    pub(super) delta: EndpointDelta,
    pub(super) source_domain_speed: I,
}

fn difference(left: &[Q], right: &[Q]) -> Vec<Q> {
    left.iter().zip(right).map(|(a, b)| a - b).collect()
}

pub(super) fn measure(
    arm: &'static str,
    order: [usize; 2],
    clock: Clock,
    slab: &Slab,
    problem: &Problem,
    initial: Initial<'_, '_>,
    frozen: &SolvedChart,
) -> io::Result<Report> {
    let (source, prior, remaining) = match initial {
        Initial::Stored(words) => (words, None, None),
        Initial::Certified(prior) => (&prior.words, Some(prior), None),
        Initial::Continuing(prior, remaining) => (&prior.words, Some(prior), Some(remaining)),
    };
    let posterior = prior
        .map(|prior| source::Posterior::new(slab, problem, prior))
        .transpose()?;
    let initial = ExactState::decode(source, problem.mass.len(), problem.restoring.len())?;
    let (stages, iterations) = solve::candidate(slab, problem, source, &frozen.stages)?;
    let moving = AuditedStages::new(slab, problem, &initial, &stages)?;
    let moving_residual = moving.norm(problem, &frozen.mass_factor);
    let (certificate, moving_family) = certificate::certify(
        slab,
        problem,
        source,
        &frozen.mass,
        &moving,
        posterior.as_ref(),
    )?;
    let stage_displacement_upper = moving.states.each_ref().map(|stage| {
        let words = difference(&stage.height, &initial.height);
        Spectrum::from_wave_phases(&problem.waves, words.as_chunks::<2>().0).sup_upper()
    });
    let [_, endpoint] = moving.states;
    let frozen_on_moving_residual = AuditedStages::new(slab, problem, &initial, &frozen.stages)?
        .norm(problem, &frozen.mass_factor);
    let observe_height = |height, radius: &Q| {
        height_intervals(&observer_bounds(
            &problem.waves,
            &problem.restoring,
            height,
            &radius.pow(2),
        ))
    };
    let endpoint_height = observe_height(&endpoint.height, &certificate.endpoint_height_radius)?;
    let physical = Physical::new(slab, &frozen.mass, &frozen.strain)?;
    let velocity: Vec<_> = difference(&endpoint.velocity, &frozen.state.velocity)
        .iter()
        .map(I::exact)
        .collect();
    let velocity_radius = &certificate.endpoint_velocity_radius + frozen.endpoint_radius();
    let height_radius = &certificate.endpoint_height_radius + frozen.endpoint_radius();
    let height_delta = difference(&endpoint.height, &frozen.state.height);
    let curl_gain = physical.curl_dual_upper(&frozen.mass_factor);
    let observe_delta = |height_radius: &Q, velocity_radius: &Q| {
        Ok::<_, io::Error>(EndpointDelta {
            height: observe_height(&height_delta, height_radius)?,
            speed: physical.speed(&velocity, velocity_radius),
            curl: physical.curl(&velocity, &(velocity_radius * &curl_gain)),
        })
    };
    let endpoint_delta = observe_delta(&height_radius, &velocity_radius)?;
    let (family, tail) = match (posterior, moving_family) {
        (None, None) => (None, None),
        (Some(prior), Some(moving_family)) => {
            let frozen_family = frozen_source::certify(slab, problem, source, &prior, frozen)?;
            let moving_height_radius =
                &certificate.endpoint_height_radius + &moving_family.endpoint_height_shift;
            let frozen_height_radius =
                frozen.endpoint_radius() + &frozen_family.family.endpoint_height_shift;
            let delta = observe_delta(
                &(&moving_height_radius + &frozen_height_radius),
                &(velocity_radius
                    + &moving_family.endpoint_velocity_shift
                    + &frozen_family.family.endpoint_velocity_shift),
            )?;
            // Every allowed source has zero mean elevation. The mass per
            // projected area used to normalize the two speed norms agrees.
            let mass_change = &prior.incoming_mass_relative_change;
            let metric_factors =
                I::bounds(&(Q::ONE - mass_change), &(Q::ONE + mass_change)).sqrt_nonnegative();
            let source_domain_speed = delta.speed.multiply(&metric_factors);
            let tail = remaining
                .map(|remaining| {
                    tail::measure(
                        slab,
                        &physical,
                        problem,
                        order,
                        remaining,
                        tail::TailStart {
                            clock,
                            prior: &prior,
                            solution: tail::Projection {
                                method: TailMethod::MovingNewton,
                                words: &stages[1],
                                family: &moving_family,
                                depth_lower: &certificate.depth_lower,
                                mass_factor: &frozen.mass_factor,
                            },
                        },
                    )
                })
                .transpose()?
                .map(Box::new);
            let family = FamilyReport {
                source_radius: prior.radius,
                height_displacement: prior.height_displacement,
                depth_lower: prior.depth_lower,
                mass_change: prior.incoming_mass_relative_change,
                moving: moving_family,
                frozen: frozen_family,
                moving_height: observe_height(&endpoint.height, &moving_height_radius)?,
                frozen_height: observe_height(&frozen.state.height, &frozen_height_radius)?,
                delta,
                source_domain_speed,
            };
            (Some(Box::new(family)), tail)
        }
        _ => return Err(invalid("moving source and family certificate disagree")),
    };
    Ok(Report {
        arm,
        order,
        clock,
        velocity_rows: problem.mass.len(),
        height_pairs: problem.waves.len(),
        iterations,
        moving_residual,
        frozen_on_moving_residual,
        stage_displacement_upper,
        certificate,
        endpoint_height,
        endpoint_delta,
        family,
        tail,
    })
}
