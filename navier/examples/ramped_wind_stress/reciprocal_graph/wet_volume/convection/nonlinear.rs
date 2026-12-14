//! Local fixed point of the two wet Radau stages under the frozen graph.

use super::super::{invalid, kinetic_surface, readout::Physical};
use super::{
    ExactState, FrozenConvection, HeightIntervals, I, Replay, StageLoads, State,
    bounds::{Bounds, CandidateError, RootPower},
    convection_residual_square, paired_heights, solve_with_convection_words, state_rows,
    velocity_change,
};
use num_rational::BigRational as Q;
use std::io;

const MAX_PICARD_SOLVES: usize = 8;

pub(in super::super) struct Nonlinear {
    pub(in super::super) iterations: usize,
    pub(in super::super) first_residual_square: I,
    pub(in super::super) first_defect_upper: Q,
    pub(in super::super) ball_radius: Q,
    pub(in super::super) contraction_upper: Q,
    pub(in super::super) ball_words: [u64; 3],
    pub(in super::super) membership_square_upper: Q,
    pub(in super::super) residual_square: I,
    pub(in super::super) energy_radius: Q,
    pub(in super::super) endpoint: CertifiedEndpoint,
    pub(in super::super) box_top: Q,
    pub(in super::super) gradient_upper: Q,
    pub(in super::super) point_evaluation_upper: Q,
    pub(in super::super) bilinear_upper: Q,
    pub(in super::super) omitted_normal_gain_upper: Q,
    pub(in super::super) stages: [NonlinearStage; 2],
    pub(in super::super) paired: [PairedEndpoint; 2],
}

/// A local endpoint allowance in its certified mass and restoring metrics.
pub(in super::super) struct CertifiedEndpoint {
    pub(in super::super) words: State,
    pub(in super::super) energy_radius: Q,
    pub(in super::super) relative_mass_lower: Q,
}

impl CertifiedEndpoint {
    pub(in super::super) fn exact_in_flat_metric(words: State) -> Self {
        Self {
            words,
            energy_radius: Q::ZERO,
            relative_mass_lower: Q::ONE,
        }
    }
}

pub(in super::super) struct NonlinearStage {
    pub(in super::super) mass_radius: Q,
    pub(in super::super) center_speed_upper: Q,
    pub(in super::super) center_gradient_upper: Q,
    pub(in super::super) center_jacobian_upper: Q,
    pub(in super::super) projections: [RootPower; 2],
}

pub(in super::super) struct PairedEndpoint {
    pub(in super::super) heights: HeightIntervals,
    pub(in super::super) speed: I,
    pub(in super::super) curl: I,
}

struct Iterate {
    states: [ExactState; 2],
    endpoint_words: State,
    loads: StageLoads,
    membership_square_upper: Q,
    residual_square: I,
    local: CandidateError,
}

impl FrozenConvection<'_> {
    pub(in super::super) fn solve_nonlinear(
        &self,
        stages: &[ExactState; 2],
        baseline_energy_radius: &Q,
        replay: &Replay,
        flat_mass: &[Vec<Q>],
        physical: &Physical<'_>,
        curl_dual: &Q,
    ) -> io::Result<Nonlinear> {
        let slab = self.weak.slab;
        let problem = self.prepared.problem;
        let bounds = Bounds::new(slab, self.geometry, flat_mass, self.audit, &problem.waves)?;
        let center = &replay.corrected_stages;
        let ball = bounds.ball(center, &replay.nonlinear_residual_square)?;
        let iterate = |previous_loads: &[Vec<I>; 2]| -> io::Result<Iterate> {
            let words = solve_with_convection_words(self.prepared, self.source, previous_loads)?;
            let [first, second] = words.each_ref().map(|state| {
                ExactState::decode(state, problem.mass.len(), problem.restoring.len())
            });
            let states = [first?, second?];
            let [_, endpoint_words] = words;
            let membership_square_upper = bounds.distance_square_upper(center, &states)?;
            let loads = self.weak.stage_loads(&states, &self.root_two)?;
            let residual_square = convection_residual_square(
                self.audit,
                &self.source_rows,
                &states.each_ref().map(state_rows),
                &loads.bounds,
            );
            let local = ball.candidate_error_upper(&membership_square_upper, &residual_square)?;
            Ok(Iterate {
                states,
                endpoint_words,
                loads,
                membership_square_upper,
                residual_square,
                local,
            })
        };

        // The first replay's own loads drive the first new solve. Subsequent solves
        // change only those two loads, using the same passive factors and incoming state.
        let mut candidate = iterate(&replay.corrected_loads)?;
        let mut iterations = 1;
        while iterations < MAX_PICARD_SOLVES && !candidate.residual_square.is_zero() {
            let next = iterate(&candidate.loads.bounds)?;
            iterations += 1;
            // At the binary64 floor a further solve can leave the audited defect
            // unchanged or increase it. Keep the tighter certified candidate.
            if next.residual_square.upper() >= candidate.residual_square.upper() {
                break;
            }
            candidate = next;
        }

        let surface = |state: &ExactState| {
            kinetic_surface::measure(
                slab,
                self.geometry,
                &problem.waves,
                self.prepared.trace,
                &state.velocity,
            )
        };
        let surfaces = [
            surface(&candidate.states[0])?,
            surface(&candidate.states[1])?,
        ];
        if surfaces
            .iter()
            .zip(&candidate.loads.power)
            .any(|(surface, convection)| &surface.normal_flux != convection)
        {
            return Err(invalid(
                "nonlinear candidate convective power disagrees with the physical normal flux",
            ));
        }
        let projections = bounds.root_power(&ball, &candidate.local, &surfaces)?;
        let stage_radii = ball.stage_error_upper(&candidate.local.weighted_error_upper);
        let endpoint_energy_radius = stage_radii[1].clone();
        let endpoint = &candidate.states[1];
        let compare = |comparison: &ExactState, comparison_radius: &Q| {
            let radius = &endpoint_energy_radius + comparison_radius;
            let velocity_delta = velocity_change(endpoint, comparison);
            Ok::<_, io::Error>(PairedEndpoint {
                heights: paired_heights(problem, endpoint, comparison, &radius)?,
                speed: physical.speed(&velocity_delta, &radius),
                curl: physical.curl(&velocity_delta, &(&radius * curl_dual)),
            })
        };
        let paired = [
            compare(&stages[1], baseline_energy_radius)?,
            compare(&center[1], &replay.endpoint_energy_radius_upper)?,
        ];
        let [first, second] = projections;
        let stage = |j: usize, projections| NonlinearStage {
            mass_radius: stage_radii[j].clone(),
            center_speed_upper: ball.center_speed_upper[j].clone(),
            center_gradient_upper: ball.center_gradient_upper[j].clone(),
            center_jacobian_upper: ball.center_jacobian_upper[j].clone(),
            projections,
        };
        let omitted_normal_gain_upper = bounds.omitted_normal_gain_upper()?.clone();
        Ok(Nonlinear {
            iterations,
            first_residual_square: replay.nonlinear_residual_square.clone(),
            first_defect_upper: ball.beta,
            ball_radius: ball.radius,
            contraction_upper: ball.contraction,
            ball_words: candidate.local.ball_words,
            membership_square_upper: candidate.membership_square_upper,
            residual_square: candidate.residual_square,
            energy_radius: candidate.local.weighted_error_upper,
            endpoint: CertifiedEndpoint {
                words: candidate.endpoint_words,
                energy_radius: endpoint_energy_radius,
                relative_mass_lower: bounds.relative_mass_lower,
            },
            box_top: bounds.box_top,
            gradient_upper: bounds.gradient_upper,
            point_evaluation_upper: bounds.point_evaluation_upper,
            bilinear_upper: bounds.bilinear_upper,
            omitted_normal_gain_upper,
            stages: [stage(0, first), stage(1, second)],
            paired,
        })
    }
}
