//! Deterministic reference baseline policies across all five `mhd::rlvr` task families.
//!
//! Provides both a passive floor (`ZeroControl`) and an observation-driven closed-loop
//! reference (`HeuristicClosedLoop`) for calibrating RLVR pass rates, credit budgets,
//! and reward shaping.

use crate::hall_ct::certify::wave::WaveGraph;

use super::{
    Action, CoilDrive, Difficulty, MAX_BRANCH_SLABS, Observation, RlvrEnv, SolverProposal, TaskGoal,
};

/// Built-in deterministic reference policy for benchmarking and sanity checking RLVR tasks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BaselinePolicy {
    /// Passive minimal-effort baseline (small Picard steps, zero coil drives, 1 branch slab,
    /// flat midpoint material guess, zero imposed magnetic induction).
    ZeroControl,
    /// Observation-driven deterministic closed-loop heuristic covering all five task families
    /// across `Easy`, `Medium`, and `Hard` difficulty tiers.
    HeuristicClosedLoop,
}

impl BaselinePolicy {
    /// Select the next deterministic [`Action`] given the live environment metadata and observation.
    pub fn act(self, env: &RlvrEnv, obs: &Observation) -> Action {
        match self {
            Self::ZeroControl => act_zero_control(env, obs),
            Self::HeuristicClosedLoop => act_heuristic(env, obs),
        }
    }
}

fn act_zero_control(env: &RlvrEnv, obs: &Observation) -> Action {
    match &env.task().goal {
        TaskGoal::AdaptiveWhistler { max_timestep, .. } => Action::AdaptiveStep {
            timestep: (*max_timestep * 0.25).max(1e-6).min(*max_timestep),
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        },
        TaskGoal::ResistiveControl {
            horizon_time,
            max_timestep,
            ..
        } => {
            let timestep =
                clamp_to_remaining(*max_timestep, *max_timestep, *horizon_time, obs.time);
            Action::DrivenStep {
                timestep,
                solver: SolverProposal::Picard,
                relaxation: 1.0,
                drives: Vec::new(),
            }
        }
        TaskGoal::BranchWitnessSynthesis { .. } => Action::BranchWitness {
            slabs: 1,
            attach_point: true,
        },
        TaskGoal::MaterialWaveDesign {
            target_reciprocal,
            hall_coeff_bounds,
            timestep_bounds,
            ..
        } => {
            let mid_k = f64::midpoint(hall_coeff_bounds[0], hall_coeff_bounds[1]);
            let dt = (0.015625_f64).clamp(timestep_bounds[0], timestep_bounds[1]);
            Action::MaterialProfile {
                hall_coefficients: vec![mid_k; target_reciprocal.len()],
                timestep: dt,
            }
        }
        TaskGoal::StokesShearControl {
            horizon_time,
            max_timestep,
            ..
        } => {
            let timestep =
                clamp_to_remaining(*max_timestep * 0.5, *max_timestep, *horizon_time, obs.time);
            Action::StokesStep {
                timestep,
                induction: [0.0; 3],
                anderson_depth: 0,
            }
        }
    }
}

fn clamp_to_remaining(
    desired: f64,
    max_timestep: f64,
    horizon_time: f64,
    current_time: f64,
) -> f64 {
    let rem = horizon_time - current_time;
    let clamped = desired.min(max_timestep);
    if rem > 0.0 {
        clamped.min(rem).max(f64::from_bits(1))
    } else {
        clamped.max(f64::from_bits(1))
    }
}

fn act_heuristic(env: &RlvrEnv, obs: &Observation) -> Action {
    let refused = env.steps_refused;
    let backoff = 0.5_f64.powi(i32::try_from(refused.min(6)).unwrap_or(6));
    let diff = env.task().difficulty;

    match &env.task().goal {
        TaskGoal::AdaptiveWhistler {
            horizon_time,
            max_timestep,
            background_k,
            ..
        } => {
            let base_dt = match diff {
                Difficulty::Easy => 0.01,
                Difficulty::Medium | Difficulty::Hard => 0.005,
            };
            let timestep =
                clamp_to_remaining(base_dt * backoff, *max_timestep, *horizon_time, obs.time);
            Action::AdaptiveStep {
                timestep,
                solver: SolverProposal::NewtonBackground {
                    krylov_dim: 4,
                    background_k: *background_k,
                },
                relaxation: 1.0,
            }
        }
        TaskGoal::ResistiveControl {
            horizon_time,
            target_energy_lo,
            max_emf_amplitude,
            max_timestep,
            max_current_density_limit,
            ..
        } => {
            let diag = obs.hall_diagnostics();
            let energy = diag.map_or(0.0, |d| d.fluctuation_energy);
            let cur_j = diag.map_or(0.0, |d| d.max_current_density);
            let timestep = clamp_to_remaining(
                *max_timestep * 0.8 * backoff,
                *max_timestep,
                *horizon_time,
                obs.time,
            );

            let drives = if energy < *target_energy_lo && *max_emf_amplitude > 0.0 {
                let deficit_frac =
                    ((*target_energy_lo - energy) / target_energy_lo.max(1e-9)).clamp(0.0, 1.0);
                let safety_scale = if *max_current_density_limit > 0.0
                    && cur_j > 0.7 * *max_current_density_limit
                {
                    0.5
                } else {
                    1.0
                };
                let amp =
                    (*max_emf_amplitude * (0.75 + 0.20 * deficit_frac) * safety_scale * backoff)
                        .min(*max_emf_amplitude);
                vec![
                    CoilDrive {
                        axis: 1,
                        wavevector: [1, 0, 0],
                        amplitude: amp,
                        phase_rad: 0.0,
                    },
                    CoilDrive {
                        axis: 2,
                        wavevector: [0, 1, 0],
                        amplitude: amp,
                        phase_rad: 0.5,
                    },
                ]
            } else {
                Vec::new()
            };
            Action::DrivenStep {
                timestep,
                solver: SolverProposal::Anderson { depth: 4 },
                relaxation: 1.0,
                drives,
            }
        }
        TaskGoal::BranchWitnessSynthesis { .. } => {
            let base = match diff {
                Difficulty::Easy => 4u32,
                Difficulty::Medium => 8u32,
                Difficulty::Hard => 16u32,
            };
            let shift = u32::try_from(refused.min(5)).unwrap_or(5);
            let slabs = base
                .saturating_mul(1u32 << shift)
                .clamp(1, MAX_BRANCH_SLABS);
            Action::BranchWitness {
                slabs,
                attach_point: true,
            }
        }
        TaskGoal::MaterialWaveDesign {
            target_reciprocal,
            reference,
            hall_coeff_bounds,
            timestep_bounds,
            ..
        } => {
            let n = target_reciprocal.len();
            let hall_coefficients: Vec<f64> = (0..n)
                .map(|i| {
                    let raw_k = match reference.graph {
                        WaveGraph::Raw => {
                            let l = target_reciprocal[(i + n - 1) % n];
                            let r = target_reciprocal[i];
                            2.0 / f64::from(l + r)
                        }
                        WaveGraph::Corrected => {
                            let r_m1 = target_reciprocal[(i + n - 1) % n];
                            let r_0 = target_reciprocal[i];
                            let r_p1 = target_reciprocal[(i + 1) % n];
                            let r_p2 = target_reciprocal[(i + 2) % n];
                            8.0 / f64::from(r_m1 + 3 * r_0 + 3 * r_p1 + r_p2)
                        }
                    };
                    raw_k.clamp(hall_coeff_bounds[0], hall_coeff_bounds[1])
                })
                .collect();
            let timestep = (0.015625_f64 * backoff).clamp(timestep_bounds[0], timestep_bounds[1]);
            Action::MaterialProfile {
                hall_coefficients,
                timestep,
            }
        }
        TaskGoal::StokesShearControl {
            horizon_time,
            target_kinetic_hi,
            min_ohmic_heat,
            max_induction_tesla,
            max_timestep,
            ..
        } => {
            let base_dt = match diff {
                Difficulty::Easy => 0.15,
                Difficulty::Medium => 0.12,
                Difficulty::Hard => 0.10,
            };
            let timestep =
                clamp_to_remaining(base_dt * backoff, *max_timestep, *horizon_time, obs.time);

            let (ke, ohmic) = obs
                .stokes()
                .map_or((0.0, 0.0), |s| (s.kinetic_energy, s.cumulative_ohmic_heat));
            // Scale induction down smoothly if we are already close to the kinetic band and Ohmic goal.
            let need_strong = ke > *target_kinetic_hi || ohmic < *min_ohmic_heat;
            let gain = if need_strong { 1.0 } else { 0.4 } * backoff.sqrt();
            let clamp_b = |v: f64| (v * gain).clamp(-*max_induction_tesla, *max_induction_tesla);
            let (induction, anderson_depth) = match diff {
                Difficulty::Easy => ([0.0, clamp_b(1.0), 0.0], 2),
                Difficulty::Medium => ([0.0, clamp_b(0.7), clamp_b(0.7)], 4),
                Difficulty::Hard => ([clamp_b(0.55), clamp_b(0.55), clamp_b(0.55)], 4),
            };
            Action::StokesStep {
                timestep,
                induction,
                anderson_depth,
            }
        }
    }
}
