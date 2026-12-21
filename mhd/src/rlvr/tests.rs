use proptest::prelude::*;

use super::{
    Action, CertificateRecord, CoilDrive, Difficulty, MAX_COIL_DRIVES, MAX_DESIGN_CELLS,
    MAX_VEC_ENVS, RefusalReason, RlvrEnv, RlvrError, SolverProposal, TaskGoal, TaskKind,
    TaskPhysics, TaskSpec, Transcript, VecEnv, VerdictKind, replay_and_verify,
};

#[test]
fn adaptive_whistler_certifies_and_catches_temporal_reward_hacking() {
    let mut env = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 42).unwrap();
    let obs0 = env.observation().unwrap();
    assert_eq!(obs0.step, 0);
    assert!(!obs0.hall_spectrum().unwrap().dominant_modes.is_empty());

    // Construct a deliberately tight temporal tolerance to verify anti-reward-hacking rollback.
    let mut tight_task = env.task().clone();
    if let TaskGoal::AdaptiveWhistler {
        ref mut max_step_temporal_error,
        ..
    } = tight_task.goal
    {
        *max_step_temporal_error = 1e-12;
    }
    let mut tight_env = RlvrEnv::new(tight_task).unwrap();
    let refused = tight_env
        .step(Action::AdaptiveStep {
            timestep: 0.04,
            solver: SolverProposal::Newton { krylov_dim: 4 },
            relaxation: 1.0,
        })
        .unwrap();
    assert_eq!(refused.verdict, VerdictKind::Refuted);
    assert!(matches!(
        refused.refusal,
        Some(RefusalReason::TemporalToleranceExceeded { .. })
    ));
    assert_eq!(refused.observation.step, 0);
    assert_eq!(refused.observation.time, 0.0);
    assert!(refused.objective.work_credits > 0);
    assert!(!tight_env.verdict().verified);

    // Run standard Easy episode to certified completion using Anderson and NewtonBackground.
    let mut step_idx = 0usize;
    loop {
        let solver = if step_idx.is_multiple_of(2) {
            SolverProposal::Anderson { depth: 4 }
        } else {
            SolverProposal::NewtonBackground {
                krylov_dim: 4,
                background_k: 0.25,
            }
        };
        let outcome = env
            .step(Action::AdaptiveStep {
                timestep: 0.01,
                solver,
                relaxation: 1.0,
            })
            .unwrap();
        assert!(outcome.is_certified(), "unexpected outcome: {outcome:?}");
        assert!(matches!(
            outcome.gates.certificate,
            Some(CertificateRecord::PureHallTemporalAndFrozen { .. })
        ));
        step_idx += 1;
        if outcome.done {
            break;
        }
    }
    let verdict = env.verdict();
    assert!(verdict.verified);
    assert_eq!(verdict.verdict, VerdictKind::Certified);
    assert_eq!(verdict.steps_refused, 0);

    // Hermetic transcript encode -> decode -> replay matches bit-for-bit.
    let transcript = env.transcript().unwrap();
    let bytes = transcript.encode_bytes().unwrap();
    let decoded = Transcript::decode_bytes(&bytes).unwrap();
    assert_eq!(decoded, transcript);
    assert_eq!(replay_and_verify(&decoded).unwrap(), verdict);

    // In-place reset reproduces the exact same trajectory and digest.
    let obs_reset = env.reset().unwrap();
    assert_eq!(obs_reset, obs0);
    for action in &transcript.actions {
        let _ = env.step(action.clone()).unwrap();
    }
    assert_eq!(env.verdict(), verdict);
}

#[test]
fn adaptive_whistler_medium_inclusion_benefits_from_newton_background() {
    let base = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Medium, 11).unwrap();
    let bg_k = match base.task().goal {
        TaskGoal::AdaptiveWhistler { background_k, .. } => background_k,
        _ => unreachable!(),
    };
    let mut env = base.fork().unwrap();
    loop {
        let outcome = env
            .step(Action::AdaptiveStep {
                timestep: 0.005,
                solver: SolverProposal::NewtonBackground {
                    krylov_dim: 4,
                    background_k: bg_k,
                },
                relaxation: 1.0,
            })
            .unwrap();
        assert!(
            outcome.is_certified(),
            "unexpected refusal: {:?}",
            outcome.refusal
        );
        if outcome.done {
            break;
        }
    }
    assert!(env.verdict().verified);
}

#[test]
fn resistive_control_certifies_damping_and_energizing_and_enforces_safety_rollback() {
    // Even seed = damping target (zero external EMF lets resistivity damp fluctuation energy).
    let mut damp_env = RlvrEnv::from_seed(TaskKind::ResistiveControl, Difficulty::Easy, 2).unwrap();
    loop {
        let outcome = damp_env
            .step(Action::DrivenStep {
                timestep: 0.05,
                solver: SolverProposal::Picard,
                relaxation: 1.0,
                drives: Vec::new(),
            })
            .unwrap();
        assert!(outcome.is_certified(), "refusal: {:?}", outcome.refusal);
        assert!(matches!(
            outcome.gates.certificate,
            Some(CertificateRecord::ResistiveCoercivity { .. })
        ));
        if outcome.done {
            break;
        }
    }
    assert!(damp_env.verdict().verified);

    // Odd seed = energizing target (bounded sinusoidal coil drives inject magnetic energy).
    let mut drive_env =
        RlvrEnv::from_seed(TaskKind::ResistiveControl, Difficulty::Easy, 3).unwrap();
    let drives = vec![
        CoilDrive {
            axis: 1,
            wavevector: [1, 0, 0],
            amplitude: 0.2,
            phase_rad: 0.0,
        },
        CoilDrive {
            axis: 2,
            wavevector: [0, 1, 0],
            amplitude: 0.2,
            phase_rad: 0.5,
        },
    ];
    loop {
        let outcome = drive_env
            .step(Action::DrivenStep {
                timestep: 0.04,
                solver: SolverProposal::Anderson { depth: 4 },
                relaxation: 1.0,
                drives: drives.clone(),
            })
            .unwrap();
        assert!(outcome.is_certified(), "refusal: {:?}", outcome.refusal);
        if outcome.done {
            break;
        }
    }
    let verdict = drive_env.verdict();
    assert!(verdict.verified);
    let bytes = drive_env.transcript().unwrap().encode_bytes().unwrap();
    let decoded = Transcript::decode_bytes(&bytes).unwrap();
    assert_eq!(replay_and_verify(&decoded).unwrap(), verdict);

    // Safety envelope violation rolls back state transactionally.
    let mut tight_safety = drive_env.task().clone();
    if let TaskGoal::ResistiveControl {
        ref mut max_current_density_limit,
        ..
    } = tight_safety.goal
    {
        *max_current_density_limit = 1e-9;
    }
    let mut safe_env = RlvrEnv::new(tight_safety).unwrap();
    let refused = safe_env
        .step(Action::DrivenStep {
            timestep: 0.02,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
            drives,
        })
        .unwrap();
    assert_eq!(refused.verdict, VerdictKind::Refuted);
    assert!(matches!(
        refused.refusal,
        Some(RefusalReason::SafetyLimitExceeded { .. })
    ));
    assert_eq!(refused.observation.step, 0);
    assert_eq!(refused.observation.time, 0.0);
    assert!(refused.objective.work_credits > 0);
}

#[test]
fn branch_witness_synthesis_certifies_and_supports_reset_fork_and_replay() {
    let mut env =
        RlvrEnv::from_seed(TaskKind::BranchWitnessSynthesis, Difficulty::Easy, 5).unwrap();
    let mut forked = env.fork().unwrap();

    let outcome = env
        .step(Action::BranchWitness {
            slabs: 4,
            attach_point: true,
        })
        .unwrap();
    assert!(outcome.is_certified(), "refusal: {:?}", outcome.refusal);
    assert!(outcome.done);
    assert!(matches!(
        outcome.gates.certificate,
        Some(CertificateRecord::BranchWitness {
            slabs: 4,
            point_attached: true,
            ..
        })
    ));
    let verdict = env.verdict();
    assert!(verdict.verified);

    // Forked sibling independently passes and matches verdict/digest.
    let fork_outcome = forked
        .step(Action::BranchWitness {
            slabs: 4,
            attach_point: true,
        })
        .unwrap();
    assert!(fork_outcome.is_certified());
    assert_eq!(forked.verdict(), verdict);

    // Reset and replay match bit-for-bit.
    env.reset().unwrap();
    let after_reset = env
        .step(Action::BranchWitness {
            slabs: 4,
            attach_point: true,
        })
        .unwrap();
    assert!(after_reset.is_certified());
    assert_eq!(env.verdict(), verdict);

    let transcript = env.transcript().unwrap();
    let bytes = transcript.encode_bytes().unwrap();
    let decoded = Transcript::decode_bytes(&bytes).unwrap();
    assert_eq!(replay_and_verify(&decoded).unwrap(), verdict);

    // Observation failure after successful branch certification must roll back budget without recording action.
    let cap = crate::hall_ct::HallCtGridLimits { max_sites: 8 };
    let mut ov_branch_task =
        TaskSpec::generate(TaskKind::BranchWitnessSynthesis, Difficulty::Easy, 5).unwrap();
    if let TaskPhysics::HallCt {
        ref mut model_spec,
        ref mut initial_flux,
        ..
    } = ov_branch_task.physics
    {
        *model_spec =
            crate::hall_ct::HallCtSpec::uniform([2, 2, 2], [1e-100; 3], 0.0, 0.0, cap).unwrap();
        *initial_flux = vec![[1.0, 0.0, 0.0]; 8];
    }
    let mut ov_branch_env = RlvrEnv::new(ov_branch_task).unwrap();
    let before_credits = ov_branch_env.verdict().total_work_credits;
    let obs_err = ov_branch_env.step(Action::BranchWitness {
        slabs: 1,
        attach_point: false,
    });
    assert!(matches!(
        obs_err,
        Err(RlvrError::HallCt(crate::hall_ct::HallCtError::NonFinite(_)))
    ));
    let after_verdict = ov_branch_env.verdict();
    assert_eq!(after_verdict.total_work_credits, before_credits);
    assert_eq!(after_verdict.steps_attempted, 0);
    assert_eq!(after_verdict.steps_accepted, 0);
    assert!(!after_verdict.verified);
}

#[test]
fn material_wave_design_distinguishes_harmonic_profile_from_mismatched_guess() {
    let mut env = RlvrEnv::from_seed(TaskKind::MaterialWaveDesign, Difficulty::Easy, 9).unwrap();
    let rho = match &env.task().goal {
        TaskGoal::MaterialWaveDesign {
            target_reciprocal, ..
        } => target_reciprocal.clone(),
        _ => unreachable!(),
    };
    let n = rho.len();

    // First submit a deliberately mismatched flat profile when rho is non-constant, or valid harmonic profile.
    let harmonic: Vec<f64> = (0..n)
        .map(|i| 2.0 / f64::from(rho[(i + n - 1) % n] + rho[i]))
        .collect();

    // Out-of-bounds coefficient is rejected cleanly as InvalidAction with zero work credits.
    let bad = env
        .step(Action::MaterialProfile {
            hall_coefficients: vec![10.0; n],
            timestep: 0.015625,
        })
        .unwrap();
    assert_eq!(bad.verdict, VerdictKind::InvalidAction);
    assert_eq!(bad.objective.work_credits, 0);
    assert!(!bad.done);

    // In-range mismatched flat profile fails WaveRun accumulated defect gate.
    let mut flat_env =
        RlvrEnv::from_seed(TaskKind::MaterialWaveDesign, Difficulty::Medium, 3).unwrap();
    let flat_n = match &flat_env.task().goal {
        TaskGoal::MaterialWaveDesign {
            target_reciprocal, ..
        } => target_reciprocal.len(),
        _ => unreachable!(),
    };
    let mismatched = flat_env
        .step(Action::MaterialProfile {
            hall_coefficients: vec![0.25; flat_n],
            timestep: 0.015625,
        })
        .unwrap();
    assert_eq!(mismatched.verdict, VerdictKind::Refuted);
    assert!(matches!(
        mismatched.refusal,
        Some(RefusalReason::ErrorBoundExceeded { .. })
    ));
    assert!(!mismatched.done);

    // Corrected-graph tiers (Medium, Hard) require the 4-cell corrected resistance stencil
    // k_i = 8 / (rho[i-1] + 3*rho[i] + 3*rho[i+1] + rho[i+2]).
    for (diff, seed) in [(Difficulty::Medium, 3u64), (Difficulty::Hard, 7u64)] {
        let mut tier_env = RlvrEnv::from_seed(TaskKind::MaterialWaveDesign, diff, seed).unwrap();
        let tier_rho = match &tier_env.task().goal {
            TaskGoal::MaterialWaveDesign {
                target_reciprocal, ..
            } => target_reciprocal.clone(),
            _ => unreachable!(),
        };
        let tn = tier_rho.len();
        let tier_corrected: Vec<f64> = (0..tn)
            .map(|i| {
                let r_m1 = tier_rho[(i + tn - 1) % tn];
                let r_0 = tier_rho[i];
                let r_p1 = tier_rho[(i + 1) % tn];
                let r_p2 = tier_rho[(i + 2) % tn];
                8.0 / f64::from(r_m1 + 3 * r_0 + 3 * r_p1 + r_p2)
            })
            .collect();
        let tier_ok = tier_env
            .step(Action::MaterialProfile {
                hall_coefficients: tier_corrected,
                timestep: 0.015625,
            })
            .unwrap();
        assert!(
            tier_ok.is_certified(),
            "tier {diff:?} failed: {:?}",
            tier_ok.refusal
        );
        assert!(tier_env.verdict().verified);
    }

    // Harmonic mean profile passes WaveRun certification cleanly on the original Easy env.
    let ok = env
        .step(Action::MaterialProfile {
            hall_coefficients: harmonic,
            timestep: 0.015625,
        })
        .unwrap();
    assert!(ok.is_certified(), "refusal: {:?}", ok.refusal);
    assert!(ok.done);
    assert!(matches!(
        ok.gates.certificate,
        Some(CertificateRecord::MaterialWave { .. })
    ));

    let verdict = env.verdict();
    assert!(verdict.verified);
    assert_eq!(verdict.steps_attempted, 2);
    assert_eq!(verdict.steps_accepted, 1);
    assert_eq!(verdict.steps_refused, 1);

    // Transcript encodes both the refused invalid action and the certified winner and replays identically.
    let bytes = env.transcript().unwrap().encode_bytes().unwrap();
    let decoded = Transcript::decode_bytes(&bytes).unwrap();
    assert_eq!(replay_and_verify(&decoded).unwrap(), verdict);
}

#[test]
fn invalid_actions_and_cancellation_fail_closed_without_mutating_physics() {
    let mut env = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 1).unwrap();
    let obs0 = env.observation().unwrap();

    // Nonfinite timestep -> InvalidAction, zero credits spent, state unchanged.
    let nan_out = env
        .step(Action::AdaptiveStep {
            timestep: f64::NAN,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        })
        .unwrap();
    assert_eq!(nan_out.verdict, VerdictKind::InvalidAction);
    assert_eq!(nan_out.objective.work_credits, 0);
    assert_eq!(nan_out.observation.time, obs0.time);
    assert_eq!(nan_out.observation.step, obs0.step);
    // Transcript containing a NaN action refuses canonical encoding cleanly.
    assert!(matches!(
        env.transcript().unwrap().encode_bytes(),
        Err(RlvrError::InvalidTranscript(_))
    ));

    // Reset clears invalid history; wrong variant also returns InvalidAction.
    env.reset().unwrap();
    let wrong = env
        .step(Action::BranchWitness {
            slabs: 2,
            attach_point: false,
        })
        .unwrap();
    assert_eq!(wrong.verdict, VerdictKind::InvalidAction);
    assert_eq!(wrong.objective.work_credits, 0);

    // Cooperative cancellation terminates episode with zero extra credits and blocks transcript export.
    let cancel = env.cancel_token();
    cancel.cancel();
    let cancelled = env
        .step(Action::AdaptiveStep {
            timestep: 0.01,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        })
        .unwrap();
    assert_eq!(cancelled.verdict, VerdictKind::Cancelled);
    assert_eq!(cancelled.refusal, Some(RefusalReason::Cancelled));
    assert!(cancelled.done);
    assert_eq!(cancelled.objective.work_credits, 0);
    assert!(matches!(
        env.transcript(),
        Err(RlvrError::CancelledTranscript)
    ));
}

#[test]
fn material_wave_seed_14_form_norm_and_hat_consistency_are_enforced() {
    use super::task::piecewise_linear_form_norm_up;
    use crate::certs::hall::resistance::hat_moments;

    // Regression: Easy seed 14 produces unit reciprocals with quarter-turn samples of amplitude 0.25;
    // true derivative form norm is sqrt(0.5) ~= 0.70710678.
    let task14 = TaskSpec::generate(TaskKind::MaterialWaveDesign, Difficulty::Easy, 14).unwrap();
    let (rho, samples, ref_norm) = match &task14.goal {
        TaskGoal::MaterialWaveDesign {
            target_reciprocal,
            reference_samples,
            reference,
            ..
        } => (target_reciprocal, reference_samples, reference.energy_norm),
        _ => unreachable!(),
    };
    let required_norm = piecewise_linear_form_norm_up(rho, samples).unwrap();
    assert!(
        ref_norm >= required_norm,
        "energy_norm {ref_norm} < required derivative norm {required_norm}"
    );
    assert!(RlvrEnv::new(task14.clone()).is_ok());

    // Explicit task supplying a norm below the true derivative norm is rejected.
    let mut too_small = task14.clone();
    if let TaskGoal::MaterialWaveDesign {
        ref mut reference, ..
    } = too_small.goal
    {
        reference.energy_norm = required_norm * 0.5;
    }
    assert!(matches!(
        RlvrEnv::new(too_small),
        Err(RlvrError::InvalidTask)
    ));

    // Explicit task with inconsistent hat_moments is rejected before env construction.
    let mut bad_hats = task14.clone();
    if let TaskGoal::MaterialWaveDesign {
        hat_moments: ref mut hats,
        ..
    } = bad_hats.goal
    {
        hats[0] = hat_moments(9, 9).unwrap();
    }
    assert!(matches!(
        RlvrEnv::new(bad_hats),
        Err(RlvrError::InvalidTask)
    ));

    // Explicit task with non-canonical resistance_unit is rejected before env construction.
    let mut bad_unit = task14.clone();
    if let TaskGoal::MaterialWaveDesign {
        ref mut reference, ..
    } = bad_unit.goal
    {
        reference.resistance_unit = 0.125;
    }
    assert!(matches!(
        RlvrEnv::new(bad_unit),
        Err(RlvrError::InvalidTask)
    ));

    // Explicit task with overstated coefficient_floor (> 1 / max_rho) is rejected.
    let mut bad_floor =
        TaskSpec::generate(TaskKind::MaterialWaveDesign, Difficulty::Easy, 0).unwrap();
    if let TaskGoal::MaterialWaveDesign {
        ref mut reference, ..
    } = bad_floor.goal
    {
        // Seed 0 has max_rho = 3, so 1 / 3 is the exact upper limit; next_up() exceeds it.
        reference.coefficient_floor = (1.0 / 3.0_f64).next_up();
    }
    assert!(matches!(
        RlvrEnv::new(bad_floor),
        Err(RlvrError::InvalidTask)
    ));
}

#[test]
fn resistive_safety_outward_rounding_horizon_and_diagnostic_overflow_preserve_atomicity() {
    use crate::hall_ct::{HallCtGridLimits, HallCtSpec, HallCtState, max_current_density_upper};
    use std::sync::Arc;

    // Exact nearest-even rounding boundary: curl difference 1.0 - (-2^-54) = 1.0 + 2^-54
    // rounds down to 1.0 in diagnostics(), but max_current_density_upper strictly exceeds 1.0.
    let cap = HallCtGridLimits { max_sites: 8 };
    let model = HallCtSpec::uniform([2, 2, 2], [1.0; 3], 0.0, 0.1, cap)
        .unwrap()
        .build(cap)
        .unwrap();
    let eps = 2.0_f64.powi(-54);
    let mut flux = vec![[0.0; 3]; 8];
    // On [2,2,2] unit grid, J_z[0] = (b_y[0] - b_y[x-1]) - (b_x[0] - b_x[y-1]).
    // Set b_y[0] = 1.0, b_y[1] = -eps so b_y[0] - b_y[1] = 1 + 2^-54 (exact div = 0 by setting matching faces).
    flux[0][1] = 1.0;
    flux[2][1] = 1.0;
    flux[1][1] = -eps;
    flux[3][1] = -eps;
    let state = HallCtState::new(Arc::clone(&model), flux.clone(), 0.0, 0.0).unwrap();
    assert_eq!(state.diagnostics().unwrap().max_current_density, 1.0);
    let j_upper = max_current_density_upper(&model, &flux).unwrap();
    assert!(
        j_upper > 1.0,
        "outward current upper bound must exceed 1.0, got {j_upper}"
    );

    // Custom ResistiveControl with limit = 1.0 and tiny dt refuses before commit.
    let mut boundary_task =
        TaskSpec::generate(TaskKind::ResistiveControl, Difficulty::Easy, 2).unwrap();
    if let TaskPhysics::HallCt {
        ref mut model_spec,
        ref mut initial_flux,
        ..
    } = boundary_task.physics
    {
        *model_spec = HallCtSpec::uniform([2, 2, 2], [1.0; 3], 0.0, 1e-12, cap).unwrap();
        *initial_flux = flux;
    }
    if let TaskGoal::ResistiveControl {
        ref mut max_current_density_limit,
        ref mut max_timestep,
        ref mut horizon_time,
        ..
    } = boundary_task.goal
    {
        *max_current_density_limit = 1.0;
        *max_timestep = 1e-12;
        *horizon_time = 1e-10;
    }
    let mut boundary_env = RlvrEnv::new(boundary_task).unwrap();
    let out = boundary_env
        .step(Action::DrivenStep {
            timestep: 1e-12,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
            drives: Vec::new(),
        })
        .unwrap();
    assert_eq!(out.verdict, VerdictKind::Refuted);
    assert!(matches!(
        out.refusal,
        Some(RefusalReason::SafetyLimitExceeded { .. })
    ));
    assert_eq!(out.observation.step, 0);

    // Horizon ceiling enforcement on ResistiveControl: step crossing horizon is InvalidAction,
    // and reaching horizon outside target band terminates with verified == false.
    let mut short_horizon =
        TaskSpec::generate(TaskKind::ResistiveControl, Difficulty::Easy, 3).unwrap();
    if let TaskGoal::ResistiveControl {
        ref mut horizon_time,
        ref mut max_timestep,
        ..
    } = short_horizon.goal
    {
        *max_timestep = 0.05;
        *horizon_time = 0.02;
    }
    let mut h_env = RlvrEnv::new(short_horizon).unwrap();
    let too_long = h_env
        .step(Action::DrivenStep {
            timestep: 0.03,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
            drives: Vec::new(),
        })
        .unwrap();
    assert_eq!(too_long.verdict, VerdictKind::InvalidAction);
    assert_eq!(too_long.objective.work_credits, 0);
    assert!(!too_long.done);

    let at_horizon = h_env
        .step(Action::DrivenStep {
            timestep: 0.02,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
            drives: Vec::new(),
        })
        .unwrap();
    assert!(at_horizon.is_certified());
    assert!(at_horizon.done);
    assert!(!h_env.verdict().verified);

    // Extreme tiny positive resistivity where candidate diagnostics() overflows hall_parameter:
    // rollback must keep state, step count, and transcript consistent.
    let mut extreme_task =
        TaskSpec::generate(TaskKind::ResistiveControl, Difficulty::Easy, 2).unwrap();
    if let TaskPhysics::HallCt {
        ref mut model_spec,
        ref mut initial_flux,
        ..
    } = extreme_task.physics
    {
        *model_spec = HallCtSpec::uniform([2, 2, 2], [1.0; 3], 1e200, 1e-200, cap).unwrap();
        *initial_flux = vec![[0.0; 3]; 8];
    }
    if let TaskGoal::ResistiveControl {
        ref mut max_emf_amplitude,
        ref mut max_current_density_limit,
        ref mut min_coercivity_margin,
        ..
    } = extreme_task.goal
    {
        *max_emf_amplitude = 1.0;
        *max_current_density_limit = 1e6;
        *min_coercivity_margin = 1e-9;
    }
    let mut extreme_env = RlvrEnv::new(extreme_task).unwrap();
    // Initial zero field has hall_parameter = 0 (finite), while driven step produces B > 0 ->
    // k * B / eta = 1e200 * B / 1e-200 overflows f64 in diagnostics().
    let res = extreme_env
        .step(Action::DrivenStep {
            timestep: 1e-3,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
            drives: vec![CoilDrive {
                axis: 1,
                wavevector: [1, 0, 0],
                amplitude: 0.5,
                phase_rad: std::f64::consts::FRAC_PI_2,
            }],
        })
        .unwrap();
    assert_eq!(res.verdict, VerdictKind::Refuted);
    assert_eq!(res.observation.step, 0);
    assert_eq!(res.observation.time, 0.0);
    // Large finite coil phase (1e16 rad) is rejected cleanly rather than silently losing phase precision.
    let mut phase_env =
        RlvrEnv::from_seed(TaskKind::ResistiveControl, Difficulty::Easy, 3).unwrap();
    let bad_phase = phase_env
        .step(Action::DrivenStep {
            timestep: 0.01,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
            drives: vec![CoilDrive {
                axis: 1,
                wavevector: [1, 0, 0],
                amplitude: 0.1,
                phase_rad: 1e16,
            }],
        })
        .unwrap();
    assert_eq!(bad_phase.verdict, VerdictKind::InvalidAction);
    assert_eq!(bad_phase.objective.work_credits, 0);

    // Internal error after billing work restores budget so transcript and budget remain consistent.
    let mut overflow_init =
        TaskSpec::generate(TaskKind::ResistiveControl, Difficulty::Easy, 2).unwrap();
    if let TaskPhysics::HallCt {
        ref mut model_spec,
        ref mut initial_flux,
        ..
    } = overflow_init.physics
    {
        *model_spec = HallCtSpec::uniform([2, 2, 2], [1.0; 3], 1e200, 1e-200, cap).unwrap();
        *initial_flux = vec![[1.0, 0.0, 0.0]; 8];
    }
    let mut ov_env = RlvrEnv::new(overflow_init).unwrap();
    let credits_before = ov_env.verdict().total_work_credits;
    // Prepare charges work and succeeds, then observation() overflows hall_parameter on both candidate and backup ->
    // returns Err(HallCt(NonFinite)) with pre-attempt budget restored and 0 actions recorded.
    let ov_err = ov_env.step(Action::DrivenStep {
        timestep: 1e-3,
        solver: SolverProposal::Picard,
        relaxation: 1.0,
        drives: Vec::new(),
    });
    assert!(matches!(
        ov_err,
        Err(RlvrError::HallCt(crate::hall_ct::HallCtError::NonFinite(_)))
    ));
    assert_eq!(ov_env.verdict().total_work_credits, credits_before);
    assert_eq!(ov_env.verdict().steps_attempted, 0);
}

#[test]
fn oversized_actions_allocation_mappings_and_vec_preflight_fail_closed() {
    use super::env::{
        map_certify_error, map_frozen_error, map_hall_error, map_temporal_error, map_wave_error,
    };
    use crate::hall_ct::{
        HallCtError,
        certify::{CertifyError, FrozenError, TemporalError, wave::WaveError},
    };

    // Direct verification of Allocation propagation across all 5 error mappers.
    assert!(matches!(
        map_hall_error(HallCtError::Allocation),
        Err(RlvrError::Allocation)
    ));
    assert!(matches!(
        map_certify_error(CertifyError::Allocation),
        Err(RlvrError::Allocation)
    ));
    assert!(matches!(
        map_certify_error(CertifyError::Solver(HallCtError::Allocation)),
        Err(RlvrError::Allocation)
    ));
    assert!(matches!(
        map_temporal_error(TemporalError::Check(CertifyError::Allocation)),
        Err(RlvrError::Allocation)
    ));
    assert!(matches!(
        map_frozen_error(FrozenError::Check(CertifyError::Allocation)),
        Err(RlvrError::Allocation)
    ));
    assert!(matches!(
        map_wave_error(WaveError::Solver(HallCtError::Allocation), true),
        Err(RlvrError::Allocation)
    ));
    assert!(matches!(
        map_wave_error(WaveError::Check(CertifyError::Allocation), false),
        Err(RlvrError::Allocation)
    ));

    // Oversized drives and material profiles are rejected before retention, both before and after termination.
    let mut env = RlvrEnv::from_seed(TaskKind::ResistiveControl, Difficulty::Easy, 2).unwrap();
    let big_drives = vec![
        CoilDrive {
            axis: 0,
            wavevector: [1, 0, 0],
            amplitude: 0.01,
            phase_rad: 0.0,
        };
        MAX_COIL_DRIVES + 1
    ];
    assert!(matches!(
        env.step(Action::DrivenStep {
            timestep: 0.01,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
            drives: big_drives.clone(),
        }),
        Err(RlvrError::ActionTooLarge)
    ));
    assert_eq!(env.verdict().steps_attempted, 0);

    let big_profile = Action::MaterialProfile {
        hall_coefficients: vec![0.5; MAX_DESIGN_CELLS + 1],
        timestep: 0.01,
    };
    assert!(matches!(
        env.step(big_profile.clone()),
        Err(RlvrError::ActionTooLarge)
    ));
    // Even after cancellation/termination, oversized actions are rejected without storage.
    env.cancel_token().cancel();
    assert!(matches!(
        env.step(big_profile.clone()),
        Err(RlvrError::ActionTooLarge)
    ));

    // Short vector with excessive preallocated capacity is compacted before retention.
    let huge_empty = Action::DrivenStep {
        timestep: 0.01,
        solver: SolverProposal::Picard,
        relaxation: 1.0,
        drives: Vec::with_capacity(100_000),
    };
    let bounded = huge_empty.into_bounded().unwrap();
    match &bounded {
        Action::DrivenStep { drives, .. } => assert!(drives.capacity() <= MAX_COIL_DRIVES),
        other => panic!("unexpected action: {other:?}"),
    }
    let mut cap_env = RlvrEnv::from_seed(TaskKind::ResistiveControl, Difficulty::Easy, 2).unwrap();
    let _ = cap_env
        .step(Action::DrivenStep {
            timestep: 0.01,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
            drives: Vec::with_capacity(100_000),
        })
        .unwrap();
    let recorded = cap_env.transcript().unwrap();
    match &recorded.actions[0] {
        Action::DrivenStep { drives, .. } => {
            assert!(drives.capacity() <= MAX_COIL_DRIVES);
        }
        other => panic!("unexpected recorded action: {other:?}"),
    }

    // Direct replay_and_verify rejects oversized nested actions before hashing.
    let forged = Transcript {
        task_kind: TaskKind::MaterialWaveDesign,
        difficulty: Difficulty::Easy,
        seed: 0,
        actions: vec![big_profile],
        digest: super::TranscriptDigest([0u8; 32]),
    };
    assert!(matches!(
        replay_and_verify(&forged),
        Err(RlvrError::ActionTooLarge)
    ));

    // Mid-operation cancellation with force_done = false must still mark done = true and block transcript export.
    let mut mid_cancel_env =
        RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 1).unwrap();
    let mid_cancel = mid_cancel_env
        .finish_step_refusal(
            Action::AdaptiveStep {
                timestep: 0.01,
                solver: SolverProposal::Picard,
                relaxation: 1.0,
            },
            VerdictKind::Cancelled,
            RefusalReason::Cancelled,
            super::GateReport::failed(),
            42,
            false,
        )
        .unwrap();
    assert_eq!(mid_cancel.verdict, VerdictKind::Cancelled);
    assert!(mid_cancel.done);
    assert!(matches!(
        mid_cancel_env.transcript(),
        Err(RlvrError::CancelledTranscript)
    ));

    // VecEnv preflight fails atomically across thread counts: filling lane 0 leaves lane 1 untouched.
    let base = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 1).unwrap();
    for threads in [1usize, 2usize] {
        let mut batch = VecEnv::fork_group(&base, 2).unwrap();
        let lane0 = &mut batch.envs_mut()[0];
        for _ in 0..super::MAX_TRANSCRIPT_ACTIONS {
            let _ = lane0
                .step(Action::BranchWitness {
                    slabs: 1,
                    attach_point: false,
                })
                .unwrap();
        }
        let res = batch.step_batch(
            vec![
                Action::AdaptiveStep {
                    timestep: 0.01,
                    solver: SolverProposal::Picard,
                    relaxation: 1.0,
                },
                Action::AdaptiveStep {
                    timestep: 0.01,
                    solver: SolverProposal::Picard,
                    relaxation: 1.0,
                },
            ],
            threads,
        );
        assert!(matches!(res, Err(RlvrError::TranscriptFull)));
        assert_eq!(batch.envs()[1].verdict().steps_attempted, 0);
        assert_eq!(batch.envs()[1].observation().unwrap().step, 0);
    }
}

#[test]
fn portable_trig_and_fixed_seed_vectors_are_deterministic() {
    use super::task::det_sin_cos_turns;
    use std::f64::consts::TAU;

    for i in -32..=32 {
        let turns = (i as f64) * 0.073;
        let (s, c) = det_sin_cos_turns(turns);
        assert!((s - (turns * TAU).sin()).abs() <= 1e-14);
        assert!((c - (turns * TAU).cos()).abs() <= 1e-14);
    }

    // Fixed seed vector for MaterialWaveDesign Easy seed 0 (independent of 32/64-bit usize).
    let task0 = TaskSpec::generate(TaskKind::MaterialWaveDesign, Difficulty::Easy, 0).unwrap();
    let rho0 = match &task0.goal {
        TaskGoal::MaterialWaveDesign {
            target_reciprocal, ..
        } => target_reciprocal.clone(),
        _ => unreachable!(),
    };
    assert_eq!(rho0, vec![1, 1, 3, 1]);
}

#[test]
fn transcript_rejects_tampering_and_malformed_bytes() {
    let mut env = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 77).unwrap();
    let _ = env
        .step(Action::AdaptiveStep {
            timestep: 0.01,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        })
        .unwrap();
    let transcript = env.transcript().unwrap();
    let bytes = transcript.encode_bytes().unwrap();

    // Truncation, bad magic, and trailing byte all fail decode cleanly.
    assert!(matches!(
        Transcript::decode_bytes(&bytes[..bytes.len() - 1]),
        Err(RlvrError::InvalidTranscript(_))
    ));
    let mut bad_magic = bytes.clone();
    bad_magic[0] ^= 0xff;
    assert!(matches!(
        Transcript::decode_bytes(&bad_magic),
        Err(RlvrError::InvalidTranscript(_))
    ));
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(matches!(
        Transcript::decode_bytes(&trailing),
        Err(RlvrError::InvalidTranscript(_))
    ));

    // Tampering with digest fails replay_and_verify with DigestMismatch.
    let mut tampered = transcript;
    tampered.digest.0[0] ^= 1;
    assert!(matches!(
        replay_and_verify(&tampered),
        Err(RlvrError::DigestMismatch { .. })
    ));

    // A transcript from a custom relaxed TaskSpec cannot masquerade as the canonical seeded task.
    let mut custom_task =
        TaskSpec::generate(TaskKind::AdaptiveWhistler, Difficulty::Easy, 77).unwrap();
    if let TaskGoal::AdaptiveWhistler {
        ref mut max_step_temporal_error,
        ..
    } = custom_task.goal
    {
        *max_step_temporal_error = 10.0;
    }
    let mut custom_env = RlvrEnv::new(custom_task).unwrap();
    let _ = custom_env
        .step(Action::AdaptiveStep {
            timestep: 0.01,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        })
        .unwrap();
    let custom_transcript = custom_env.transcript().unwrap();
    assert!(matches!(
        replay_and_verify(&custom_transcript),
        Err(RlvrError::DigestMismatch { .. })
    ));

    // Invalid custom TaskSpec is rejected upfront.
    let mut bad_task =
        TaskSpec::generate(TaskKind::AdaptiveWhistler, Difficulty::Easy, 77).unwrap();
    bad_task.max_steps = 0;
    assert!(matches!(
        RlvrEnv::new(bad_task),
        Err(RlvrError::InvalidTask)
    ));
}

#[test]
fn vec_env_parallel_group_matches_sequential_bit_for_bit() {
    let base = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 13).unwrap();
    let mut seq = VecEnv::fork_group(&base, 6).unwrap();
    let mut par = VecEnv::fork_group(&base, 6).unwrap();

    let action_schedule = [
        Action::AdaptiveStep {
            timestep: 0.01,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        },
        Action::AdaptiveStep {
            timestep: 0.01,
            solver: SolverProposal::Anderson { depth: 2 },
            relaxation: 1.0,
        },
        Action::AdaptiveStep {
            timestep: 0.01,
            solver: SolverProposal::Anderson { depth: 4 },
            relaxation: 0.9,
        },
        Action::AdaptiveStep {
            timestep: 0.01,
            solver: SolverProposal::Newton { krylov_dim: 4 },
            relaxation: 1.0,
        },
        Action::AdaptiveStep {
            timestep: 0.01,
            solver: SolverProposal::NewtonBackground {
                krylov_dim: 4,
                background_k: 0.25,
            },
            relaxation: 1.0,
        },
        Action::AdaptiveStep {
            timestep: 0.005,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        },
    ];

    for _ in 0..4 {
        let out_seq: Vec<_> = seq
            .step_batch(action_schedule.to_vec(), 1)
            .unwrap()
            .into_iter()
            .map(Result::unwrap)
            .collect();
        let out_par: Vec<_> = par
            .step_batch(action_schedule.to_vec(), 4)
            .unwrap()
            .into_iter()
            .map(Result::unwrap)
            .collect();
        assert_eq!(out_seq, out_par);
    }
    assert_eq!(seq.verdicts(), par.verdicts());
    assert_eq!(seq.transcripts().unwrap(), par.transcripts().unwrap());

    // Runtime error on lane 0 does not discard a healthy sibling's successful transition,
    // and sequential vs parallel batches produce identical per-lane results.
    for threads in [1usize, 2usize] {
        let cap = crate::hall_ct::HallCtGridLimits { max_sites: 8 };
        let mut bad_task =
            TaskSpec::generate(TaskKind::ResistiveControl, Difficulty::Easy, 2).unwrap();
        if let TaskPhysics::HallCt {
            ref mut model_spec,
            ref mut initial_flux,
            ..
        } = bad_task.physics
        {
            *model_spec =
                crate::hall_ct::HallCtSpec::uniform([2, 2, 2], [1.0; 3], 1e200, 1e-200, cap)
                    .unwrap();
            *initial_flux = vec![[1.0, 0.0, 0.0]; 8];
        }
        let bad_env = RlvrEnv::new(bad_task).unwrap();
        let mut mixed =
            VecEnv::from_seeds(TaskKind::ResistiveControl, Difficulty::Easy, &[2, 2]).unwrap();
        mixed.envs_mut()[0] = bad_env;
        let step_act = Action::DrivenStep {
            timestep: 0.01,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
            drives: Vec::new(),
        };
        let res = mixed
            .step_batch(vec![step_act.clone(), step_act], threads)
            .unwrap();
        assert_eq!(res.len(), 2);
        assert!(res[0].is_err());
        assert!(res[1].as_ref().unwrap().is_certified());
        assert_eq!(mixed.envs()[0].verdict().steps_attempted, 0);
        assert_eq!(mixed.envs()[1].verdict().steps_accepted, 1);
    }

    // Batch size and action-length mismatch guards fail closed.
    assert!(matches!(
        VecEnv::fork_group(&base, 0),
        Err(RlvrError::BatchSize {
            count: 0,
            max: MAX_VEC_ENVS
        })
    ));
    assert!(matches!(
        VecEnv::from_seeds(TaskKind::AdaptiveWhistler, Difficulty::Easy, &[]),
        Err(RlvrError::BatchSize {
            count: 0,
            max: MAX_VEC_ENVS
        })
    ));
    assert!(matches!(
        seq.step_batch(vec![action_schedule[0].clone()], 2),
        Err(RlvrError::BatchMismatch {
            expected: 6,
            actual: 1
        })
    ));
}

fn arb_solver() -> impl Strategy<Value = SolverProposal> {
    prop_oneof![
        Just(SolverProposal::Picard),
        (1u8..=8).prop_map(|depth| SolverProposal::Anderson { depth }),
        (1u8..=8).prop_map(|krylov_dim| SolverProposal::Newton { krylov_dim }),
        (1u8..=8, -100i16..=100).prop_map(|(krylov_dim, k)| SolverProposal::NewtonBackground {
            krylov_dim,
            background_k: f64::from(k) * 0.0625,
        }),
    ]
}

fn arb_action() -> impl Strategy<Value = Action> {
    let adaptive =
        (1u16..=100, arb_solver(), 1u8..=16).prop_map(|(dt, solver, rel)| Action::AdaptiveStep {
            timestep: f64::from(dt) * 0.001,
            solver,
            relaxation: f64::from(rel) / 16.0,
        });
    let drive = (
        0u8..=2,
        -2i8..=2,
        -2i8..=2,
        -2i8..=2,
        -16i16..=16,
        -16i16..=16,
    )
        .prop_map(|(axis, kx, ky, kz, amp, ph)| CoilDrive {
            axis,
            wavevector: [kx, ky, kz],
            amplitude: f64::from(amp) * 0.01,
            phase_rad: f64::from(ph) * 0.1,
        });
    let driven = (
        1u16..=100,
        arb_solver(),
        1u8..=16,
        prop::collection::vec(drive, 0..=MAX_COIL_DRIVES),
    )
        .prop_map(|(dt, solver, rel, drives)| Action::DrivenStep {
            timestep: f64::from(dt) * 0.001,
            solver,
            relaxation: f64::from(rel) / 16.0,
            drives,
        });
    let witness =
        (1u32..=32, any::<bool>()).prop_map(|(slabs, attach_point)| Action::BranchWitness {
            slabs,
            attach_point,
        });
    let material = (
        prop::collection::vec(1u16..=64, 1..=MAX_DESIGN_CELLS.min(8)),
        1u16..=64,
    )
        .prop_map(|(ks, dt)| Action::MaterialProfile {
            hall_coefficients: ks.into_iter().map(|v| f64::from(v) * 0.015625).collect(),
            timestep: f64::from(dt) * 0.001,
        });
    let stokes = (1u16..=64, -20i16..=20, -20i16..=20, -20i16..=20, 0u8..=8).prop_map(
        |(dt, bx, by, bz, depth)| Action::StokesStep {
            timestep: f64::from(dt) * 0.01,
            induction: [
                f64::from(bx) * 0.1,
                f64::from(by) * 0.1,
                f64::from(bz) * 0.1,
            ],
            anderson_depth: depth,
        },
    );
    prop_oneof![adaptive, driven, witness, material, stokes]
}

#[test]
fn stokes_shear_control_certifies_all_tiers_enforces_hotspot_midpoint_and_vec_replay() {
    use super::stokes::{map_coupling_error, map_periodic_error, map_replay_step_error};
    use crate::{
        Axis3, CouplingError, Error, Grid3, GridLimits, MAX_COUPLING_DEPTH, ReplayStepError,
        Stokes3Error,
        signed_current_replay::{ReplayDimension, ReplayError, midpoint::MidpointError},
    };

    // 1. All three curriculum tiers (Easy, Medium, Hard) solve cleanly under closed-loop transverse braking
    // and replay hermetically bit-for-bit.
    for (diff, seed, induction, dt, depth) in [
        (Difficulty::Easy, 7u64, [0.0, 1.0, 0.0], 0.15, 0u8),
        (Difficulty::Medium, 11u64, [0.0, 0.7, 0.7], 0.12, 4u8),
        (Difficulty::Hard, 19u64, [0.55, 0.55, 0.55], 0.10, 4u8),
    ] {
        let mut env = RlvrEnv::from_seed(TaskKind::StokesShearControl, diff, seed).unwrap();
        assert!(env.periodic_model().is_some());
        assert!(env.hall_model().is_none());
        let obs0 = env.observation().unwrap();
        let s0 = obs0.stokes().expect("StokesObservation");
        assert!(s0.kinetic_energy > 0.0);
        assert_eq!(s0.cumulative_ohmic_heat, 0.0);

        loop {
            let outcome = env
                .step(Action::StokesStep {
                    timestep: dt,
                    induction,
                    anderson_depth: depth,
                })
                .unwrap();
            assert!(
                outcome.is_certified(),
                "tier {diff:?} refused: {:?}",
                outcome.refusal
            );
            assert!(matches!(
                outcome.gates.certificate,
                Some(CertificateRecord::StokesCoupledEnergy {
                    midpoint_heat_exponent: None,
                    ..
                })
            ));
            if outcome.done {
                break;
            }
        }
        let verdict = env.verdict();
        assert!(
            verdict.verified,
            "tier {diff:?} ended unverified: {verdict:?}"
        );
        let transcript = env.transcript().unwrap();
        let bytes = transcript.encode_bytes().unwrap();
        let decoded = Transcript::decode_bytes(&bytes).unwrap();
        assert_eq!(decoded, transcript);
        assert_eq!(replay_and_verify(&decoded).unwrap(), verdict);

        // In-place reset reproduces exact initial observation and replayable verdict.
        let obs_reset = env.reset().unwrap();
        assert_eq!(obs_reset, obs0);
        for action in &transcript.actions {
            let _ = env.step(action.clone()).unwrap();
        }
        assert_eq!(env.verdict(), verdict);
    }

    // 2. Parallel/zero induction yields zero Ohmic heat and cannot satisfy min_ohmic_heat even if KE drops.
    let mut par_env =
        RlvrEnv::from_seed(TaskKind::StokesShearControl, Difficulty::Easy, 7).unwrap();
    let par_out = par_env
        .step(Action::StokesStep {
            timestep: 0.2,
            induction: [1.5, 0.0, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert!(par_out.is_certified());
    assert_eq!(
        par_out.observation.stokes().unwrap().cumulative_ohmic_heat,
        0.0
    );
    assert!(!par_env.verdict().verified);

    // 3. Thermal hotspot safety envelope rolls back state transactionally while retaining billed work credits.
    let mut hot_task =
        TaskSpec::generate(TaskKind::StokesShearControl, Difficulty::Easy, 7).unwrap();
    if let TaskGoal::StokesShearControl {
        ref mut max_cell_ohmic_heat,
        ..
    } = hot_task.goal
    {
        *max_cell_ohmic_heat = 1e-6;
    }
    let mut hot_env = RlvrEnv::new(hot_task).unwrap();
    let hot_obs0 = hot_env.observation().unwrap();
    let hot_refused = hot_env
        .step(Action::StokesStep {
            timestep: 0.15,
            induction: [0.0, 1.0, 0.0],
            anderson_depth: 2,
        })
        .unwrap();
    assert_eq!(hot_refused.verdict, VerdictKind::Refuted);
    assert!(matches!(
        hot_refused.refusal,
        Some(RefusalReason::ThermalHotspotExceeded { .. })
    ));
    assert!(!hot_refused.gates.safety_ok);
    assert!(hot_refused.gates.certificate_ok);
    assert_eq!(hot_refused.observation.step, hot_obs0.step);
    assert_eq!(hot_refused.observation.time, hot_obs0.time);
    assert_eq!(
        hot_refused.observation.stokes().unwrap().kinetic_energy,
        hot_obs0.stokes().unwrap().kinetic_energy
    );
    assert!(hot_refused.objective.work_credits > 0);

    // 4. Optional Tier-1 MidpointModel binding certifies on exact symmetric shear and fails closed on bad exponent.
    let mut mid_task =
        TaskSpec::generate(TaskKind::StokesShearControl, Difficulty::Easy, 7).unwrap();
    if let TaskPhysics::PeriodicStokes {
        shape,
        lengths,
        ref mut initial_velocity,
        ..
    } = mid_task.physics
    {
        let grid = Grid3::new(
            shape,
            lengths,
            GridLimits {
                cells: 64,
                faces: 192,
            },
        )
        .unwrap();
        *initial_velocity = grid
            .faces()
            .map(|face| {
                if face.axis() == Axis3::X {
                    let [_, y, _] = grid.coordinates(face.tail()).unwrap();
                    [1.0, 0.0, -1.0, 0.0][y]
                } else {
                    0.0
                }
            })
            .collect();
    }
    if let TaskGoal::StokesShearControl {
        ref mut midpoint_current_exponent,
        ..
    } = mid_task.goal
    {
        *midpoint_current_exponent = Some(-58);
    }
    let mut mid_env = RlvrEnv::new(mid_task.clone()).unwrap();
    let mid_ok = mid_env
        .step(Action::StokesStep {
            timestep: 0.125,
            induction: [0.0, 0.5, 0.0],
            anderson_depth: 2,
        })
        .unwrap();
    assert!(mid_ok.is_certified(), "refusal: {:?}", mid_ok.refusal);
    assert!(matches!(
        mid_ok.gates.certificate,
        Some(CertificateRecord::StokesCoupledEnergy {
            midpoint_heat_exponent: Some(_),
            ..
        })
    ));

    // Impossible positive current_exponent refuses atomically via MidpointReplayFailed while billing work.
    if let TaskGoal::StokesShearControl {
        ref mut midpoint_current_exponent,
        ..
    } = mid_task.goal
    {
        *midpoint_current_exponent = Some(10);
    }
    let mut bad_mid_env = RlvrEnv::new(mid_task).unwrap();
    let bad_mid = bad_mid_env
        .step(Action::StokesStep {
            timestep: 0.125,
            induction: [0.0, 0.5, 0.0],
            anderson_depth: 2,
        })
        .unwrap();
    assert_eq!(bad_mid.verdict, VerdictKind::Refuted);
    assert_eq!(bad_mid.refusal, Some(RefusalReason::MidpointReplayFailed));
    assert!(!bad_mid.gates.certificate_ok);
    assert!(!bad_mid.gates.safety_ok);
    assert_eq!(bad_mid.observation.step, 0);
    assert!(bad_mid.objective.work_credits > 0);

    // 5. Invalid actions, bounds, horizon ceiling, cancellation, and parallel VecEnv determinism.
    let mut guard_env =
        RlvrEnv::from_seed(TaskKind::StokesShearControl, Difficulty::Easy, 7).unwrap();
    let bad_depth = guard_env
        .step(Action::StokesStep {
            timestep: 0.1,
            induction: [0.0, 0.5, 0.0],
            anderson_depth: (MAX_COUPLING_DEPTH + 1) as u8,
        })
        .unwrap();
    assert_eq!(bad_depth.verdict, VerdictKind::InvalidAction);
    assert_eq!(bad_depth.objective.work_credits, 0);

    let bad_b = guard_env
        .step(Action::StokesStep {
            timestep: 0.1,
            induction: [0.0, 100.0, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert_eq!(bad_b.verdict, VerdictKind::InvalidAction);
    assert_eq!(bad_b.objective.work_credits, 0);

    guard_env.cancel_token().cancel();
    let cancelled = guard_env
        .step(Action::StokesStep {
            timestep: 0.1,
            induction: [0.0, 0.5, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert_eq!(cancelled.verdict, VerdictKind::Cancelled);
    assert!(cancelled.done);
    assert!(matches!(
        guard_env.transcript(),
        Err(RlvrError::CancelledTranscript)
    ));

    // Parallel VecEnv fork_group matches sequential bit-for-bit.
    let base = RlvrEnv::from_seed(TaskKind::StokesShearControl, Difficulty::Medium, 5).unwrap();
    let mut seq = VecEnv::fork_group(&base, 4).unwrap();
    let mut par = VecEnv::fork_group(&base, 4).unwrap();
    let batch = vec![
        Action::StokesStep {
            timestep: 0.1,
            induction: [0.0, 0.8, 0.0],
            anderson_depth: 0,
        },
        Action::StokesStep {
            timestep: 0.1,
            induction: [0.0, 0.8, 0.8],
            anderson_depth: 2,
        },
        Action::StokesStep {
            timestep: 0.1,
            induction: [0.4, 0.6, 0.6],
            anderson_depth: 4,
        },
        Action::StokesStep {
            timestep: 0.15,
            induction: [0.0, 0.5, 0.5],
            anderson_depth: 3,
        },
    ];
    let s_out: Vec<_> = seq
        .step_batch(batch.clone(), 1)
        .unwrap()
        .into_iter()
        .map(Result::unwrap)
        .collect();
    let p_out: Vec<_> = par
        .step_batch(batch, 4)
        .unwrap()
        .into_iter()
        .map(Result::unwrap)
        .collect();
    assert_eq!(s_out, p_out);
    assert_eq!(seq.verdicts(), par.verdicts());

    // 6. Allocation propagation across periodic, coupling, and midpoint error mappers.
    assert!(matches!(
        map_periodic_error(Error::Allocation, 100),
        Err(RlvrError::Allocation)
    ));
    assert!(matches!(
        map_periodic_error(Error::Fluid(Stokes3Error::Allocation), 100),
        Err(RlvrError::Allocation)
    ));
    assert!(matches!(
        map_periodic_error(Error::Circuit(max::Error::Allocation), 100),
        Err(RlvrError::Allocation)
    ));
    assert!(matches!(
        map_periodic_error(
            Error::Potential(max::SolveError::Evaluation(max::Error::Allocation)),
            100
        ),
        Err(RlvrError::Allocation)
    ));
    assert!(matches!(
        map_coupling_error(CouplingError::Solve(Error::Allocation), 100),
        Err(RlvrError::Allocation)
    ));
    assert!(matches!(
        map_replay_step_error(
            ReplayStepError::Midpoint(MidpointError::Layout(ReplayError::Allocation(
                ReplayDimension::Faces
            ))),
            100
        ),
        Err(RlvrError::Allocation)
    ));
}

#[test]
fn stokes_exact_heat_subnormal_kinetic_ceiling_budget_and_typed_refusals() {
    use std::num::NonZeroU32;

    use super::stokes::map_periodic_error;
    use crate::{
        Axis3, EnergyCheck, Error, Grid3, GridLimits, OwnedMhdState, StepBudget, Stokes3Error,
        Stokes3Quantity,
    };

    // 1. Exact cumulative Ohmic heat prevents premature verification from repeated binary64 rounding.
    // On 64 unit cells with uniform unit X velocity and dt = 0.125, successive Y inductions
    // 2^-30, 1.5*2^-57, 1.5*2^-57 produce exact heats 2^-57, 9*2^-113, 9*2^-113 J.
    // Sequential f64 addition rounds up to 2^-57 + 2^-108 J, whereas the exact sum is strictly smaller.
    let mut heat_task =
        TaskSpec::generate(TaskKind::StokesShearControl, Difficulty::Easy, 7).unwrap();
    let grid = Grid3::new(
        [4; 3],
        [4.0; 3],
        GridLimits {
            cells: 64,
            faces: 192,
        },
    )
    .unwrap();
    let uniform_x = |speed: f64| -> Vec<f64> {
        grid.faces()
            .map(|face| if face.axis() == Axis3::X { speed } else { 0.0 })
            .collect()
    };
    if let TaskPhysics::PeriodicStokes {
        ref mut viscosity,
        ref mut initial_velocity,
        ..
    } = heat_task.physics
    {
        *viscosity = 1.0;
        *initial_velocity = uniform_x(1.0);
    }
    let threshold = 2.0_f64.powi(-57) + 2.0_f64.powi(-108);
    if let TaskGoal::StokesShearControl {
        ref mut target_kinetic_lo,
        ref mut target_kinetic_hi,
        ref mut min_ohmic_heat,
        ref mut max_cell_ohmic_heat,
        ..
    } = heat_task.goal
    {
        *target_kinetic_lo = 31.0;
        *target_kinetic_hi = 33.0;
        *min_ohmic_heat = threshold;
        *max_cell_ohmic_heat = 1.0;
    }
    let mut heat_env = RlvrEnv::new(heat_task).unwrap();
    let b1 = 2.0_f64.powi(-30);
    let b2 = 1.5 * 2.0_f64.powi(-57);
    let o1 = heat_env
        .step(Action::StokesStep {
            timestep: 0.125,
            induction: [0.0, b1, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert!(o1.is_certified());
    assert!(!o1.done);
    let o2 = heat_env
        .step(Action::StokesStep {
            timestep: 0.125,
            induction: [0.0, b2, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert!(o2.is_certified());
    assert!(!o2.done);
    // Fork before step 3 to confirm exact accumulator survives fork().
    let mut forked_heat = heat_env.fork().unwrap();
    let o3 = heat_env
        .step(Action::StokesStep {
            timestep: 0.125,
            induction: [0.0, b2, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert!(o3.is_certified());
    // Confirm the naive sequential f64 sum WOULD have falsely reached `threshold`.
    let naive_sum = (o1.observation.stokes().unwrap().last_ohmic_heat
        + o2.observation.stokes().unwrap().last_ohmic_heat)
        + o3.observation.stokes().unwrap().last_ohmic_heat;
    assert!(
        naive_sum >= threshold,
        "expected naive sequential f64 sum {naive_sum:e} >= threshold {threshold:e}"
    );
    // Exact BigInt accumulation refuses premature verification and preserves positive deficit.
    assert!(!o3.done);
    assert!(!heat_env.verdict().verified);
    assert!(o3.objective.target_error > 0.0);

    // A 4th step with b4 = 2^-54 adds 8*2^-108 J, pushing the exact sum strictly above threshold.
    let b4 = 2.0_f64.powi(-54);
    let o4 = heat_env
        .step(Action::StokesStep {
            timestep: 0.125,
            induction: [0.0, b4, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert!(o4.is_certified());
    assert!(o4.done);
    assert!(heat_env.verdict().verified);

    // Forked sibling sees the same unrounded boundary and passes on step 4 too.
    let f3 = forked_heat
        .step(Action::StokesStep {
            timestep: 0.125,
            induction: [0.0, b2, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert!(!f3.done && !forked_heat.verdict().verified);
    let f4 = forked_heat
        .step(Action::StokesStep {
            timestep: 0.125,
            induction: [0.0, b4, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert!(f4.done && forked_heat.verdict().verified);

    // Reset clears exact accumulator back to zero.
    let reset_obs = heat_env.reset().unwrap();
    assert_eq!(reset_obs.stokes().unwrap().cumulative_ohmic_heat, 0.0);
    let r1 = heat_env
        .step(Action::StokesStep {
            timestep: 0.125,
            induction: [0.0, b2, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert!(!r1.done && !heat_env.verdict().verified);

    // 2. Exact single-rounded initial kinetic energy preserves subnormal totals and matches
    // Navier's exact `receipt.energy.kinetic_before` bit-for-bit.
    let mut sub_task =
        TaskSpec::generate(TaskKind::StokesShearControl, Difficulty::Easy, 7).unwrap();
    let tiny_u = 2.0_f64.powi(-539);
    assert_eq!(tiny_u * tiny_u, 0.0, "naive squaring underflows to zero");
    if let TaskPhysics::PeriodicStokes {
        ref mut initial_velocity,
        ..
    } = sub_task.physics
    {
        *initial_velocity = uniform_x(tiny_u);
    }
    let sub_env = RlvrEnv::new(sub_task.clone()).unwrap();
    let expected_sub_ke = f64::from_bits(2); // 2 * 2^-1074 = 2^-1073 J
    let obs_ke = sub_env
        .observation()
        .unwrap()
        .stokes()
        .unwrap()
        .kinetic_energy;
    assert_eq!(obs_ke.to_bits(), expected_sub_ke.to_bits());

    let TaskPhysics::PeriodicStokes {
        limits: sub_limits, ..
    } = sub_task.physics
    else {
        unreachable!()
    };
    let mut direct_state = OwnedMhdState::new(
        std::sync::Arc::clone(sub_env.periodic_model().unwrap()),
        uniform_x(tiny_u),
        0.0,
        sub_limits.fluid.divergence,
    )
    .unwrap();
    let direct_receipt = direct_state
        .advance_with_induction(0.125, [0.0; 3], sub_limits, &mut StepBudget::new(1_000_000))
        .unwrap();
    assert_eq!(
        obs_ke.to_bits(),
        direct_receipt.energy.kinetic_before.to_bits()
    );

    // 3. Outward `energy_balance_ceiling` is exposed on CertificateRecord and drives `worst_certified_error`.
    // Construct a step with nonzero exact balance whose magnitude_ceiling >= |balance|.
    let mut ceil_env =
        RlvrEnv::from_seed(TaskKind::StokesShearControl, Difficulty::Hard, 19).unwrap();
    let ceil_out = ceil_env
        .step(Action::StokesStep {
            timestep: 0.1,
            induction: [0.55, 0.55, 0.55],
            anderson_depth: 4,
        })
        .unwrap();
    assert!(ceil_out.is_certified());
    let CertificateRecord::StokesCoupledEnergy {
        energy_balance_joules,
        energy_balance_ceiling_joules,
        ..
    } = ceil_out.gates.certificate.unwrap()
    else {
        unreachable!()
    };
    assert!(energy_balance_ceiling_joules >= energy_balance_joules.abs());
    assert_eq!(
        ceil_env.verdict().worst_certified_error,
        energy_balance_ceiling_joules
    );
    // Verify a subnormal/below-half-ULP exact balance where nearest-even balance rounds to 0.0
    // while `energy_balance_ceiling` stays strictly positive and is recorded in `worst_certified_error`.
    let mut sub_ceil_task =
        TaskSpec::generate(TaskKind::StokesShearControl, Difficulty::Easy, 7).unwrap();
    if let TaskPhysics::PeriodicStokes {
        ref mut initial_velocity,
        ..
    } = sub_ceil_task.physics
    {
        *initial_velocity = uniform_x(1.0);
    }
    let mut sub_ceil_env = RlvrEnv::new(sub_ceil_task).unwrap();
    let sub_ceil_out = sub_ceil_env
        .step(Action::StokesStep {
            timestep: 0.125,
            induction: [0.0, 2.0_f64.powi(-30), 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert!(sub_ceil_out.is_certified());
    let CertificateRecord::StokesCoupledEnergy {
        energy_balance_joules: sb_bal,
        energy_balance_ceiling_joules: sb_ceil,
        ..
    } = sub_ceil_out.gates.certificate.unwrap()
    else {
        unreachable!()
    };
    assert!(sb_ceil >= sb_bal.abs());
    assert_eq!(sub_ceil_env.verdict().worst_certified_error, sb_ceil);

    // 4. BudgetExhausted reports `requested: None` honestly for both initial preflight and later trial exhaustion.
    let mut one_credit_task =
        TaskSpec::generate(TaskKind::StokesShearControl, Difficulty::Easy, 7).unwrap();
    one_credit_task.budget_credits = 1;
    let mut one_credit_env = RlvrEnv::new(one_credit_task).unwrap();
    let b_out = one_credit_env
        .step(Action::StokesStep {
            timestep: 0.1,
            induction: [0.0, 1.0, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert_eq!(b_out.verdict, VerdictKind::BudgetExhausted);
    assert_eq!(
        b_out.refusal,
        Some(RefusalReason::BudgetExhausted {
            requested: None,
            remaining: 1,
        })
    );
    assert!(b_out.done);

    // Subsequent trial exhaustion: enough credits for 1 trial but not 2 on a strongly coupled step.
    let mut probe_env =
        RlvrEnv::from_seed(TaskKind::StokesShearControl, Difficulty::Easy, 7).unwrap();
    let probe_step = probe_env
        .step(Action::StokesStep {
            timestep: 0.1,
            induction: [0.0, 1.0, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    let one_step_credits = probe_step.objective.work_credits;
    let mut mid_budget_task =
        TaskSpec::generate(TaskKind::StokesShearControl, Difficulty::Easy, 7).unwrap();
    mid_budget_task.budget_credits = one_step_credits + 1;
    let mut mid_budget_env = RlvrEnv::new(mid_budget_task).unwrap();
    let first_ok = mid_budget_env
        .step(Action::StokesStep {
            timestep: 0.1,
            induction: [0.0, 1.0, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert!(first_ok.is_certified());
    assert!(!first_ok.done);
    let second_oom = mid_budget_env
        .step(Action::StokesStep {
            timestep: 0.1,
            induction: [0.0, 1.0, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert_eq!(second_oom.verdict, VerdictKind::BudgetExhausted);
    assert_eq!(
        second_oom.refusal,
        Some(RefusalReason::BudgetExhausted {
            requested: None,
            remaining: 1,
        })
    );
    assert!(second_oom.done);

    // 5. Typed Stokes refusal variants and truthful GateReport flags across frozen-load and endpoint failures.
    let (v_coup, r_coup, g_coup) = map_periodic_error(
        Error::Coupling {
            iterations: 3,
            momentum: 0.25,
        },
        50,
    )
    .unwrap();
    assert_eq!(v_coup, VerdictKind::Inconclusive);
    assert_eq!(
        r_coup,
        RefusalReason::CouplingDidNotConverge {
            iterations: 3,
            momentum_residual: 0.25,
        }
    );
    assert!(g_coup.budget_ok && !g_coup.faraday_ok && !g_coup.divergence_ok && !g_coup.energy_ok);

    let (v_pot, r_pot, g_pot) = map_periodic_error(
        Error::Potential(max::SolveError::Nonconvergence {
            iterations: 12,
            residual_amperes: 1e-4,
        }),
        50,
    )
    .unwrap();
    assert_eq!(v_pot, VerdictKind::Inconclusive);
    assert_eq!(
        r_pot,
        RefusalReason::ElectricPotentialDidNotConverge {
            iterations: 12,
            residual_amperes: 1e-4,
        }
    );
    assert!(g_pot.budget_ok && !g_pot.faraday_ok && !g_pot.divergence_ok);

    let (v_wb, r_wb, g_wb) = map_periodic_error(
        Error::Fluid(Stokes3Error::Diagnostic {
            quantity: Stokes3Quantity::WorkBalance,
            actual: 1e-6,
            limit: 1e-9,
        }),
        50,
    )
    .unwrap();
    assert_eq!(v_wb, VerdictKind::Refuted);
    assert_eq!(
        r_wb,
        RefusalReason::FluidWorkBalanceExceeded {
            defect: 1e-6,
            limit: 1e-9,
        }
    );
    assert!(g_wb.budget_ok && !g_wb.faraday_ok && !g_wb.divergence_ok && !g_wb.energy_ok);

    let (v_en, r_en, g_en) = map_periodic_error(
        Error::Energy {
            check: EnergyCheck::Step,
            joules: -2e-8,
            limit: 1e-9,
        },
        50,
    )
    .unwrap();
    assert_eq!(v_en, VerdictKind::Refuted);
    assert_eq!(
        r_en,
        RefusalReason::EnergyBalanceExceeded {
            defect: 2e-8,
            limit: 1e-9,
        }
    );
    assert!(g_en.budget_ok && g_en.faraday_ok && g_en.divergence_ok && !g_en.energy_ok);

    // Live CouplingDidNotConverge refusal when coupling_iterations = 1 on strong transverse induction.
    let mut tight_coup_task =
        TaskSpec::generate(TaskKind::StokesShearControl, Difficulty::Easy, 7).unwrap();
    if let TaskPhysics::PeriodicStokes { ref mut limits, .. } = tight_coup_task.physics {
        limits.coupling_iterations = NonZeroU32::new(1).unwrap();
    }
    let mut tight_coup_env = RlvrEnv::new(tight_coup_task).unwrap();
    let coup_out = tight_coup_env
        .step(Action::StokesStep {
            timestep: 0.2,
            induction: [0.0, 1.5, 0.0],
            anderson_depth: 0,
        })
        .unwrap();
    assert_eq!(coup_out.verdict, VerdictKind::Inconclusive);
    assert!(matches!(
        coup_out.refusal,
        Some(RefusalReason::CouplingDidNotConverge { iterations: 1, .. })
    ));
    assert_eq!(coup_out.observation.step, 0);
}

#[test]
fn split_safe_benchmark_suite_and_strict_json_agent_interface() {
    use std::collections::BTreeSet;

    use super::{
        BenchmarkSuite, EvalSplit, MAX_JSON_BYTES, MAX_JSON_DEPTH, MAX_SUITE_EPISODES,
        SuiteTaskSpec, derive_split_seed,
    };

    // 1. Split-derived seeds are deterministic and mathematically disjoint across splits
    // (top 2 bits encode the split tag directly), with no collisions across the full suite index range.
    let mut seen = BTreeSet::new();
    for split in [EvalSplit::Train, EvalSplit::Validation, EvalSplit::Test] {
        let expected_top = match split {
            EvalSplit::Train => 0u64,
            EvalSplit::Validation => 1u64,
            EvalSplit::Test => 2u64,
        };
        for kind_tag in 0u8..5 {
            let kind = TaskKind::from_tag(kind_tag).unwrap();
            for diff in [Difficulty::Easy, Difficulty::Medium, Difficulty::Hard] {
                for index in 0u64..4 {
                    let s1 = derive_split_seed(split, kind, diff, index);
                    let s2 = derive_split_seed(split, kind, diff, index);
                    assert_eq!(s1, s2);
                    assert_eq!(s1 >> 62, expected_top);
                    assert!(
                        seen.insert(s1),
                        "seed collision across ({split:?}, {kind:?}, {diff:?}, {index})"
                    );
                }
            }
        }
    }

    // 2. BenchmarkSuite::new enforces non-empty, positive counts, uniqueness, and MAX_SUITE_EPISODES.
    assert!(matches!(
        BenchmarkSuite::new(EvalSplit::Test, Vec::new()),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        BenchmarkSuite::new(
            EvalSplit::Test,
            vec![SuiteTaskSpec {
                kind: TaskKind::AdaptiveWhistler,
                difficulty: Difficulty::Easy,
                count: 0,
            }],
        ),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        BenchmarkSuite::new(
            EvalSplit::Test,
            vec![
                SuiteTaskSpec {
                    kind: TaskKind::AdaptiveWhistler,
                    difficulty: Difficulty::Easy,
                    count: 1,
                },
                SuiteTaskSpec {
                    kind: TaskKind::AdaptiveWhistler,
                    difficulty: Difficulty::Easy,
                    count: 2,
                },
            ],
        ),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        BenchmarkSuite::new(
            EvalSplit::Test,
            vec![SuiteTaskSpec {
                kind: TaskKind::AdaptiveWhistler,
                difficulty: Difficulty::Easy,
                count: MAX_SUITE_EPISODES + 1,
            }],
        ),
        Err(RlvrError::InvalidTask)
    ));

    // 3. End-to-end BenchmarkSuite evaluation across all 5 task families on EvalSplit::Test.
    let suite = BenchmarkSuite::all_families(EvalSplit::Test, Difficulty::Easy, 1).unwrap();
    assert_eq!(suite.total_episodes(), 5);
    let policy = |env: &RlvrEnv, obs: &super::Observation| -> Action {
        match &env.task().goal {
            TaskGoal::AdaptiveWhistler { background_k, .. } => Action::AdaptiveStep {
                timestep: 0.01,
                solver: SolverProposal::NewtonBackground {
                    krylov_dim: 4,
                    background_k: *background_k,
                },
                relaxation: 1.0,
            },
            TaskGoal::ResistiveControl {
                target_energy_lo,
                max_emf_amplitude,
                ..
            } => {
                let energy = obs.hall_diagnostics().unwrap().fluctuation_energy;
                let drives = if energy < *target_energy_lo {
                    let amp = *max_emf_amplitude * 0.9;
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
                    timestep: 0.04,
                    solver: SolverProposal::Anderson { depth: 4 },
                    relaxation: 1.0,
                    drives,
                }
            }
            TaskGoal::BranchWitnessSynthesis { .. } => Action::BranchWitness {
                slabs: 4,
                attach_point: true,
            },
            TaskGoal::MaterialWaveDesign {
                target_reciprocal, ..
            } => {
                let n = target_reciprocal.len();
                let harmonic = (0..n)
                    .map(|i| {
                        2.0 / f64::from(target_reciprocal[(i + n - 1) % n] + target_reciprocal[i])
                    })
                    .collect();
                Action::MaterialProfile {
                    hall_coefficients: harmonic,
                    timestep: 0.015625,
                }
            }
            TaskGoal::StokesShearControl { .. } => Action::StokesStep {
                timestep: 0.15,
                induction: [0.0, 1.0, 0.0],
                anderson_depth: 2,
            },
        }
    };

    let report1 = suite.evaluate(policy).unwrap();
    let report2 = suite.evaluate(policy).unwrap();
    assert_eq!(report1, report2);
    assert_eq!(report1.total_episodes, 5);
    assert_eq!(report1.verified_episodes, 5);
    assert_eq!(report1.pass_rate, 1.0);
    assert_eq!(report1.families.len(), 5);
    assert_eq!(report1.episodes.len(), 5);

    // Different split yields distinct aggregate digest.
    let val_suite =
        BenchmarkSuite::all_families(EvalSplit::Validation, Difficulty::Easy, 1).unwrap();
    let val_report = val_suite.evaluate(policy).unwrap();
    assert_ne!(val_report.suite_digest, report1.suite_digest);

    // Regression: cancelling on the final attempted step must be rejected with CancelledTranscript
    // rather than producing a deterministic-looking SuiteReport digest.
    let cancel_suite = BenchmarkSuite::new(
        EvalSplit::Test,
        vec![SuiteTaskSpec {
            kind: TaskKind::BranchWitnessSynthesis,
            difficulty: Difficulty::Easy,
            count: 1,
        }],
    )
    .unwrap();
    let mut step_num = 0usize;
    let cancel_res = cancel_suite.evaluate(|env, _obs| {
        step_num += 1;
        if step_num == env.task().max_steps as usize {
            env.cancel_token().cancel();
        }
        Action::BranchWitness {
            slabs: 0,
            attach_point: false,
        }
    });
    assert!(matches!(cancel_res, Err(RlvrError::CancelledTranscript)));

    // Policy panics in chunk 0 (caller thread), spawned worker chunks, and single-worker mode
    // all return WorkerPanicked consistently without unwinding out of evaluate_parallel.
    let panic_suite = BenchmarkSuite::new(
        EvalSplit::Test,
        vec![SuiteTaskSpec {
            kind: TaskKind::BranchWitnessSynthesis,
            difficulty: Difficulty::Easy,
            count: 4,
        }],
    )
    .unwrap();
    let seed0 = super::derive_split_seed(
        EvalSplit::Test,
        TaskKind::BranchWitnessSynthesis,
        Difficulty::Easy,
        0,
    );
    let seed3 = super::derive_split_seed(
        EvalSplit::Test,
        TaskKind::BranchWitnessSynthesis,
        Difficulty::Easy,
        3,
    );
    for target_seed in [seed0, seed3] {
        for threads in [1usize, 2usize] {
            let panic_res = panic_suite.evaluate_parallel(threads, |env, _obs| {
                if env.task().seed == target_seed {
                    panic!("deliberate policy panic");
                }
                Action::BranchWitness {
                    slabs: 4,
                    attach_point: true,
                }
            });
            assert!(
                matches!(panic_res, Err(RlvrError::WorkerPanicked)),
                "expected WorkerPanicked for target_seed={target_seed} threads={threads}, got {panic_res:?}"
            );
        }
    }

    // 4. JSON serialization for SuiteReport, Observation, StepOutcome, EpisodeVerdict, and Action.
    let suite_json = report1.to_json().unwrap();
    assert!(suite_json.contains("\"split\":\"test\""));
    assert!(suite_json.contains("\"stokes_shear_control\""));
    assert!(suite_json.contains(&report1.suite_digest.to_hex()));

    let mut hall_env = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 7).unwrap();
    let hall_obs_json = hall_env.observation().unwrap().to_json().unwrap();
    assert!(hall_obs_json.contains("\"kind\":\"hall_ct\""));
    let hall_step = hall_env
        .step(
            Action::from_json(
                r#"{"relaxation":1,"solver":{"background_k":0.25,"kind":"newton_background","krylov_dim":4},"timestep":0.01,"kind":"adaptive_step"}"#,
            )
            .unwrap(),
        )
        .unwrap();
    let hall_step_json = hall_step.to_json().unwrap();
    assert!(hall_step_json.contains("\"verdict\":\"certified\""));
    assert!(hall_step_json.contains("\"pure_hall_temporal_and_frozen\""));

    let mut stokes_env =
        RlvrEnv::from_seed(TaskKind::StokesShearControl, Difficulty::Easy, 7).unwrap();
    let stokes_obs_json = stokes_env.observation().unwrap().to_json().unwrap();
    assert!(stokes_obs_json.contains("\"kind\":\"stokes\""));
    // Reordered keys + unicode escape for "kind".
    let parsed_stokes = Action::from_json(
        r#"{"anderson_depth":2,"induction":[0,1.0,0],"\u006b\u0069\u006e\u0064":"stokes_step","timestep":0.15}"#,
    )
    .unwrap();
    let stokes_out = stokes_env.step(parsed_stokes).unwrap();
    assert!(stokes_out.is_certified());
    let stokes_out_json = stokes_out.to_json().unwrap();
    assert!(stokes_out_json.contains("\"stokes_coupled_energy\""));
    assert!(stokes_out_json.contains("\"energy_balance_ceiling_joules\""));
    let verdict_json = stokes_env.verdict().to_json().unwrap();
    assert!(verdict_json.contains(&stokes_env.verdict().transcript_digest.to_hex()));

    // Extreme finite floats (subnormal min and f64::MAX) round-trip compactly with exact
    // binary64 bits; negative zero canonicalizes to +0.0.
    let extreme_action = Action::StokesStep {
        timestep: f64::from_bits(1),
        induction: [f64::MAX, -f64::MIN_POSITIVE, -0.0],
        anderson_depth: 0,
    };
    let extreme_json = extreme_action.to_json().unwrap();
    assert!(extreme_json.len() < 160);
    let extreme_rt = Action::from_json(&extreme_json).unwrap();
    assert_eq!(extreme_rt, extreme_action);
    let Action::StokesStep {
        timestep: rt_dt,
        induction: rt_b,
        anderson_depth: rt_d,
    } = extreme_rt
    else {
        unreachable!()
    };
    assert_eq!(rt_dt.to_bits(), 1);
    assert_eq!(rt_b[0].to_bits(), f64::MAX.to_bits());
    assert_eq!(rt_b[1].to_bits(), (-f64::MIN_POSITIVE).to_bits());
    assert_eq!(rt_b[2].to_bits(), 0.0_f64.to_bits());
    assert_eq!(rt_d, 0);

    // Nonfinite floats fail to serialize rather than emitting invalid JSON.
    let nan_action = Action::StokesStep {
        timestep: f64::NAN,
        induction: [0.0; 3],
        anderson_depth: 0,
    };
    assert!(matches!(
        nan_action.to_json(),
        Err(RlvrError::InvalidJson(_))
    ));

    // Strict trust-boundary rejections in Action::from_json.
    let invalid_cases = [
        "",
        r#"{"kind":"branch_witness","slabs":4,"attach_point":true} trailing"#,
        r#"{"kind":"branch_witness","slabs":4,"slabs":4,"attach_point":true}"#,
        r#"{"kind":"branch_witness","slabs":4,"attach_point":true,"extra":1}"#,
        r#"{"kind":"branch_witness","slabs":4}"#,
        r#"{"kind":"branch_witness","slabs":4.0,"attach_point":true}"#,
        r#"{"kind":"branch_witness","slabs":1e1,"attach_point":true}"#,
        r#"{"kind":"branch_witness","slabs":-1,"attach_point":true}"#,
        r#"{"kind":"branch_witness","slabs":04,"attach_point":true}"#,
        r#"{"kind":"branch_witness","slabs":4,"attach_point":true,}"#,
        r#"{"kind":"stokes_step","timestep":1e400,"induction":[0,0,0],"anderson_depth":0}"#,
        r#"{"kind":"stokes_step","timestep":0.1,"induction":[0,0],"anderson_depth":0}"#,
        r#"{"kind":"stokes_step","timestep":0.1,"induction":[0,0,0],"anderson_depth":256}"#,
        r#"{"kind":"unknown_kind"}"#,
        r#"{"kind":"\uD800"}"#,
        "{\"kind\":\"branch_witness\n\"}",
    ];
    for case in invalid_cases {
        assert!(
            matches!(Action::from_json(case), Err(RlvrError::InvalidJson(_))),
            "expected InvalidJson for {case:?}"
        );
    }

    // Hard byte-length, depth, and array-cap rejections.
    let too_big_json = " ".repeat(MAX_JSON_BYTES + 1);
    assert!(matches!(
        Action::from_json(&too_big_json),
        Err(RlvrError::InvalidJson(_))
    ));
    let too_deep = format!(
        "{}{}",
        "[".repeat(MAX_JSON_DEPTH + 2),
        "]".repeat(MAX_JSON_DEPTH + 2)
    );
    assert!(matches!(
        Action::from_json(&too_deep),
        Err(RlvrError::InvalidJson(_))
    ));
    let too_many_cells = format!(
        "{{\"kind\":\"material_profile\",\"timestep\":0.01,\"hall_coefficients\":[{}]}}",
        ["0.5"; MAX_DESIGN_CELLS + 1].join(",")
    );
    assert!(matches!(
        Action::from_json(&too_many_cells),
        Err(RlvrError::ActionTooLarge)
    ));
    let too_many_drives = format!(
        "{{\"kind\":\"driven_step\",\"timestep\":0.01,\"solver\":{{\"kind\":\"picard\"}},\"relaxation\":1,\"drives\":[{}]}}",
        ["{\"axis\":0,\"wavevector\":[1,0,0],\"amplitude\":0.1,\"phase_rad\":0}";
            MAX_COIL_DRIVES + 1]
            .join(",")
    );
    assert!(matches!(
        Action::from_json(&too_many_drives),
        Err(RlvrError::ActionTooLarge)
    ));
}

#[test]
fn dense_features_normalized_actions_and_reference_baselines() {
    use super::{
        BaselinePolicy, BenchmarkSuite, EvalSplit, HALL_CT_FEATURE_DIM, STOKES_FEATURE_DIM,
        action_space_spec, decode_normalized_action, feature_schema,
    };

    // 1. Feature schema and feature vector dimensions + finiteness across all 5 task families.
    for kind_tag in 0u8..5 {
        let kind = TaskKind::from_tag(kind_tag).unwrap();
        let schema = feature_schema(kind);
        assert_eq!(schema.names.len(), schema.dim);
        let expected_dim = if kind == TaskKind::StokesShearControl {
            STOKES_FEATURE_DIM
        } else {
            HALL_CT_FEATURE_DIM
        };
        assert_eq!(schema.dim, expected_dim);

        let env = RlvrEnv::from_seed(kind, Difficulty::Easy, 7).unwrap();
        let obs = env.observation().unwrap();
        let vec = obs.to_feature_vector(env.task()).unwrap();
        assert_eq!(vec.len(), schema.dim);
        assert!(vec.iter().all(|v| v.is_finite()));

        // ActionSpaceSpec matches decode_normalized_action dimension and accepts zero vector cleanly.
        let aspec = action_space_spec(env.task()).unwrap();
        assert_eq!(aspec.names.len(), aspec.dim);
        let zero_action = decode_normalized_action(env.task(), &vec![0.0; aspec.dim]).unwrap();
        assert!(zero_action.check_resource_caps().is_ok());
        assert!(zero_action.validate_structural().is_ok());

        // Reject wrong length, out-of-range, and nonfinite coordinates.
        assert!(matches!(
            decode_normalized_action(env.task(), &vec![0.0; aspec.dim + 1]),
            Err(RlvrError::InvalidActionVector(_))
        ));
        let mut oob = vec![0.0; aspec.dim];
        oob[0] = 1.0001;
        assert!(matches!(
            decode_normalized_action(env.task(), &oob),
            Err(RlvrError::InvalidActionVector(_))
        ));
        oob[0] = f64::NAN;
        assert!(matches!(
            decode_normalized_action(env.task(), &oob),
            Err(RlvrError::InvalidActionVector(_))
        ));
    }

    // Cross-backend observation/task mismatch fails closed.
    let hall_env = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 1).unwrap();
    let stokes_env = RlvrEnv::from_seed(TaskKind::StokesShearControl, Difficulty::Easy, 1).unwrap();
    let hall_obs = hall_env.observation().unwrap();
    let stokes_obs = stokes_env.observation().unwrap();
    assert!(matches!(
        hall_obs.to_feature_vector(stokes_env.task()),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        stokes_obs.to_feature_vector(hall_env.task()),
        Err(RlvrError::InvalidTask)
    ));

    // 2. Calibrated HeuristicClosedLoop baseline solves all 5 families on Easy and Medium,
    // while ZeroControl fails non-trivial active control / material design tasks.
    let easy_suite = BenchmarkSuite::all_families(EvalSplit::Test, Difficulty::Easy, 1).unwrap();
    let heur_easy = easy_suite
        .evaluate(|env, obs| BaselinePolicy::HeuristicClosedLoop.act(env, obs))
        .unwrap();
    assert_eq!(
        heur_easy.verified_episodes, heur_easy.total_episodes,
        "HeuristicClosedLoop Easy failures: {:?}",
        heur_easy.episodes
    );
    assert_eq!(heur_easy.pass_rate, 1.0);

    let zero_easy = easy_suite
        .evaluate(|env, obs| BaselinePolicy::ZeroControl.act(env, obs))
        .unwrap();
    assert!(
        zero_easy.verified_episodes < heur_easy.verified_episodes,
        "ZeroControl should underperform HeuristicClosedLoop"
    );
    // Specifically verify ZeroControl cannot solve StokesShearControl (0 Ohmic heat).
    let stokes_zero = zero_easy
        .episodes
        .iter()
        .find(|e| e.kind == TaskKind::StokesShearControl)
        .unwrap();
    assert!(!stokes_zero.verdict.verified);

    // Medium tier check across all 5 families.
    let med_suite =
        BenchmarkSuite::all_families(EvalSplit::Validation, Difficulty::Medium, 1).unwrap();
    let heur_med = med_suite
        .evaluate(|env, obs| BaselinePolicy::HeuristicClosedLoop.act(env, obs))
        .unwrap();
    assert_eq!(
        heur_med.verified_episodes, heur_med.total_episodes,
        "HeuristicClosedLoop Medium failures: {:?}",
        heur_med.episodes
    );

    // 3. Regression: short-horizon ResistiveControl and StokesShearControl cap decoded timestep
    // by min(max_timestep, horizon_time) so reset steps never exceed horizon_time.
    let mut short_res =
        TaskSpec::generate(TaskKind::ResistiveControl, Difficulty::Easy, 2).unwrap();
    if let TaskGoal::ResistiveControl {
        ref mut horizon_time,
        ref mut max_timestep,
        ..
    } = short_res.goal
    {
        *max_timestep = 0.05;
        *horizon_time = 0.001;
    }
    let res_spec = action_space_spec(&short_res).unwrap();
    let res_act = decode_normalized_action(&short_res, &vec![1.0; res_spec.dim]).unwrap();
    match res_act {
        Action::DrivenStep { timestep, .. } => assert!(timestep > 0.0 && timestep <= 0.001),
        other => panic!("unexpected action: {other:?}"),
    }
    let mut short_res_env = RlvrEnv::new(short_res).unwrap();
    let short_res_out = short_res_env.step(res_act).unwrap();
    assert_ne!(short_res_out.verdict, VerdictKind::InvalidAction);

    let mut short_stokes =
        TaskSpec::generate(TaskKind::StokesShearControl, Difficulty::Easy, 7).unwrap();
    if let TaskGoal::StokesShearControl {
        ref mut horizon_time,
        ref mut max_timestep,
        ..
    } = short_stokes.goal
    {
        *max_timestep = 0.25;
        *horizon_time = 0.005;
    }
    let stokes_spec = action_space_spec(&short_stokes).unwrap();
    let stokes_act = decode_normalized_action(&short_stokes, &vec![1.0; stokes_spec.dim]).unwrap();
    match stokes_act {
        Action::StokesStep { timestep, .. } => assert!(timestep > 0.0 && timestep <= 0.005),
        other => panic!("unexpected action: {other:?}"),
    }
    let mut short_stokes_env = RlvrEnv::new(short_stokes).unwrap();
    let short_stokes_out = short_stokes_env.step(stokes_act).unwrap();
    assert_ne!(short_stokes_out.verdict, VerdictKind::InvalidAction);

    // 4. Regression: nonfinite Hall payload fields (including diagnostics.time, mode.phase_rad,
    // and entries beyond truncation limits) are rejected fail-closed by to_feature_vector.
    let hall_task = hall_env.task();
    let mut bad_time = hall_obs.clone();
    if let super::ObservationPayload::HallCt {
        ref mut diagnostics,
        ..
    } = bad_time.payload
    {
        diagnostics.time = f64::NAN;
    }
    assert!(matches!(
        bad_time.to_feature_vector(hall_task),
        Err(RlvrError::InvalidTask)
    ));

    let mut bad_phase = hall_obs.clone();
    if let super::ObservationPayload::HallCt {
        ref mut spectrum, ..
    } = bad_phase.payload
    {
        spectrum.dominant_modes[0].phase_rad = f64::INFINITY;
    }
    assert!(matches!(
        bad_phase.to_feature_vector(hall_task),
        Err(RlvrError::InvalidTask)
    ));

    let mut bad_shell_tail = hall_obs.clone();
    if let super::ObservationPayload::HallCt {
        ref mut spectrum, ..
    } = bad_shell_tail.payload
    {
        spectrum.shell_power.resize(12, 0.0);
        spectrum.shell_power[10] = f64::NAN;
    }
    assert!(matches!(
        bad_shell_tail.to_feature_vector(hall_task),
        Err(RlvrError::InvalidTask)
    ));

    let mut bad_mode_tail = hall_obs.clone();
    if let super::ObservationPayload::HallCt {
        ref mut spectrum, ..
    } = bad_mode_tail.payload
    {
        let template = spectrum.dominant_modes[0];
        while spectrum.dominant_modes.len() < 6 {
            spectrum.dominant_modes.push(template);
        }
        spectrum.dominant_modes[5].amplitude = f64::NAN;
    }
    assert!(matches!(
        bad_mode_tail.to_feature_vector(hall_task),
        Err(RlvrError::InvalidTask)
    ));

    // 5. Regression: mismatched task.kind vs task.goal among Hall families fails closed.
    let mut mismatch_task = hall_task.clone();
    mismatch_task.kind = TaskKind::ResistiveControl;
    assert!(matches!(
        action_space_spec(&mismatch_task),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        hall_obs.to_feature_vector(&mismatch_task),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        decode_normalized_action(&mismatch_task, &[0.0; 4]),
        Err(RlvrError::InvalidTask)
    ));

    // 6. Regression: ZeroControl uses overflow-safe f64::midpoint on large MaterialWaveDesign bounds.
    let mut max_mat_task =
        TaskSpec::generate(TaskKind::MaterialWaveDesign, Difficulty::Easy, 9).unwrap();
    if let TaskGoal::MaterialWaveDesign {
        ref mut hall_coeff_bounds,
        ..
    } = max_mat_task.goal
    {
        *hall_coeff_bounds = [f64::MAX, f64::MAX];
    }
    let max_mat_env = RlvrEnv::new(max_mat_task).unwrap();
    let max_mat_obs = max_mat_env.observation().unwrap();
    let zero_mat_act = BaselinePolicy::ZeroControl.act(&max_mat_env, &max_mat_obs);
    assert!(zero_mat_act.validate_structural().is_ok());
    match zero_mat_act {
        Action::MaterialProfile {
            hall_coefficients, ..
        } => {
            assert!(hall_coefficients.iter().all(|&k| k == f64::MAX));
        }
        other => panic!("unexpected action: {other:?}"),
    }
}

#[test]
fn jsonl_protocol_session_handles_lifecycle_batch_transcript_and_adversarial_inputs() {
    use super::{MAX_PROTOCOL_LINE_BYTES, RlvrSession};

    let mut sess = RlvrSession::new();
    assert!(sess.is_empty());

    // Schema discovery + string/u64 correlation ids.
    let schema_resp = sess.handle_line(r#"{"id":"s0","cmd":"describe_schema"}"#);
    assert!(schema_resp.contains("\"ok\":true"));
    assert!(schema_resp.contains("\"id\":\"s0\""));
    assert!(schema_resp.contains("\"protocol_version\":2"));
    assert!(schema_resp.contains("\"stokes_shear_control\""));
    assert!(
        schema_resp.contains("\"curriculum_create\"") && schema_resp.contains("\"score_group\"")
    );

    // Create via decimal string seed (64-bit precision safe) and query baseline_action.
    let create_resp = sess.handle_line(
        r#"{"id":10,"cmd":"create","kind":"branch_witness_synthesis","difficulty":"easy","seed":"18446744073709551615"}"#,
    );
    assert!(create_resp.contains("\"ok\":true"));
    assert!(create_resp.contains("\"env_id\":1"));
    assert!(create_resp.contains("\"seed_str\":\"18446744073709551615\""));
    assert_eq!(sess.len(), 1);

    let base_act_resp = sess.handle_line(
        r#"{"id":11,"cmd":"baseline_action","env_id":1,"policy":"heuristic_closed_loop"}"#,
    );
    assert!(base_act_resp.contains("\"ok\":true") && base_act_resp.contains("\"branch_witness\""));

    // Fork into 2 siblings, step them in parallel via step_batch, verify deterministic match.
    let fork_resp = sess.handle_line(r#"{"cmd":"fork","env_id":1,"count":2}"#);
    assert!(fork_resp.contains("\"env_ids\":[2,3]"));
    let batch_resp = sess.handle_line(
        r#"{"cmd":"step_batch","env_ids":[2,3],"actions":[{"kind":"branch_witness","slabs":4,"attach_point":true},{"kind":"branch_witness","slabs":4,"attach_point":true}],"max_threads":2}"#,
    );
    assert!(batch_resp.contains("\"ok\":true") && batch_resp.contains("\"verdict\":\"certified\""));

    let v2 = sess.handle_line(r#"{"cmd":"verdict","env_id":2}"#);
    let v3 = sess.handle_line(r#"{"cmd":"verdict","env_id":3}"#);
    assert!(v2.contains("\"verified\":true") && v3.contains("\"verified\":true"));

    // Reset env 2 in place and confirm spent budget and attempted step counters reset cleanly.
    let reset_resp = sess.handle_line(r#"{"cmd":"reset","env_id":2,"include_features":true}"#);
    assert!(reset_resp.contains("\"ok\":true") && reset_resp.contains("\"spent_budget\":0"));
    let v2_after_reset = sess.handle_line(r#"{"cmd":"verdict","env_id":2}"#);
    assert!(
        v2_after_reset.contains("\"steps_attempted\":0")
            && v2_after_reset.contains("\"verified\":false")
    );

    // Export transcript from env 3 and verify it hermetically via verify_transcript.
    let exp = sess.handle_line(r#"{"cmd":"export_transcript","env_id":3}"#);
    assert!(exp.contains("\"ok\":true"));
    let marker = "\"transcript_hex\":\"";
    let start = exp.find(marker).unwrap() + marker.len();
    let end = exp[start..].find('"').unwrap() + start;
    let hex = &exp[start..end];
    let ver = sess.handle_line(&format!(
        "{{\"cmd\":\"verify_transcript\",\"transcript_hex\":\"{hex}\"}}"
    ));
    assert!(ver.contains("\"ok\":true") && ver.contains("\"verified\":true"));

    // Reject duplicate env_ids in step_batch atomically without losing any live envs.
    let dup = sess.handle_line(
        r#"{"cmd":"step_batch","env_ids":[1,1],"actions":[{"kind":"branch_witness","slabs":4,"attach_point":true},{"kind":"branch_witness","slabs":4,"attach_point":true}]}"#,
    );
    assert!(dup.contains("\"ok\":false") && dup.contains("duplicate_env_id"));
    assert_eq!(sess.len(), 3);

    // Reject ambiguous seed/split, leading-zero decimal seed string, unknown fields, unknown env, odd hex, oversized line.
    let bad_lines = [
        r#"{"cmd":"create","kind":"adaptive_whistler","difficulty":"easy","seed":1,"split":"test","index":0}"#,
        r#"{"cmd":"create","kind":"adaptive_whistler","difficulty":"easy","seed":"007"}"#,
        r#"{"cmd":"list_envs","unexpected":1}"#,
        r#"{"cmd":"verdict","env_id":999}"#,
        r#"{"cmd":"step","env_id":1}"#,
        r#"{"cmd":"step","env_id":1,"action":{"kind":"branch_witness","slabs":4,"attach_point":true},"normalized_action":[0,0]}"#,
        r#"{"cmd":"verify_transcript","transcript_hex":"abc"}"#,
        r#"{"cmd":"verify_transcript","transcript_hex":"zzzz"}"#,
        r#"{"cmd":"unknown_cmd"}"#,
        r#"{"cmd":"fork","env_id":1,"count":0}"#,
    ];
    for line in bad_lines {
        let resp = sess.handle_line(line);
        assert!(
            resp.contains("\"ok\":false"),
            "expected error for {line}, got {resp}"
        );
    }
    let oversized = " ".repeat(MAX_PROTOCOL_LINE_BYTES + 1);
    assert!(sess.handle_line(&oversized).contains("line_too_long"));

    // Close all environments cleanly.
    for id in [1, 2, 3] {
        let resp = sess.handle_line(&format!("{{\"cmd\":\"close\",\"env_id\":{id}}}"));
        assert!(resp.contains("\"ok\":true"));
    }
    assert!(sess.is_empty());

    // Regression: terminated episodes reject further steps with episode_done so post-termination
    // submissions cannot bloat transcripts past the verify_transcript line cap, and max-step
    // full-size MaterialProfile transcripts round-trip through export_transcript -> verify_transcript.
    let m_create = sess.handle_line(
        r#"{"cmd":"create","kind":"material_wave_design","difficulty":"hard","seed":7}"#,
    );
    assert!(m_create.contains("\"ok\":true"));
    let mat_id = 4u64;
    let big_profile_action = format!(
        "{{\"kind\":\"material_profile\",\"timestep\":0.01,\"hall_coefficients\":[{}]}}",
        ["0.5"; MAX_DESIGN_CELLS].join(",")
    );
    // Hard MaterialWaveDesign has max_steps = 12; submit 12 refused max-size profiles to reach done.
    for _ in 0..12 {
        let step_resp = sess.handle_line(&format!(
            "{{\"cmd\":\"step\",\"env_id\":{mat_id},\"action\":{big_profile_action}}}"
        ));
        assert!(step_resp.contains("\"ok\":true"));
    }
    // 13th step after termination is rejected cleanly as episode_done without growing transcript.
    let post_done = sess.handle_line(&format!(
        "{{\"cmd\":\"step\",\"env_id\":{mat_id},\"action\":{big_profile_action}}}"
    ));
    assert!(post_done.contains("\"ok\":false") && post_done.contains("\"kind\":\"episode_done\""));
    let exp_big = sess.handle_line(&format!(
        "{{\"cmd\":\"export_transcript\",\"env_id\":{mat_id}}}"
    ));
    assert!(exp_big.contains("\"ok\":true"));
    let b_start = exp_big.find(marker).unwrap() + marker.len();
    let b_end = exp_big[b_start..].find('"').unwrap() + b_start;
    let big_hex = &exp_big[b_start..b_end];
    let ver_big = sess.handle_line(&format!(
        "{{\"cmd\":\"verify_transcript\",\"transcript_hex\":\"{big_hex}\"}}"
    ));
    assert!(
        ver_big.contains("\"ok\":true") && ver_big.contains("\"steps_attempted\":12"),
        "expected verify_transcript success, got: {ver_big}"
    );
    assert!(
        sess.handle_line(&format!("{{\"cmd\":\"close\",\"env_id\":{mat_id}}}"))
            .contains("\"ok\":true")
    );

    // Mixed-action, reversed-ID step_batch produces bit-identical JSON responses for max_threads=1 vs 3.
    let mut seq_sess = RlvrSession::new();
    let mut par_sess = RlvrSession::new();
    for s in [&mut seq_sess, &mut par_sess] {
        assert!(
            s.handle_line(
                r#"{"cmd":"create","kind":"stokes_shear_control","difficulty":"easy","seed":9}"#
            )
            .contains("\"env_id\":1")
        );
        assert!(
            s.handle_line(r#"{"cmd":"fork","env_id":1,"count":2}"#)
                .contains("\"env_ids\":[2,3]")
        );
    }
    let mixed_seq = seq_sess.handle_line(
        r#"{"cmd":"step_batch","env_ids":[3,1,2],"actions":[{"kind":"stokes_step","timestep":0.15,"induction":[0,1.0,0],"anderson_depth":2},{"kind":"stokes_step","timestep":0.10,"induction":[0,0.5,0],"anderson_depth":0},{"kind":"stokes_step","timestep":0.12,"induction":[0,0.0,0],"anderson_depth":0}],"max_threads":1,"include_features":true}"#,
    );
    let mixed_par = par_sess.handle_line(
        r#"{"cmd":"step_batch","env_ids":[3,1,2],"actions":[{"kind":"stokes_step","timestep":0.15,"induction":[0,1.0,0],"anderson_depth":2},{"kind":"stokes_step","timestep":0.10,"induction":[0,0.5,0],"anderson_depth":0},{"kind":"stokes_step","timestep":0.12,"induction":[0,0.0,0],"anderson_depth":0}],"max_threads":3,"include_features":true}"#,
    );
    assert_eq!(mixed_seq, mixed_par);
    // Verify ordered result attribution: env_id 3 precedes env_id 1 precedes env_id 2.
    let pos3 = mixed_seq.find("\"env_id\":3").unwrap();
    let pos1 = mixed_seq.find("\"env_id\":1").unwrap();
    let pos2 = mixed_seq.find("\"env_id\":2").unwrap();
    assert!(pos3 < pos1 && pos1 < pos2);
}

#[test]
fn parallel_benchmark_suite_and_curriculum_scheduler_invariants() {
    use super::{
        BaselinePolicy, BenchmarkSuite, CurriculumConfig, CurriculumScheduler,
        CurriculumTransition, EpisodeVerdict, EvalSplit, MAX_CURRICULUM_WINDOW, ObjectiveScore,
        SuiteTaskSpec, TranscriptDigest,
    };

    // 1. Parallel BenchmarkSuite matches sequential evaluation bit-for-bit across all 5 families.
    let suite = BenchmarkSuite::all_families(EvalSplit::Test, Difficulty::Easy, 2).unwrap();
    let seq = suite
        .evaluate(|env, obs| BaselinePolicy::HeuristicClosedLoop.act(env, obs))
        .unwrap();
    let par = suite
        .evaluate_parallel(4, |env, obs| {
            BaselinePolicy::HeuristicClosedLoop.act(env, obs)
        })
        .unwrap();
    assert_eq!(seq, par);
    assert_eq!(par.total_episodes, 10);
    assert_eq!(par.verified_episodes, 10);
    assert_eq!(par.pass_rate, 1.0);

    // Parallel evaluation also rejects cancelled episodes with CancelledTranscript.
    let cancel_suite = BenchmarkSuite::new(
        EvalSplit::Test,
        vec![SuiteTaskSpec {
            kind: TaskKind::BranchWitnessSynthesis,
            difficulty: Difficulty::Easy,
            count: 2,
        }],
    )
    .unwrap();
    let cancel_res = cancel_suite.evaluate_parallel(2, |env, _obs| {
        env.cancel_token().cancel();
        Action::BranchWitness {
            slabs: 4,
            attach_point: true,
        }
    });
    assert!(matches!(cancel_res, Err(RlvrError::CancelledTranscript)));

    // Policy panics in chunk 0 (caller thread), spawned worker chunks, and single-worker mode
    // all return WorkerPanicked consistently without unwinding out of evaluate_parallel.
    let panic_suite = BenchmarkSuite::new(
        EvalSplit::Test,
        vec![SuiteTaskSpec {
            kind: TaskKind::BranchWitnessSynthesis,
            difficulty: Difficulty::Easy,
            count: 4,
        }],
    )
    .unwrap();
    let seed0 = super::derive_split_seed(
        EvalSplit::Test,
        TaskKind::BranchWitnessSynthesis,
        Difficulty::Easy,
        0,
    );
    let seed3 = super::derive_split_seed(
        EvalSplit::Test,
        TaskKind::BranchWitnessSynthesis,
        Difficulty::Easy,
        3,
    );
    for target_seed in [seed0, seed3] {
        for threads in [1usize, 2usize] {
            let panic_res = panic_suite.evaluate_parallel(threads, |env, _obs| {
                if env.task().seed == target_seed {
                    panic!("deliberate policy panic");
                }
                Action::BranchWitness {
                    slabs: 4,
                    attach_point: true,
                }
            });
            assert!(
                matches!(panic_res, Err(RlvrError::WorkerPanicked)),
                "expected WorkerPanicked for target_seed={target_seed} threads={threads}, got {panic_res:?}"
            );
        }
    }

    // 2. CurriculumConfig enforces exact integer bounds and hysteresis.
    for bad in [
        CurriculumConfig {
            window_size: 0,
            promote_min_verified: 1,
            demote_max_verified: None,
        },
        CurriculumConfig {
            window_size: MAX_CURRICULUM_WINDOW + 1,
            promote_min_verified: 1,
            demote_max_verified: None,
        },
        CurriculumConfig {
            window_size: 4,
            promote_min_verified: 0,
            demote_max_verified: None,
        },
        CurriculumConfig {
            window_size: 4,
            promote_min_verified: 5,
            demote_max_verified: None,
        },
        CurriculumConfig {
            window_size: 4,
            promote_min_verified: 3,
            demote_max_verified: Some(3),
        },
    ] {
        assert!(matches!(
            CurriculumScheduler::new(EvalSplit::Train, bad),
            Err(RlvrError::InvalidTask)
        ));
    }

    // 3. Full Easy -> Medium -> Hard promotion, hysteresis demotion, seed uniqueness, and JSON export.
    let cfg = CurriculumConfig {
        window_size: 3,
        promote_min_verified: 2,
        demote_max_verified: Some(1),
    };
    let mut sched = CurriculumScheduler::new(EvalSplit::Train, cfg).unwrap();
    let kind = TaskKind::BranchWitnessSynthesis;
    assert_eq!(sched.difficulty(kind), Difficulty::Easy);

    let (d0, i0, s0) = sched.next_episode(kind).unwrap();
    let (d1, i1, s1) = sched.next_episode(kind).unwrap();
    assert_eq!((d0, i0), (Difficulty::Easy, 0));
    assert_eq!((d1, i1), (Difficulty::Easy, 1));
    assert_ne!(s0, s1);

    let dummy_verdict = |verified: bool, verdict: VerdictKind| EpisodeVerdict {
        verified,
        verdict,
        steps_attempted: 1,
        steps_accepted: u64::from(verified),
        steps_refused: u64::from(!verified),
        total_work_credits: 100,
        terminal_objective: ObjectiveScore::default(),
        worst_certified_error: 0.0,
        transcript_digest: TranscriptDigest([0; 32]),
    };

    // Cancelled verdict fails closed without mutating scheduler state.
    assert!(matches!(
        sched.record_outcome(
            kind,
            Difficulty::Easy,
            &dummy_verdict(false, VerdictKind::Cancelled)
        ),
        Err(RlvrError::CancelledTranscript)
    ));
    assert_eq!(sched.status(kind).episodes_recorded, 0);

    // Run real live Easy episodes from next_env and promote Easy -> Medium on 2/3 verified.
    let mut env_a = sched.next_env(kind).unwrap();
    let obs_a = env_a.observation().unwrap();
    let act_a = BaselinePolicy::HeuristicClosedLoop.act(&env_a, &obs_a);
    let _ = env_a.step(act_a).unwrap();
    assert_eq!(
        sched
            .record_outcome(kind, env_a.task().difficulty, &env_a.verdict())
            .unwrap(),
        CurriculumTransition::Unchanged(Difficulty::Easy)
    );
    assert_eq!(
        sched
            .record_outcome(
                kind,
                Difficulty::Easy,
                &dummy_verdict(false, VerdictKind::Refuted),
            )
            .unwrap(),
        CurriculumTransition::Unchanged(Difficulty::Easy)
    );
    assert_eq!(
        sched
            .record_outcome(
                kind,
                Difficulty::Easy,
                &dummy_verdict(true, VerdictKind::Certified),
            )
            .unwrap(),
        CurriculumTransition::Promoted {
            from: Difficulty::Easy,
            to: Difficulty::Medium,
        }
    );
    assert_eq!(sched.status(kind).window_filled, 0);
    assert_eq!(sched.status(kind).promotions, 1);

    // Promote Medium -> Hard.
    assert_eq!(
        sched
            .record_outcome(
                kind,
                Difficulty::Medium,
                &dummy_verdict(true, VerdictKind::Certified),
            )
            .unwrap(),
        CurriculumTransition::Unchanged(Difficulty::Medium)
    );
    assert_eq!(
        sched
            .record_outcome(
                kind,
                Difficulty::Medium,
                &dummy_verdict(true, VerdictKind::Certified),
            )
            .unwrap(),
        CurriculumTransition::Unchanged(Difficulty::Medium)
    );
    assert_eq!(
        sched
            .record_outcome(
                kind,
                Difficulty::Medium,
                &dummy_verdict(false, VerdictKind::Refuted),
            )
            .unwrap(),
        CurriculumTransition::Promoted {
            from: Difficulty::Medium,
            to: Difficulty::Hard,
        }
    );

    // Demote Hard -> Medium when verified count <= 1 over a full window of 3.
    for _ in 0..2 {
        assert_eq!(
            sched
                .record_outcome(
                    kind,
                    Difficulty::Hard,
                    &dummy_verdict(false, VerdictKind::Refuted),
                )
                .unwrap(),
            CurriculumTransition::Unchanged(Difficulty::Hard)
        );
    }
    assert_eq!(
        sched
            .record_outcome(
                kind,
                Difficulty::Hard,
                &dummy_verdict(true, VerdictKind::Certified),
            )
            .unwrap(),
        CurriculumTransition::Demoted {
            from: Difficulty::Hard,
            to: Difficulty::Medium,
        }
    );
    let st = sched.status(kind);
    assert_eq!(st.promotions, 2);
    assert_eq!(st.demotions, 1);
    assert_eq!(st.episodes_recorded, 9);
    assert_eq!(st.verified_total, 5);

    // Regression: issuing two Easy episodes before recording either must NOT promote directly
    // from Easy to Hard; the second stale Easy verdict is ignored cleanly as StaleIgnored.
    let mut batch_sched = CurriculumScheduler::new(
        EvalSplit::Train,
        CurriculumConfig {
            window_size: 1,
            promote_min_verified: 1,
            demote_max_verified: None,
        },
    )
    .unwrap();
    let e1 = batch_sched.next_env(kind).unwrap();
    let e2 = batch_sched.next_env(kind).unwrap();
    assert_eq!(e1.task().difficulty, Difficulty::Easy);
    assert_eq!(e2.task().difficulty, Difficulty::Easy);
    assert_eq!(
        batch_sched
            .record_outcome(
                kind,
                e1.task().difficulty,
                &dummy_verdict(true, VerdictKind::Certified),
            )
            .unwrap(),
        CurriculumTransition::Promoted {
            from: Difficulty::Easy,
            to: Difficulty::Medium,
        }
    );
    assert_eq!(
        batch_sched
            .record_outcome(
                kind,
                e2.task().difficulty,
                &dummy_verdict(true, VerdictKind::Certified),
            )
            .unwrap(),
        CurriculumTransition::StaleIgnored {
            episode_difficulty: Difficulty::Easy,
            active_difficulty: Difficulty::Medium,
        }
    );
    assert_eq!(batch_sched.difficulty(kind), Difficulty::Medium);
    assert_eq!(batch_sched.status(kind).window_filled, 0);
    assert_eq!(batch_sched.status(kind).promotions, 1);
    assert_eq!(batch_sched.status(kind).episodes_recorded, 1);

    let json = sched.to_json().unwrap();
    assert!(json.contains("\"split\":\"train\""));
    assert!(json.contains("\"branch_witness_synthesis\""));
    assert!(json.contains("\"difficulty\":\"medium\""));
}

#[test]
fn verifiable_reward_grpo_rloo_and_parallel_transcript_verification() {
    use super::{
        AdvantageMode, BaselinePolicy, EpisodeVerdict, ObjectiveScore, RewardScheme,
        TranscriptDigest, pass_at_k, rank_verified_indices, replay_and_verify_parallel,
        score_episode, score_group, score_group_with_budgets, score_step,
    };

    // Scheme constructor validation rejects NaN, negative, or oversized weights.
    assert!(matches!(
        RewardScheme::gated_efficiency(f64::NAN, 0.2),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        RewardScheme::gated_efficiency(-0.1, 0.2),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        RewardScheme::gated_efficiency(0.6, 0.5),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        RewardScheme::shaped_with_strict_gap(0.51, 0.3, 0.2),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        RewardScheme::shaped_with_strict_gap(0.25, 0.8, 0.3),
        Err(RlvrError::InvalidTask)
    ));

    let gated = RewardScheme::gated_efficiency(0.6, 0.4).unwrap();
    let shaped = RewardScheme::shaped_with_strict_gap(0.4, 0.5, 0.5).unwrap();

    // Cancelled, zero-budget, and inconsistent synthetic verdicts fail closed.
    let cancelled = EpisodeVerdict {
        verified: false,
        verdict: VerdictKind::Cancelled,
        steps_attempted: 1,
        steps_accepted: 0,
        steps_refused: 0,
        total_work_credits: 10,
        terminal_objective: ObjectiveScore::default(),
        worst_certified_error: 0.0,
        transcript_digest: TranscriptDigest([0; 32]),
    };
    assert!(matches!(
        score_episode(&cancelled, 1000, gated),
        Err(RlvrError::CancelledTranscript)
    ));
    let inconsistent = EpisodeVerdict {
        verified: true,
        verdict: VerdictKind::Refuted,
        steps_attempted: 1,
        steps_accepted: 1,
        steps_refused: 0,
        ..cancelled
    };
    assert!(matches!(
        score_episode(&inconsistent, 1000, gated),
        Err(RlvrError::InvalidTask)
    ));
    // Verified Certified record with zero attempted/accepted steps must fail closed everywhere.
    let zero_step_verified = EpisodeVerdict {
        verified: true,
        verdict: VerdictKind::Certified,
        steps_attempted: 0,
        steps_accepted: 0,
        steps_refused: 0,
        total_work_credits: 0,
        terminal_objective: ObjectiveScore::default(),
        worst_certified_error: 0.0,
        transcript_digest: TranscriptDigest([9; 32]),
    };
    assert!(matches!(
        score_episode(&zero_step_verified, 1000, gated),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        score_group(&[zero_step_verified], 1000, gated, AdvantageMode::Grpo),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        rank_verified_indices(&[zero_step_verified], 1000, gated),
        Err(RlvrError::InvalidTask)
    ));
    // Contradictory step counters (accepted + refused != attempted) must fail closed everywhere.
    let bad_counters = EpisodeVerdict {
        verified: false,
        verdict: VerdictKind::Refuted,
        steps_attempted: 5,
        steps_accepted: 2,
        steps_refused: 2,
        total_work_credits: 100,
        terminal_objective: ObjectiveScore::default(),
        worst_certified_error: 0.0,
        transcript_digest: TranscriptDigest([8; 32]),
    };
    assert!(matches!(
        score_episode(&bad_counters, 1000, gated),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        score_group(&[bad_counters], 1000, gated, AdvantageMode::Grpo),
        Err(RlvrError::InvalidTask)
    ));
    assert!(matches!(
        rank_verified_indices(&[bad_counters], 1000, gated),
        Err(RlvrError::InvalidTask)
    ));
    let valid_refuted = EpisodeVerdict {
        verified: false,
        verdict: VerdictKind::Refuted,
        steps_attempted: 4,
        steps_accepted: 2,
        steps_refused: 2,
        total_work_credits: 400,
        terminal_objective: ObjectiveScore {
            progress: 0.75,
            target_error: 0.2,
            certificate_margin: 1.0,
            work_credits: 400,
        },
        worst_certified_error: 1e-4,
        transcript_digest: TranscriptDigest([1; 32]),
    };
    assert!(matches!(
        score_episode(&valid_refuted, 0, gated),
        Err(RlvrError::InvalidTask)
    ));
    assert_eq!(
        score_episode(&valid_refuted, 1000, RewardScheme::binary()).unwrap(),
        0.0
    );
    assert_eq!(score_episode(&valid_refuted, 1000, gated).unwrap(), 0.0);
    // Shaped unverified reward = 0.4 * 0.75 * (2 / 4) = 0.15, strictly below 1.0.
    let shaped_unverified = score_episode(&valid_refuted, 1000, shaped).unwrap();
    assert!((shaped_unverified - 0.15).abs() < 1e-12);

    // Step-level reward gives certified progress delta and penalizes refusals.
    let mut step_env = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 7).unwrap();
    let bad_outcome = step_env
        .step(Action::AdaptiveStep {
            timestep: -1.0,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        })
        .unwrap();
    assert_eq!(score_step(&bad_outcome, 0.0, 0.25).unwrap(), -0.25);
    assert_eq!(
        score_step(&bad_outcome, 0.0, 0.0).unwrap().to_bits(),
        0.0_f64.to_bits()
    );
    let good_action = BaselinePolicy::HeuristicClosedLoop.act(&step_env, &bad_outcome.observation);
    let good_outcome = step_env.step(good_action).unwrap();
    assert_eq!(good_outcome.verdict, VerdictKind::Certified);
    let step_rew = score_step(&good_outcome, 0.0, 0.25).unwrap();
    assert!(step_rew > 0.0 && step_rew <= 1.0);
    assert!(matches!(
        score_step(&good_outcome, 1.5, 0.25),
        Err(RlvrError::InvalidTask)
    ));

    // Sibling GRPO / RLOO group rollout via VecEnv::fork_group (2 verified, 2 unverified).
    let base_env = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 11).unwrap();
    let budget = base_env.task().budget_credits;
    let mut group = VecEnv::fork_group(&base_env, 4).unwrap();
    let mut done = [false; 4];
    for _ in 0..base_env.task().max_steps {
        if done.iter().all(|&d| d) {
            break;
        }
        for (lane, env) in group.envs_mut().iter_mut().enumerate() {
            if done[lane] {
                continue;
            }
            let obs = env.observation().unwrap();
            let act = match lane {
                // Lane 0: fast heuristic closed loop (verified, low credits).
                0 => BaselinePolicy::HeuristicClosedLoop.act(env, &obs),
                // Lane 1: conservative smaller timestep (verified, more credits).
                1 => Action::AdaptiveStep {
                    timestep: 0.005,
                    solver: SolverProposal::Newton { krylov_dim: 4 },
                    relaxation: 1.0,
                },
                // Lane 2 & 3: invalid action refusal (unverified).
                _ => Action::AdaptiveStep {
                    timestep: -0.01,
                    solver: SolverProposal::Picard,
                    relaxation: 1.0,
                },
            };
            let out = env.step(act).unwrap();
            done[lane] = out.done;
        }
    }
    let verdicts: Vec<EpisodeVerdict> = group.envs().iter().map(RlvrEnv::verdict).collect();
    assert!(verdicts[0].verified);
    assert!(verdicts[1].verified);
    assert!(!verdicts[2].verified);
    assert!(!verdicts[3].verified);

    let grpo = score_group(&verdicts, budget, gated, AdvantageMode::Grpo).unwrap();
    assert_eq!(grpo.group_size, 4);
    assert_eq!(grpo.verified_count, 2);
    assert!((grpo.pass_at_1 - 0.5).abs() < 1e-12);
    assert_eq!(grpo.pass_at_k(0), None);
    assert!((grpo.pass_at_k(1).unwrap() - 0.5).abs() < 1e-12);
    assert!((grpo.pass_at_k(2).unwrap() - (5.0 / 6.0)).abs() < 1e-12);
    assert_eq!(grpo.pass_at_k(3), Some(1.0));
    assert_eq!(grpo.pass_at_k(4), Some(1.0));
    assert_eq!(grpo.pass_at_k(5), None);
    assert_eq!(pass_at_k(0, 0, 1), None);
    assert_eq!(pass_at_k(4, 5, 1), None);
    assert_eq!(pass_at_k(super::MAX_REWARD_GROUP_SIZE + 1, 1, 1), None);
    assert_eq!(pass_at_k(usize::MAX, 1, 1), None);
    assert_eq!(
        pass_at_k(super::MAX_REWARD_GROUP_SIZE, 1, 1),
        Some(1.0 / (super::MAX_REWARD_GROUP_SIZE as f64))
    );
    assert!(grpo.rewards[0] >= 1.0 && grpo.rewards[1] >= 1.0);
    assert_eq!(grpo.rewards[2], 0.0);
    assert_eq!(grpo.rewards[3], 0.0);
    let adv_sum: f64 = grpo.advantages.iter().sum();
    assert!(adv_sum.abs() < 1e-12);
    assert!(grpo.advantages[0] > 0.0 && grpo.advantages[1] > 0.0);
    assert!(grpo.advantages[2] < 0.0 && grpo.advantages[3] < 0.0);

    let rloo = score_group(&verdicts, budget, gated, AdvantageMode::Rloo).unwrap();
    for i in 0..4 {
        let other_mean: f64 = (0..4)
            .filter(|&j| j != i)
            .map(|j| rloo.rewards[j])
            .sum::<f64>()
            / 3.0;
        assert!((rloo.advantages[i] - (rloo.rewards[i] - other_mean)).abs() < 1e-12);
    }

    // Ranking verified indices puts the best verified sibling first and excludes unverified lanes.
    let ranked = rank_verified_indices(&verdicts, budget, gated).unwrap();
    assert_eq!(ranked.len(), 2);
    assert_eq!(Some(ranked[0]), grpo.best_verified_index);
    assert!(ranked.contains(&0) && ranked.contains(&1));

    // Tie / zero-variance group produces exact 0.0 advantages (no NaN).
    let tie = score_group(
        &[verdicts[2], verdicts[3]],
        budget,
        gated,
        AdvantageMode::Grpo,
    )
    .unwrap();
    assert_eq!(tie.std_reward, 0.0);
    assert_eq!(tie.advantages, vec![0.0, 0.0]);
    assert_eq!(tie.best_verified_index, None);

    // Heterogeneous budgets and strict JSON export.
    let mixed = score_group_with_budgets(
        &[
            (verdicts[0], budget),
            (verdicts[2], budget.saturating_mul(2)),
        ],
        shaped,
        AdvantageMode::Grpo,
    )
    .unwrap();
    let json = mixed.to_json().unwrap();
    assert!(json.contains("\"scheme\":\"shaped_with_strict_gap\""));
    assert!(json.contains("\"scheme_params\":{\"progress_weight\":0.4,\"efficiency_weight\":0.5,\"margin_weight\":0.5}"));
    assert!(json.contains("\"advantage_mode\":\"grpo\""));
    assert!(json.contains("\"best_verified_index\":0"));

    // Adjacent-float rewards `[1.0, 1.0 + f64::EPSILON]` must preserve exact zero-sum symmetry
    // for both GRPO (`[-1.0, 1.0]`) and RLOO (`[-eps, +eps]`).
    let adj_v1 = EpisodeVerdict {
        verified: true,
        verdict: VerdictKind::Certified,
        steps_attempted: 1,
        steps_accepted: 1,
        steps_refused: 0,
        total_work_credits: 90,
        terminal_objective: ObjectiveScore::default(),
        worst_certified_error: 0.0,
        transcript_digest: TranscriptDigest([3; 32]),
    };
    let adj_v2 = EpisodeVerdict {
        total_work_credits: 10,
        transcript_digest: TranscriptDigest([4; 32]),
        ..adj_v1
    };
    let eps_scheme = RewardScheme::gated_efficiency(f64::EPSILON, 0.0).unwrap();
    let adj_grpo = score_group(&[adj_v1, adj_v2], 100, eps_scheme, AdvantageMode::Grpo).unwrap();
    assert_eq!(adj_grpo.rewards, vec![1.0, 1.0 + f64::EPSILON]);
    assert_eq!(adj_grpo.advantages, vec![-1.0, 1.0]);
    let adj_rloo = score_group(&[adj_v1, adj_v2], 100, eps_scheme, AdvantageMode::Rloo).unwrap();
    assert_eq!(adj_rloo.advantages, vec![-f64::EPSILON, f64::EPSILON]);

    // Tiny nonzero differences (1e-300) must not underflow variance in GRPO or zero out RLOO.
    let tiny_u1 = EpisodeVerdict {
        verified: false,
        verdict: VerdictKind::Refuted,
        steps_attempted: 1,
        steps_accepted: 1,
        steps_refused: 0,
        total_work_credits: 10,
        terminal_objective: ObjectiveScore {
            progress: 0.0,
            target_error: 1.0,
            certificate_margin: 0.0,
            work_credits: 10,
        },
        worst_certified_error: 0.0,
        transcript_digest: TranscriptDigest([5; 32]),
    };
    let tiny_u2 = EpisodeVerdict {
        terminal_objective: ObjectiveScore {
            progress: 1e-300,
            ..tiny_u1.terminal_objective
        },
        transcript_digest: TranscriptDigest([6; 32]),
        ..tiny_u1
    };
    let tiny_scheme = RewardScheme::shaped_with_strict_gap(0.5, 0.0, 0.0).unwrap();
    let tiny_grpo =
        score_group(&[tiny_u1, tiny_u2], 100, tiny_scheme, AdvantageMode::Grpo).unwrap();
    assert_eq!(tiny_grpo.advantages, vec![-1.0, 1.0]);
    let tiny_rloo =
        score_group(&[tiny_u1, tiny_u2], 100, tiny_scheme, AdvantageMode::Rloo).unwrap();
    assert_eq!(tiny_rloo.advantages, vec![-5e-301, 5e-301]);

    // Minimum-subnormal spread `[0.0, f64::from_bits(1)]` must preserve exact zero-sum advantages.
    let sub_u = f64::from_bits(1);
    let sub_u2 = EpisodeVerdict {
        terminal_objective: ObjectiveScore {
            progress: f64::from_bits(2),
            ..tiny_u1.terminal_objective
        },
        transcript_digest: TranscriptDigest([7; 32]),
        ..tiny_u1
    };
    let sub_grpo = score_group(&[tiny_u1, sub_u2], 100, tiny_scheme, AdvantageMode::Grpo).unwrap();
    assert_eq!(sub_grpo.rewards, vec![0.0, sub_u]);
    assert_eq!(sub_grpo.advantages, vec![-1.0, 1.0]);
    let sub_rloo = score_group(&[tiny_u1, sub_u2], 100, tiny_scheme, AdvantageMode::Rloo).unwrap();
    assert_eq!(sub_rloo.advantages, vec![-sub_u, sub_u]);

    // Post-verified cancellation: cancelling an already-verified env and submitting a step must
    // mark the verdict Cancelled (`verified == false`) so scoring and ranking fail closed.
    let mut post_cancel_env =
        RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 7).unwrap();
    let cancel_token = post_cancel_env.cancel_token();
    let mut obs = post_cancel_env.observation().unwrap();
    loop {
        let act = BaselinePolicy::HeuristicClosedLoop.act(&post_cancel_env, &obs);
        let out = post_cancel_env.step(act).unwrap();
        obs = out.observation;
        if out.done {
            break;
        }
    }
    assert!(post_cancel_env.verdict().verified);
    cancel_token.cancel();
    let after_cancel = post_cancel_env
        .step(Action::AdaptiveStep {
            timestep: 0.01,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        })
        .unwrap();
    assert_eq!(after_cancel.verdict, VerdictKind::Cancelled);
    assert!(matches!(
        post_cancel_env.transcript(),
        Err(RlvrError::CancelledTranscript)
    ));
    let post_cancel_verdict = post_cancel_env.verdict();
    assert!(!post_cancel_verdict.verified);
    assert_eq!(post_cancel_verdict.verdict, VerdictKind::Cancelled);
    assert!(matches!(
        score_episode(
            &post_cancel_verdict,
            post_cancel_env.task().budget_credits,
            gated
        ),
        Err(RlvrError::CancelledTranscript)
    ));
    assert!(matches!(
        score_group(
            &[post_cancel_verdict],
            post_cancel_env.task().budget_credits,
            gated,
            AdvantageMode::Grpo,
        ),
        Err(RlvrError::CancelledTranscript)
    ));
    assert!(matches!(
        rank_verified_indices(
            &[post_cancel_verdict],
            post_cancel_env.task().budget_credits,
            gated
        ),
        Err(RlvrError::CancelledTranscript)
    ));

    // Parallel batch transcript verification across all 5 task families.
    let kinds = [
        TaskKind::AdaptiveWhistler,
        TaskKind::ResistiveControl,
        TaskKind::BranchWitnessSynthesis,
        TaskKind::MaterialWaveDesign,
        TaskKind::StokesShearControl,
    ];
    let mut transcripts = Vec::with_capacity(kinds.len());
    for (i, kind) in kinds.into_iter().enumerate() {
        let mut env = RlvrEnv::from_seed(kind, Difficulty::Easy, 20 + i as u64).unwrap();
        let mut obs = env.observation().unwrap();
        loop {
            let act = BaselinePolicy::HeuristicClosedLoop.act(&env, &obs);
            let out = env.step(act).unwrap();
            obs = out.observation;
            if out.done {
                break;
            }
        }
        transcripts.push(env.transcript().unwrap());
    }
    let seq = replay_and_verify_parallel(&transcripts, 1).unwrap();
    let par = replay_and_verify_parallel(&transcripts, 4).unwrap();
    assert_eq!(seq, par);
    assert_eq!(seq.total, 5);
    assert_eq!(seq.verified_count, 5);
    let batch_json = par.to_json().unwrap();
    assert!(batch_json.contains("\"total\":5"));
    assert!(batch_json.contains("\"verified_count\":5"));
    assert!(batch_json.contains(&par.batch_digest.to_hex()));

    // Empty batch rejected; tampered transcript fails across parallel workers.
    assert!(matches!(
        replay_and_verify_parallel(&[], 2),
        Err(RlvrError::BatchSize { count: 0, .. })
    ));
    let mut tampered = transcripts.clone();
    tampered[2].digest.0[0] ^= 0xff;
    assert!(matches!(
        replay_and_verify_parallel(&tampered, 4),
        Err(RlvrError::DigestMismatch { .. })
    ));
}

#[test]
fn jsonl_protocol_v2_curriculum_group_scoring_and_baseline_suite_invariants() {
    use super::{MAX_SESSION_CURRICULA, RlvrSession};

    let mut sess = RlvrSession::new();

    // 1. Curriculum lifecycle with promotion, stale-episode handling, and anti-gaming checks.
    let c_resp = sess.handle_line(
        r#"{"id":"c0","cmd":"curriculum_create","split":"train","window_size":1,"promote_min_verified":1,"demote_max_verified":null}"#,
    );
    assert!(c_resp.contains("\"ok\":true") && c_resp.contains("\"curriculum_id\":1"));
    assert_eq!(sess.curriculum_len(), 1);

    // Issue two Easy episodes before recording either to verify stale-tier protection over JSONL.
    let e1_resp = sess.handle_line(
        r#"{"cmd":"curriculum_next","curriculum_id":1,"kind":"branch_witness_synthesis","include_features":true}"#,
    );
    assert!(
        e1_resp.contains("\"ok\":true")
            && e1_resp.contains("\"env_id\":1")
            && e1_resp.contains("\"difficulty\":\"easy\"")
            && e1_resp.contains("\"index\":0")
    );
    let e2_resp = sess.handle_line(
        r#"{"cmd":"curriculum_next","curriculum_id":1,"kind":"branch_witness_synthesis"}"#,
    );
    assert!(
        e2_resp.contains("\"ok\":true")
            && e2_resp.contains("\"env_id\":2")
            && e2_resp.contains("\"index\":1")
    );

    // Cannot record an incomplete episode.
    let not_done = sess.handle_line(r#"{"cmd":"curriculum_record","curriculum_id":1,"env_id":1}"#);
    assert!(not_done.contains("\"ok\":false") && not_done.contains("\"episode_not_done\""));

    // Forking a curriculum env must NOT transfer curriculum provenance (anti-duplication).
    let fork_resp = sess.handle_line(r#"{"cmd":"fork","env_id":1,"count":1}"#);
    assert!(fork_resp.contains("\"env_ids\":[3]"));

    // Complete env 1, env 2, and forked env 3 in parallel.
    let step_resp = sess.handle_line(
        r#"{"cmd":"step_batch","env_ids":[1,2,3],"actions":[{"kind":"branch_witness","slabs":4,"attach_point":true},{"kind":"branch_witness","slabs":4,"attach_point":true},{"kind":"branch_witness","slabs":4,"attach_point":true}],"max_threads":2}"#,
    );
    assert!(step_resp.contains("\"ok\":true"));

    // Forked env 3 is rejected by curriculum_record as curriculum_mismatch.
    let fork_rec = sess.handle_line(r#"{"cmd":"curriculum_record","curriculum_id":1,"env_id":3}"#);
    assert!(fork_rec.contains("\"ok\":false") && fork_rec.contains("\"curriculum_mismatch\""));

    // Recording env 1 promotes BranchWitnessSynthesis Easy -> Medium.
    let rec1 = sess.handle_line(r#"{"cmd":"curriculum_record","curriculum_id":1,"env_id":1}"#);
    assert!(
        rec1.contains("\"ok\":true")
            && rec1.contains("\"kind\":\"promoted\"")
            && rec1.contains("\"from\":\"easy\"")
            && rec1.contains("\"to\":\"medium\"")
    );

    // Re-recording env 1 fails with already_recorded.
    let dup_rec = sess.handle_line(r#"{"cmd":"curriculum_record","curriculum_id":1,"env_id":1}"#);
    assert!(dup_rec.contains("\"ok\":false") && dup_rec.contains("\"already_recorded\""));

    // Recording pre-issued Easy env 2 after promotion is cleanly ignored as stale_ignored.
    let rec2 = sess.handle_line(r#"{"cmd":"curriculum_record","curriculum_id":1,"env_id":2}"#);
    assert!(
        rec2.contains("\"ok\":true")
            && rec2.contains("\"kind\":\"stale_ignored\"")
            && rec2.contains("\"episode_difficulty\":\"easy\"")
            && rec2.contains("\"active_difficulty\":\"medium\"")
    );

    // Next episode issued from curriculum 1 is now Medium index 0; resetting it detaches provenance.
    let e4_resp = sess.handle_line(
        r#"{"cmd":"curriculum_next","curriculum_id":1,"kind":"branch_witness_synthesis"}"#,
    );
    assert!(
        e4_resp.contains("\"ok\":true")
            && e4_resp.contains("\"env_id\":4")
            && e4_resp.contains("\"difficulty\":\"medium\"")
            && e4_resp.contains("\"index\":0")
    );
    assert!(
        sess.handle_line(r#"{"cmd":"reset","env_id":4}"#)
            .contains("\"ok\":true")
    );
    assert!(
        sess.handle_line(
            r#"{"cmd":"step","env_id":4,"action":{"kind":"branch_witness","slabs":8,"attach_point":true}}"#
        )
        .contains("\"ok\":true")
    );
    let reset_rec = sess.handle_line(r#"{"cmd":"curriculum_record","curriculum_id":1,"env_id":4}"#);
    assert!(reset_rec.contains("\"ok\":false") && reset_rec.contains("\"curriculum_mismatch\""));

    // Status and close work cleanly.
    let st_resp = sess.handle_line(r#"{"cmd":"curriculum_status","curriculum_id":1}"#);
    assert!(st_resp.contains("\"ok\":true") && st_resp.contains("\"promotions\":1"));
    assert!(
        sess.handle_line(r#"{"cmd":"curriculum_close","curriculum_id":1}"#)
            .contains("\"closed\":1")
    );
    assert_eq!(sess.curriculum_len(), 0);

    // Regression: promote-then-demote ABA cycle must NOT allow a pre-cycle Easy episode to
    // re-promote the reset Easy window (enforced via per-family generation tracking).
    let mut aba_sess = RlvrSession::new();
    assert!(
        aba_sess
            .handle_line(
                r#"{"cmd":"curriculum_create","split":"train","window_size":1,"promote_min_verified":1,"demote_max_verified":0}"#
            )
            .contains("\"curriculum_id\":1")
    );
    // Issue two Easy episodes (env 1 and env 2) at generation 0.
    assert!(
        aba_sess
            .handle_line(
                r#"{"cmd":"curriculum_next","curriculum_id":1,"kind":"branch_witness_synthesis"}"#
            )
            .contains("\"env_id\":1")
    );
    assert!(
        aba_sess
            .handle_line(
                r#"{"cmd":"curriculum_next","curriculum_id":1,"kind":"branch_witness_synthesis"}"#
            )
            .contains("\"env_id\":2")
    );
    // Complete and record env 1 -> promotes Easy -> Medium (generation 1).
    assert!(
        aba_sess
            .handle_line(
                r#"{"cmd":"step","env_id":1,"action":{"kind":"branch_witness","slabs":4,"attach_point":true}}"#
            )
            .contains("\"done\":true")
    );
    assert!(
        aba_sess
            .handle_line(r#"{"cmd":"curriculum_record","curriculum_id":1,"env_id":1}"#)
            .contains("\"kind\":\"promoted\"")
    );
    // Issue Medium env 3 at generation 1, fail it to completion, and record -> demotes Medium -> Easy (generation 2).
    assert!(
        aba_sess
            .handle_line(
                r#"{"cmd":"curriculum_next","curriculum_id":1,"kind":"branch_witness_synthesis"}"#
            )
            .contains("\"env_id\":3")
    );
    for _ in 0..32 {
        let r = aba_sess.handle_line(
            r#"{"cmd":"step","env_id":3,"action":{"kind":"branch_witness","slabs":0,"attach_point":true}}"#,
        );
        assert!(r.contains("\"ok\":true"));
        if r.contains("\"done\":true") {
            break;
        }
    }
    assert!(
        aba_sess
            .handle_line(r#"{"cmd":"curriculum_record","curriculum_id":1,"env_id":3}"#)
            .contains("\"kind\":\"demoted\"")
    );
    // Complete pre-cycle Easy env 2 (generation 0) as verified; recording it MUST be stale_ignored!
    assert!(
        aba_sess
            .handle_line(
                r#"{"cmd":"step","env_id":2,"action":{"kind":"branch_witness","slabs":4,"attach_point":true}}"#
            )
            .contains("\"done\":true")
    );
    let aba_rec =
        aba_sess.handle_line(r#"{"cmd":"curriculum_record","curriculum_id":1,"env_id":2}"#);
    assert!(
        aba_rec.contains("\"ok\":true")
            && aba_rec.contains("\"kind\":\"stale_ignored\"")
            && aba_rec.contains("\"episode_difficulty\":\"easy\"")
            && aba_rec.contains("\"active_difficulty\":\"easy\"")
            && aba_rec.contains("\"promotions\":1")
            && aba_rec.contains("\"demotions\":1"),
        "expected stale_ignored after promote/demote cycle, got: {aba_rec}"
    );

    // Capacity cap MAX_SESSION_CURRICULA is enforced fail-closed.
    for _ in 0..MAX_SESSION_CURRICULA {
        let r = sess.handle_line(
            r#"{"cmd":"curriculum_create","split":"train","window_size":2,"promote_min_verified":2}"#,
        );
        assert!(r.contains("\"ok\":true"));
    }
    let overflow = sess.handle_line(
        r#"{"cmd":"curriculum_create","split":"train","window_size":2,"promote_min_verified":2}"#,
    );
    assert!(overflow.contains("\"ok\":false") && overflow.contains("\"curriculum_full\""));

    // 2. score_group over completed sibling envs (mix of verified and unverified) with pass@k.
    let mut score_sess = RlvrSession::new();
    assert!(
        score_sess
            .handle_line(
                r#"{"cmd":"create","kind":"branch_witness_synthesis","difficulty":"easy","seed":11}"#
            )
            .contains("\"env_id\":1")
    );
    assert!(
        score_sess
            .handle_line(r#"{"cmd":"fork","env_id":1,"count":1}"#)
            .contains("\"env_ids\":[2]")
    );
    // Env 1 certifies in 1 step; forking a terminated env must fail with episode_done so clients
    // cannot multiply a single verified rollout to inflate score_group pass@k.
    assert!(
        score_sess
            .handle_line(
                r#"{"cmd":"step","env_id":1,"action":{"kind":"branch_witness","slabs":4,"attach_point":true}}"#
            )
            .contains("\"ok\":true")
    );
    let fork_done = score_sess.handle_line(r#"{"cmd":"fork","env_id":1,"count":2}"#);
    assert!(
        fork_done.contains("\"ok\":false") && fork_done.contains("\"episode_done\""),
        "expected episode_done when forking terminated env, got: {fork_done}"
    );
    // Scoring while env 2 is incomplete fails with episode_not_done.
    let early_score = score_sess.handle_line(
        r#"{"cmd":"score_group","env_ids":[1,2],"scheme":"binary_verified","advantage_mode":"grpo"}"#,
    );
    assert!(early_score.contains("\"ok\":false") && early_score.contains("\"episode_not_done\""));

    let mut env2_done = false;
    for _ in 0..32 {
        let r = score_sess.handle_line(
            r#"{"cmd":"step","env_id":2,"action":{"kind":"branch_witness","slabs":0,"attach_point":true}}"#,
        );
        assert!(r.contains("\"ok\":true"));
        if r.contains("\"done\":true") {
            env2_done = true;
            break;
        }
    }
    assert!(env2_done);
    let sg_resp = score_sess.handle_line(
        r#"{"cmd":"score_group","env_ids":[1,2],"scheme":"gated_efficiency","efficiency_weight":0.6,"margin_weight":0.4,"advantage_mode":"grpo","pass_at_k":[1,2]}"#,
    );
    assert!(
        sg_resp.contains("\"ok\":true")
            && sg_resp.contains("\"best_verified_env_id\":1")
            && sg_resp.contains("\"verified_count\":1")
            && sg_resp.contains("\"pass_at_k\":[{\"k\":1,\"value\":0.5},{\"k\":2,\"value\":1}]"),
        "unexpected score_group response: {sg_resp}"
    );
    let rloo_resp = score_sess.handle_line(
        r#"{"cmd":"score_group","env_ids":[1,2],"scheme":"shaped_with_strict_gap","progress_weight":0.25,"efficiency_weight":0.5,"margin_weight":0.5,"advantage_mode":"rloo"}"#,
    );
    assert!(rloo_resp.contains("\"ok\":true") && rloo_resp.contains("\"advantage_mode\":\"rloo\""));
    // Reject out-of-range pass_at_k and duplicate env_ids.
    assert!(
        score_sess
            .handle_line(
                r#"{"cmd":"score_group","env_ids":[1,2],"scheme":"binary_verified","advantage_mode":"grpo","pass_at_k":[3]}"#
            )
            .contains("\"ok\":false")
    );
    assert!(
        score_sess
            .handle_line(
                r#"{"cmd":"score_group","env_ids":[1,1],"scheme":"binary_verified","advantage_mode":"grpo"}"#
            )
            .contains("\"duplicate_env_id\"")
    );

    // 3. evaluate_baseline over JSONL (explicit specs + all-families + cap enforcement).
    let eval_specs = score_sess.handle_line(
        r#"{"cmd":"evaluate_baseline","split":"test","policy":"heuristic_closed_loop","specs":[{"kind":"adaptive_whistler","difficulty":"easy","count":1},{"kind":"branch_witness_synthesis","difficulty":"easy","count":1}],"max_threads":2}"#,
    );
    assert!(
        eval_specs.contains("\"ok\":true")
            && eval_specs.contains("\"total_episodes\":2")
            && eval_specs.contains("\"verified_episodes\":2"),
        "unexpected evaluate_baseline response: {eval_specs}"
    );
    let eval_all = score_sess.handle_line(
        r#"{"cmd":"evaluate_baseline","split":"test","policy":"heuristic_closed_loop","difficulty":"easy","episodes_per_family":1,"max_threads":2}"#,
    );
    assert!(
        eval_all.contains("\"ok\":true")
            && eval_all.contains("\"total_episodes\":5")
            && eval_all.contains("\"verified_episodes\":5"),
        "unexpected all-families evaluate_baseline response: {eval_all}"
    );
    let eval_cap = score_sess.handle_line(
        r#"{"cmd":"evaluate_baseline","split":"test","policy":"zero_control","difficulty":"easy","episodes_per_family":20}"#,
    );
    assert!(eval_cap.contains("\"ok\":false") && eval_cap.contains("\"batch_size\""));
}

#[test]
fn rollout_record_jsonl_round_trip_parallel_audit_and_anti_forgery() {
    use super::{
        BaselinePolicy, EvalSplit, RewardScheme, RlvrSession, RolloutRecord, SplitOrigin,
        audit_and_rank_verified, audit_rollout_dataset_parallel, derive_split_seed,
    };

    let kinds = [
        TaskKind::AdaptiveWhistler,
        TaskKind::ResistiveControl,
        TaskKind::BranchWitnessSynthesis,
        TaskKind::MaterialWaveDesign,
        TaskKind::StokesShearControl,
    ];
    let mut records = Vec::new();
    for kind in kinds {
        let origin = SplitOrigin {
            split: EvalSplit::Test,
            index: 0,
        };
        let seed = derive_split_seed(origin.split, kind, Difficulty::Easy, origin.index);
        let mut env = RlvrEnv::from_seed(kind, Difficulty::Easy, seed).unwrap();
        let mut obs = env.observation().unwrap();
        loop {
            let act = BaselinePolicy::HeuristicClosedLoop.act(&env, &obs);
            let out = env.step(act).unwrap();
            obs = out.observation;
            if out.done {
                break;
            }
        }
        // Mismatched split_origin index must fail closed.
        assert!(matches!(
            RolloutRecord::from_env(
                &env,
                Some(SplitOrigin {
                    split: EvalSplit::Test,
                    index: 1,
                }),
            ),
            Err(RlvrError::InvalidTask)
        ));
        let rec = RolloutRecord::from_env(&env, Some(origin)).unwrap();
        let line = rec.to_jsonl_line().unwrap();
        let parsed = RolloutRecord::from_jsonl_line(&line).unwrap();
        assert_eq!(parsed, rec);
        records.push(parsed);
    }

    // Add one valid unverified record (no split_origin).
    let mut bad_env = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 42).unwrap();
    let _ = bad_env
        .step(Action::AdaptiveStep {
            timestep: -0.01,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        })
        .unwrap();
    let bad_rec = RolloutRecord::from_env(&bad_env, None).unwrap();
    let bad_line = bad_rec.to_jsonl_line().unwrap();
    assert_eq!(RolloutRecord::from_jsonl_line(&bad_line).unwrap(), bad_rec);
    records.push(bad_rec);

    // Parallel audit matches sequential audit bit-for-bit and ranks only the 5 verified records.
    let seq = audit_rollout_dataset_parallel(&records, 1).unwrap();
    let par = audit_rollout_dataset_parallel(&records, 4).unwrap();
    assert_eq!(seq, par);
    assert_eq!(par.total, 6);
    assert_eq!(par.verified_count, 5);
    let audit_json = par.to_json().unwrap();
    assert!(audit_json.contains("\"schema_version\":1"));
    assert!(audit_json.contains("\"total\":6") && audit_json.contains("\"verified_count\":5"));

    let scheme = RewardScheme::gated_efficiency(0.6, 0.4).unwrap();
    let (ranked_audit, ranked) = audit_and_rank_verified(&records, 4, scheme).unwrap();
    assert_eq!(ranked_audit, par);
    assert_eq!(ranked.len(), 5);
    assert!(!ranked.contains(&5));

    // Verify exact ranking order against per-task canonical budgets and deterministic index
    // tie-breaking on duplicate verified records.
    let expected_scores: Vec<(usize, f64)> = (0..5)
        .map(|i| {
            let t = &records[i].transcript;
            let spec = TaskSpec::generate(t.task_kind, t.difficulty, t.seed).unwrap();
            let rew =
                super::score_episode(&records[i].verdict, spec.budget_credits, scheme).unwrap();
            (i, rew)
        })
        .collect();
    for pair in ranked.windows(2) {
        let ra = expected_scores[pair[0]].1;
        let rb = expected_scores[pair[1]].1;
        assert!(ra >= rb, "ranking not sorted descending: {ra} < {rb}");
    }
    let tied_batch = vec![records[2].clone(), records[0].clone(), records[2].clone()];
    let (_, tied_ranked) = audit_and_rank_verified(&tied_batch, 2, scheme).unwrap();
    let pos0 = tied_ranked.iter().position(|&i| i == 0).unwrap();
    let pos2 = tied_ranked.iter().position(|&i| i == 2).unwrap();
    assert!(
        pos0 < pos2,
        "identical verified records must break ties by lower input index: {tied_ranked:?}"
    );

    // Oversized in-memory transcript record must fail pre-replay without cloning huge payloads.
    let mut oversized_rec = records[0].clone();
    oversized_rec
        .transcript
        .actions
        .push(Action::MaterialProfile {
            hall_coefficients: vec![0.5; MAX_DESIGN_CELLS + 1],
            timestep: 0.01,
        });
    assert!(matches!(
        audit_rollout_dataset_parallel(&[oversized_rec], 2),
        Err(RlvrError::ActionTooLarge)
    ));

    // Nonfinite action values (NaN timestep recorded on refusal) must be rejected consistently
    // by both RolloutRecord::from_env and audit_rollout_dataset_parallel so in-memory and
    // JSONL dataset contracts agree.
    let mut nan_env = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 7).unwrap();
    let _ = nan_env
        .step(Action::AdaptiveStep {
            timestep: f64::NAN,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        })
        .unwrap();
    assert!(matches!(
        RolloutRecord::from_env(&nan_env, None),
        Err(RlvrError::InvalidTranscript(_))
    ));
    let nan_record = RolloutRecord {
        split_origin: None,
        transcript: nan_env.transcript().unwrap(),
        verdict: nan_env.verdict(),
    };
    assert!(matches!(
        audit_rollout_dataset_parallel(&[nan_record], 2),
        Err(RlvrError::InvalidTranscript(_))
    ));

    // Anti-forgery: mutating claimed total_work_credits on a verified record fails audit.
    let mut forged_credits = records.clone();
    forged_credits[0].verdict.total_work_credits = forged_credits[0]
        .verdict
        .total_work_credits
        .saturating_sub(1);
    assert!(matches!(
        audit_rollout_dataset_parallel(&forged_credits, 2),
        Err(RlvrError::InvalidTranscript(_))
    ));

    // Anti-forgery: forging verified=true on the unverified record fails audit.
    let mut forged_verdict = records.clone();
    forged_verdict[5].verdict.verified = true;
    forged_verdict[5].verdict.verdict = VerdictKind::Certified;
    forged_verdict[5].verdict.steps_accepted = 1;
    forged_verdict[5].verdict.steps_refused = 0;
    assert!(matches!(
        audit_rollout_dataset_parallel(&forged_verdict, 2),
        Err(RlvrError::InvalidTranscript(_))
    ));

    // Anti-forgery: cancelled env cannot produce a RolloutRecord.
    let mut cancel_env =
        RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Easy, 7).unwrap();
    cancel_env.cancel_token().cancel();
    let _ = cancel_env
        .step(Action::AdaptiveStep {
            timestep: 0.01,
            solver: SolverProposal::Picard,
            relaxation: 1.0,
        })
        .unwrap();
    assert!(matches!(
        RolloutRecord::from_env(&cancel_env, None),
        Err(RlvrError::CancelledTranscript)
    ));

    // Protocol export_record + verify_transcript_batch round-trip.
    let mut sess = RlvrSession::new();
    assert!(
        sess.handle_line(
            r#"{"cmd":"create","kind":"branch_witness_synthesis","difficulty":"easy","split":"test","index":0}"#
        )
        .contains("\"env_id\":1")
    );
    assert!(
        sess.handle_line(
            r#"{"cmd":"step","env_id":1,"action":{"kind":"branch_witness","slabs":4,"attach_point":true}}"#
        )
        .contains("\"done\":true")
    );
    let rec_resp = sess.handle_line(r#"{"cmd":"export_record","env_id":1}"#);
    assert!(
        rec_resp.contains("\"ok\":true") && rec_resp.contains("\"split\":\"test\""),
        "unexpected export_record response: {rec_resp}"
    );
    let rec_marker = "\"record\":";
    let r_start = rec_resp.find(rec_marker).unwrap() + rec_marker.len();
    let embedded_record = &rec_resp[r_start..rec_resp.len() - 1];
    let parsed_sess_rec = RolloutRecord::from_jsonl_line(embedded_record).unwrap();
    assert_eq!(
        parsed_sess_rec.split_origin,
        Some(SplitOrigin {
            split: EvalSplit::Test,
            index: 0,
        })
    );

    let hex_resp = sess.handle_line(r#"{"cmd":"export_transcript","env_id":1}"#);
    let h_marker = "\"transcript_hex\":\"";
    let h_start = hex_resp.find(h_marker).unwrap() + h_marker.len();
    let h_end = hex_resp[h_start..].find('"').unwrap() + h_start;
    let hex = &hex_resp[h_start..h_end];
    let batch_ver = sess.handle_line(&format!(
        "{{\"cmd\":\"verify_transcript_batch\",\"transcripts_hex\":[\"{hex}\",\"{hex}\"],\"max_threads\":2}}"
    ));
    assert!(
        batch_ver.contains("\"ok\":true")
            && batch_ver.contains("\"total\":2")
            && batch_ver.contains("\"verified_count\":2"),
        "unexpected verify_transcript_batch response: {batch_ver}"
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn transcript_binary_codec_round_trips_and_rejects_arbitrary_bytes(
        kind_idx in 0u8..5,
        diff_idx in 0u8..3,
        seed in any::<u64>(),
        actions in prop::collection::vec(arb_action(), 0..=8),
        fuzz_bytes in prop::collection::vec(any::<u8>(), 0..=64),
    ) {
        let kind = TaskKind::from_tag(kind_idx).unwrap();
        let diff = Difficulty::from_tag(diff_idx).unwrap();
        let task = TaskSpec::generate(kind, diff, seed).unwrap();
        let env = RlvrEnv::new(task).unwrap();
        let digest = Transcript::compute_digest(
            env.task(),
            env.model_fingerprint(),
            env.initial_state_digest(),
            &actions,
        );
        let transcript = Transcript {
            task_kind: kind,
            difficulty: diff,
            seed,
            actions,
            digest,
        };
        let encoded = transcript.encode_bytes().unwrap();
        let decoded = Transcript::decode_bytes(&encoded).unwrap();
        prop_assert_eq!(decoded, transcript);

        // Untrusted bytes never panic during decode.
        let _ = Transcript::decode_bytes(&fuzz_bytes);
    }

    #[test]
    fn action_json_round_trips_and_rejects_arbitrary_utf8(
        action in arb_action(),
        fuzz_str in ".*",
    ) {
        let json = action.to_json().unwrap();
        let parsed = Action::from_json(&json).unwrap();
        prop_assert_eq!(parsed, action);

        // Untrusted UTF-8 never panics during JSON or protocol line parsing.
        let _ = Action::from_json(&fuzz_str);
        let mut sess = super::RlvrSession::new();
        let resp = sess.handle_line(&fuzz_str);
        let is_json_obj = resp.starts_with('{') && resp.ends_with('}');
        prop_assert!(is_json_obj);
    }

    #[test]
    fn curriculum_scheduler_sliding_window_and_counters_stay_exact(
        window_size in 1usize..=8,
        promote_frac in 1usize..=8,
        outcomes in prop::collection::vec(any::<bool>(), 0..=40),
    ) {
        use super::{
            CurriculumConfig, CurriculumScheduler, CurriculumTransition, EpisodeVerdict, EvalSplit,
            ObjectiveScore, TranscriptDigest,
        };
        let promote_min = promote_frac.min(window_size).max(1);
        let demote_max = if promote_min > 1 { Some(promote_min - 1) } else { None };
        let cfg = CurriculumConfig {
            window_size,
            promote_min_verified: promote_min,
            demote_max_verified: demote_max,
        };
        let mut sched = CurriculumScheduler::new(EvalSplit::Train, cfg).unwrap();
        let kind = TaskKind::AdaptiveWhistler;

        // Independent reference model verifying every transition, eviction, and counter.
        let mut ref_diff = Difficulty::Easy;
        let mut ref_window: Vec<bool> = Vec::new();
        let mut ref_verified = 0u64;
        let mut ref_promos = 0u32;
        let mut ref_demos = 0u32;

        for (idx, &ok) in outcomes.iter().enumerate() {
            let verdict = EpisodeVerdict {
                verified: ok,
                verdict: if ok { VerdictKind::Certified } else { VerdictKind::Refuted },
                steps_attempted: 1,
                steps_accepted: u64::from(ok),
                steps_refused: u64::from(!ok),
                total_work_credits: 1,
                terminal_objective: ObjectiveScore::default(),
                worst_certified_error: 0.0,
                transcript_digest: TranscriptDigest([0; 32]),
            };
            let actual_trans = sched.record_outcome(kind, ref_diff, &verdict).unwrap();

            if ref_window.len() == window_size {
                ref_window.remove(0);
            }
            ref_window.push(ok);
            let ref_recorded = (idx + 1) as u64;
            if ok {
                ref_verified += 1;
            }
            let win_ok = ref_window.iter().filter(|&&b| b).count();
            let expected_trans = if ref_window.len() == window_size && win_ok >= promote_min && ref_diff != Difficulty::Hard {
                let from = ref_diff;
                let to = match from {
                    Difficulty::Easy => Difficulty::Medium,
                    Difficulty::Medium => Difficulty::Hard,
                    Difficulty::Hard => unreachable!(),
                };
                ref_diff = to;
                ref_promos += 1;
                ref_window.clear();
                CurriculumTransition::Promoted { from, to }
            } else if let Some(dmax) = demote_max && ref_window.len() == window_size && win_ok <= dmax && ref_diff != Difficulty::Easy {
                let from = ref_diff;
                let to = match from {
                    Difficulty::Hard => Difficulty::Medium,
                    Difficulty::Medium => Difficulty::Easy,
                    Difficulty::Easy => unreachable!(),
                };
                ref_diff = to;
                ref_demos += 1;
                ref_window.clear();
                CurriculumTransition::Demoted { from, to }
            } else {
                CurriculumTransition::Unchanged(ref_diff)
            };

            prop_assert_eq!(actual_trans, expected_trans);
            let st = sched.status(kind);
            prop_assert_eq!(st.difficulty, ref_diff);
            prop_assert_eq!(st.window_filled, ref_window.len());
            prop_assert_eq!(st.window_verified, ref_window.iter().filter(|&&b| b).count());
            prop_assert_eq!(st.episodes_recorded, ref_recorded);
            prop_assert_eq!(st.verified_total, ref_verified);
            prop_assert_eq!(st.promotions, ref_promos);
            prop_assert_eq!(st.demotions, ref_demos);
        }
    }

    #[test]
    fn normalized_action_decoder_always_produces_structurally_valid_task_bounded_actions(
        kind_idx in 0u8..5,
        diff_idx in 0u8..3,
        seed in any::<u64>(),
        coords in prop::collection::vec(-1000i16..=1000i16, 16..=16),
    ) {
        use super::{action_space_spec, decode_normalized_action};
        let kind = TaskKind::from_tag(kind_idx).unwrap();
        let diff = Difficulty::from_tag(diff_idx).unwrap();
        let task = TaskSpec::generate(kind, diff, seed).unwrap();
        let spec = action_space_spec(&task).unwrap();
        let raw: Vec<f64> = (0..spec.dim)
            .map(|i| f64::from(coords[i % coords.len()]) / 1000.0)
            .collect();
        let action = decode_normalized_action(&task, &raw).unwrap();
        prop_assert!(action.check_resource_caps().is_ok());
        prop_assert!(action.validate_structural().is_ok());
        match (&task.goal, &action) {
            (TaskGoal::AdaptiveWhistler { max_timestep, .. }, Action::AdaptiveStep { timestep, .. }) => {
                prop_assert!(*timestep > 0.0 && *timestep <= *max_timestep);
            }
            (TaskGoal::ResistiveControl { max_timestep, max_emf_amplitude, .. }, Action::DrivenStep { timestep, drives, .. }) => {
                prop_assert!(*timestep > 0.0 && *timestep <= *max_timestep);
                for d in drives {
                    prop_assert!(d.validate(*max_emf_amplitude).is_ok());
                }
            }
            (TaskGoal::BranchWitnessSynthesis { .. }, Action::BranchWitness { slabs, .. }) => {
                prop_assert!(*slabs >= 1 && *slabs <= super::MAX_BRANCH_SLABS);
            }
            (
                TaskGoal::MaterialWaveDesign {
                    target_reciprocal,
                    hall_coeff_bounds,
                    timestep_bounds,
                    ..
                },
                Action::MaterialProfile {
                    hall_coefficients,
                    timestep,
                },
            ) => {
                prop_assert_eq!(hall_coefficients.len(), target_reciprocal.len());
                prop_assert!(*timestep >= timestep_bounds[0] && *timestep <= timestep_bounds[1]);
                for &k in hall_coefficients {
                    prop_assert!(k >= hall_coeff_bounds[0] && k <= hall_coeff_bounds[1]);
                }
            }
            (
                TaskGoal::StokesShearControl {
                    max_timestep,
                    max_induction_tesla,
                    ..
                },
                Action::StokesStep {
                    timestep,
                    induction,
                    anderson_depth,
                },
            ) => {
                prop_assert!(*timestep > 0.0 && *timestep <= *max_timestep);
                prop_assert!(induction.iter().all(|b| b.abs() <= *max_induction_tesla));
                prop_assert!(usize::from(*anderson_depth) <= crate::MAX_COUPLING_DEPTH);
            }
            _ => prop_assert!(false, "mismatched action variant"),
        }
    }

    #[test]
    fn reward_schemes_enforce_strict_verified_dominance_and_finite_group_advantages(
        budget in 1u64..=1_000_000,
        u_credits in 0u64..=2_000_000,
        v_credits in 0u64..=2_000_000,
        u_prog_milli in 0u16..=1500,
        v_margin_milli in 0u16..=50_000,
        u_attempted in 0u64..=100,
        u_accepted_raw in 0u64..=100,
        w_prog_pct in 0u8..=50,
        w_eff_pct in 0u8..=100,
        w_mar_pct in 0u8..=100,
        group_flags in prop::collection::vec((any::<bool>(), 0u16..=1000, 0u16..=1000), 1..=12),
    ) {
        use super::{
            AdvantageMode, EpisodeVerdict, ObjectiveScore, RewardScheme, TranscriptDigest,
            pass_at_k, score_episode, score_group,
        };
        let u_accepted = u_accepted_raw.min(u_attempted);
        let u_verdict = EpisodeVerdict {
            verified: false,
            verdict: VerdictKind::Refuted,
            steps_attempted: u_attempted,
            steps_accepted: u_accepted,
            steps_refused: u_attempted - u_accepted,
            total_work_credits: u_credits,
            terminal_objective: ObjectiveScore {
                progress: f64::from(u_prog_milli) / 1000.0,
                target_error: 0.5,
                certificate_margin: 10.0,
                work_credits: u_credits,
            },
            worst_certified_error: 1e-3,
            transcript_digest: TranscriptDigest([1; 32]),
        };
        let v_verdict = EpisodeVerdict {
            verified: true,
            verdict: VerdictKind::Certified,
            steps_attempted: 10,
            steps_accepted: 10,
            steps_refused: 0,
            total_work_credits: v_credits,
            terminal_objective: ObjectiveScore {
                progress: 1.0,
                target_error: 0.0,
                certificate_margin: f64::from(v_margin_milli) / 1000.0,
                work_credits: v_credits,
            },
            worst_certified_error: 1e-6,
            transcript_digest: TranscriptDigest([2; 32]),
        };

        let w_prog = f64::from(w_prog_pct) / 100.0;
        let w_eff = f64::from(w_eff_pct) / 100.0;
        let w_mar = f64::from(w_mar_pct.min(100 - w_eff_pct)) / 100.0;
        let schemes = [
            RewardScheme::binary(),
            RewardScheme::gated_efficiency(w_eff, w_mar).unwrap(),
            RewardScheme::shaped_with_strict_gap(w_prog, w_eff, w_mar).unwrap(),
        ];
        for scheme in schemes {
            let ru = score_episode(&u_verdict, budget, scheme).unwrap();
            let rv = score_episode(&v_verdict, budget, scheme).unwrap();
            prop_assert!(ru.is_finite() && rv.is_finite());
            prop_assert!((0.0..=0.5).contains(&ru));
            prop_assert!((1.0..=2.0).contains(&rv));
            prop_assert!(rv - ru >= 0.5);
        }

        let verdicts: Vec<EpisodeVerdict> = group_flags
            .iter()
            .enumerate()
            .map(|(i, &(ok, p_milli, c_milli))| {
                let credits = (budget / 1000).saturating_mul(u64::from(c_milli));
                EpisodeVerdict {
                    verified: ok,
                    verdict: if ok { VerdictKind::Certified } else { VerdictKind::Refuted },
                    steps_attempted: 10,
                    steps_accepted: if ok { 10 } else { 5 },
                    steps_refused: if ok { 0 } else { 5 },
                    total_work_credits: credits,
                    terminal_objective: ObjectiveScore {
                        progress: f64::from(p_milli) / 1000.0,
                        target_error: if ok { 0.0 } else { 0.1 },
                        certificate_margin: f64::from(p_milli) / 500.0,
                        work_credits: credits,
                    },
                    worst_certified_error: 1e-5,
                    transcript_digest: TranscriptDigest([i as u8; 32]),
                }
            })
            .collect();

        for mode in [AdvantageMode::Grpo, AdvantageMode::Rloo] {
            let summary = score_group(&verdicts, budget, schemes[2], mode).unwrap();
            prop_assert_eq!(summary.group_size, verdicts.len());
            prop_assert!(summary.mean_reward.is_finite());
            prop_assert!(summary.std_reward.is_finite() && summary.std_reward >= 0.0);
            for (&r, &a) in summary.rewards.iter().zip(&summary.advantages) {
                prop_assert!(r.is_finite() && (0.0..=2.0).contains(&r));
                prop_assert!(a.is_finite());
                prop_assert!(a.to_bits() != (-0.0_f64).to_bits());
            }
            let sum_adv: f64 = summary.advantages.iter().sum();
            prop_assert!(sum_adv.abs() < 1e-9);
            if mode == AdvantageMode::Rloo && verdicts.len() >= 2 {
                let denom = (verdicts.len() - 1) as f64;
                for i in 0..verdicts.len() {
                    let other_mean: f64 = summary
                        .rewards
                        .iter()
                        .enumerate()
                        .filter(|&(j, _)| j != i)
                        .map(|(_, &r)| r)
                        .sum::<f64>()
                        / denom;
                    let expected = summary.rewards[i] - other_mean;
                    prop_assert!((summary.advantages[i] - expected).abs() < 1e-12);
                }
            }
            // pass@k is monotonically non-decreasing in k.
            let mut prev = 0.0_f64;
            for k in 1..=verdicts.len() {
                let p = pass_at_k(summary.group_size, summary.verified_count, k).unwrap();
                prop_assert!((0.0..=1.0).contains(&p));
                prop_assert!(p + 1e-12 >= prev);
                prev = p;
            }
        }
    }
}
