//! End-to-end RLVR showcase exercising all five verifiable `mhd::rlvr` task families,
//! GRPO-style sibling rollout branching via `VecEnv::fork_group`, hermetic SHA-256
//! transcript replay via `replay_and_verify`, split-safe `BenchmarkSuite` evaluation,
//! and the zero-dependency JSON agent interface.

use std::error::Error;

use mhd::rlvr::{
    Action, BenchmarkSuite, CertificateRecord, CoilDrive, Difficulty, EvalSplit, Observation,
    RlvrEnv, SolverProposal, TaskGoal, TaskKind, Transcript, VecEnv, VerdictKind,
    replay_and_verify,
};

fn run_demo() -> Result<(), Box<dyn Error>> {
    // 1. GRPO-style parallel sibling rollout on an inclusion-bearing AdaptiveWhistler instance.
    let base = RlvrEnv::from_seed(TaskKind::AdaptiveWhistler, Difficulty::Medium, 11)?;
    let background_k = match base.task().goal {
        TaskGoal::AdaptiveWhistler { background_k, .. } => background_k,
        _ => unreachable!(),
    };
    let mut group = VecEnv::fork_group(&base, 3)?;
    let solvers = [
        ("picard", SolverProposal::Picard),
        ("anderson4", SolverProposal::Anderson { depth: 4 }),
        (
            "newton_bg4",
            SolverProposal::NewtonBackground {
                krylov_dim: 4,
                background_k,
            },
        ),
    ];

    println!("task,policy,verified,steps_ok,steps_refused,credits,worst_err,digest_prefix");
    let mut done = [false; 3];
    while !done.iter().all(|&d| d) {
        let mut batch = Vec::with_capacity(3);
        for (idx, (_, solver)) in solvers.iter().enumerate() {
            if done[idx] {
                // Already finished; skip advancing via individual stepping below.
                batch.push(None);
            } else {
                batch.push(Some(Action::AdaptiveStep {
                    timestep: 0.005,
                    solver: *solver,
                    relaxation: 1.0,
                }));
            }
        }
        if batch.iter().all(Option::is_some) {
            let actions: Vec<Action> = batch.into_iter().map(Option::unwrap).collect();
            let outcomes = group.step_batch(actions, 3)?;
            for (idx, res) in outcomes.into_iter().enumerate() {
                let outcome = res?;
                assert!(outcome.is_certified());
                done[idx] = outcome.done;
            }
        } else {
            for (idx, act) in batch.into_iter().enumerate() {
                if let Some(action) = act {
                    let outcome = group.envs_mut()[idx].step(action)?;
                    assert!(outcome.is_certified());
                    done[idx] = outcome.done;
                }
            }
        }
    }

    for ((name, _), (verdict, transcript)) in solvers
        .iter()
        .zip(group.verdicts().into_iter().zip(group.transcripts()?))
    {
        assert!(verdict.verified);
        let bytes = transcript.encode_bytes()?;
        let decoded = Transcript::decode_bytes(&bytes)?;
        assert_eq!(replay_and_verify(&decoded)?, verdict);
        let hex = verdict.transcript_digest.to_hex();
        println!(
            "adaptive_whistler,{name},{},{},{},{},{:e},{}",
            verdict.verified,
            verdict.steps_accepted,
            verdict.steps_refused,
            verdict.total_work_credits,
            verdict.worst_certified_error,
            &hex[..16],
        );
    }

    // 2. Closed-loop resistive Hall control adjusting sinusoidal coil drive amplitude from
    // observed fluctuation energy while passing the coercivity and peak-current safety gates.
    let mut ctrl_env = RlvrEnv::from_seed(TaskKind::ResistiveControl, Difficulty::Easy, 3)?;
    let (target_lo, max_amp) = match ctrl_env.task().goal {
        TaskGoal::ResistiveControl {
            target_energy_lo,
            max_emf_amplitude,
            ..
        } => (target_energy_lo, max_emf_amplitude),
        _ => unreachable!(),
    };
    let mut obs = ctrl_env.observation()?;
    loop {
        let energy = obs
            .hall_diagnostics()
            .expect("ResistiveControl emits Hall-CT diagnostics")
            .fluctuation_energy;
        let drives = if energy < target_lo {
            let deficit_frac = ((target_lo - energy) / target_lo.max(1e-9)).clamp(0.0, 1.0);
            let amp = (max_amp * (0.8 + 0.2 * deficit_frac)).min(max_amp);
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
        let outcome = ctrl_env.step(Action::DrivenStep {
            timestep: 0.04,
            solver: SolverProposal::Anderson { depth: 4 },
            relaxation: 1.0,
            drives,
        })?;
        assert!(outcome.is_certified());
        obs = outcome.observation;
        if outcome.done {
            break;
        }
    }
    let ctrl_verdict = ctrl_env.verdict();
    assert!(ctrl_verdict.verified);
    let ctrl_decoded = Transcript::decode_bytes(&ctrl_env.transcript()?.encode_bytes()?)?;
    assert_eq!(replay_and_verify(&ctrl_decoded)?, ctrl_verdict);
    println!(
        "resistive_control,coil_anderson4,{},{},{},{},{:e},{}",
        ctrl_verdict.verified,
        ctrl_verdict.steps_accepted,
        ctrl_verdict.steps_refused,
        ctrl_verdict.total_work_credits,
        ctrl_verdict.worst_certified_error,
        &ctrl_verdict.transcript_digest.to_hex()[..16],
    );

    // 3. Tier-1 branch continuation witness synthesis.
    let mut branch_env = RlvrEnv::from_seed(TaskKind::BranchWitnessSynthesis, Difficulty::Easy, 5)?;
    let branch_out = branch_env.step(Action::BranchWitness {
        slabs: 4,
        attach_point: true,
    })?;
    assert!(branch_out.is_certified());
    assert!(matches!(
        branch_out.gates.certificate,
        Some(CertificateRecord::BranchWitness {
            point_attached: true,
            ..
        })
    ));
    let branch_verdict = branch_env.verdict();
    assert!(branch_verdict.verified);
    let branch_decoded = Transcript::decode_bytes(&branch_env.transcript()?.encode_bytes()?)?;
    assert_eq!(replay_and_verify(&branch_decoded)?, branch_verdict);
    println!(
        "branch_witness,slabs4_attached,{},{},{},{},{:e},{}",
        branch_verdict.verified,
        branch_verdict.steps_accepted,
        branch_verdict.steps_refused,
        branch_verdict.total_work_credits,
        branch_verdict.worst_certified_error,
        &branch_verdict.transcript_digest.to_hex()[..16],
    );

    // 4. Layered material wave design (WaveGraph::Corrected): flat guess refused, 4-cell stencil certified.
    let mut mat_env = RlvrEnv::from_seed(TaskKind::MaterialWaveDesign, Difficulty::Medium, 3)?;
    let rho = match &mat_env.task().goal {
        TaskGoal::MaterialWaveDesign {
            target_reciprocal, ..
        } => target_reciprocal.clone(),
        _ => unreachable!(),
    };
    let n = rho.len();
    let flat_guess = mat_env.step(Action::MaterialProfile {
        hall_coefficients: vec![0.25; n],
        timestep: 0.015625,
    })?;
    assert_eq!(flat_guess.verdict, VerdictKind::Refuted);

    let corrected: Vec<f64> = (0..n)
        .map(|i| {
            let r_m1 = rho[(i + n - 1) % n];
            let r_0 = rho[i];
            let r_p1 = rho[(i + 1) % n];
            let r_p2 = rho[(i + 2) % n];
            8.0 / f64::from(r_m1 + 3 * r_0 + 3 * r_p1 + r_p2)
        })
        .collect();
    let mat_out = mat_env.step(Action::MaterialProfile {
        hall_coefficients: corrected,
        timestep: 0.015625,
    })?;
    assert!(mat_out.is_certified());
    let mat_verdict = mat_env.verdict();
    assert!(mat_verdict.verified);
    let mat_decoded = Transcript::decode_bytes(&mat_env.transcript()?.encode_bytes()?)?;
    assert_eq!(replay_and_verify(&mat_decoded)?, mat_verdict);
    println!(
        "material_wave_design,corrected_stencil,{},{},{},{},{:e},{}",
        mat_verdict.verified,
        mat_verdict.steps_accepted,
        mat_verdict.steps_refused,
        mat_verdict.total_work_credits,
        mat_verdict.worst_certified_error,
        &mat_verdict.transcript_digest.to_hex()[..16],
    );

    // 5. Coupled 3D periodic Stokes-MHD shear braking via JSON-decoded Anderson induction actions.
    let mut stokes_env = RlvrEnv::from_seed(TaskKind::StokesShearControl, Difficulty::Medium, 11)?;
    let stokes_action = Action::from_json(
        r#"{"kind":"stokes_step","timestep":0.12,"induction":[0.0,0.7,0.7],"anderson_depth":4}"#,
    )?;
    loop {
        let outcome = stokes_env.step(stokes_action.clone())?;
        assert!(outcome.is_certified());
        if outcome.done {
            break;
        }
    }
    let stokes_verdict = stokes_env.verdict();
    assert!(stokes_verdict.verified);
    let stokes_decoded = Transcript::decode_bytes(&stokes_env.transcript()?.encode_bytes()?)?;
    assert_eq!(replay_and_verify(&stokes_decoded)?, stokes_verdict);
    println!(
        "stokes_shear_control,anderson4_json,{},{},{},{},{:e},{}",
        stokes_verdict.verified,
        stokes_verdict.steps_accepted,
        stokes_verdict.steps_refused,
        stokes_verdict.total_work_credits,
        stokes_verdict.worst_certified_error,
        &stokes_verdict.transcript_digest.to_hex()[..16],
    );

    // 6. Split-safe BenchmarkSuite across all five families on EvalSplit::Test with JSON report output.
    let suite = BenchmarkSuite::all_families(EvalSplit::Test, Difficulty::Easy, 1)?;
    let report = suite.evaluate(|env: &RlvrEnv, obs: &Observation| match &env.task().goal {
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
            let energy = obs
                .hall_diagnostics()
                .expect("Hall-CT diagnostics")
                .fluctuation_energy;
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
                .map(|i| 2.0 / f64::from(target_reciprocal[(i + n - 1) % n] + target_reciprocal[i]))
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
    })?;
    assert_eq!(report.verified_episodes, report.total_episodes);
    // Keep stdout strictly 8-column CSV; emit the full JSON SuiteReport on stderr.
    let report_json = report.to_json()?;
    eprintln!("{report_json}");

    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    run_demo()
}

#[test]
fn rlvr_rollout_example_runs_and_verifies_all_five_families() {
    run_demo().expect("RLVR rollout example succeeds and replays identically");
}
