//! Seeded Hall episodes must give the same bits on every platform.
//!
//! The Stokes episodes also depend on the platform sine and on RustFFT, so their bits may differ
//! elsewhere. Those tests are ignored by default. To compare a platform with the recorded one:
//!
//! ```sh
//! cargo test --locked --features rlvr --test rlvr_portable_replay -- --include-ignored
//! ```
//!
//! Each fixture line covers one episode: every observation, feature vector, gate report, bound
//! and verdict goes into its digest. A Hall digest that differs on one platform only means a
//! platform-dependent operation reached the solver or the observation path. A digest that
//! differs on every platform means the episodes themselves changed.

#![allow(clippy::disallowed_methods)]

use std::fmt::Write as _;

use mhd::rlvr::{
    Action, BaselinePolicy, CoilDrive, Difficulty, Observation, RlvrEnv, SolverProposal, TaskGoal,
    TaskKind, Transcript, action_space_spec, decode_normalized_action, replay_and_verify,
};

const FIXTURE: &str = include_str!("fixtures/rlvr_portable_replay.txt");
const MAX_STEPS: usize = 8;

const SOLVERS: [SolverProposal; 8] = [
    SolverProposal::Picard,
    SolverProposal::Anderson { depth: 1 },
    SolverProposal::Anderson { depth: 3 },
    SolverProposal::Anderson { depth: 8 },
    SolverProposal::Newton { krylov_dim: 1 },
    SolverProposal::Newton { krylov_dim: 5 },
    SolverProposal::Newton { krylov_dim: 32 },
    SolverProposal::NewtonBackground {
        krylov_dim: 8,
        background_k: 0.0,
    },
];

#[derive(Clone, Copy)]
enum Policy {
    Baseline(BaselinePolicy),
    /// Uniform normalized actions, including ones the environment refuses.
    Random,
    /// Every proposal engine and coupling depth in turn.
    Solvers,
}

const POLICIES: [(&str, Policy); 4] = [
    ("zero", Policy::Baseline(BaselinePolicy::ZeroControl)),
    (
        "heuristic",
        Policy::Baseline(BaselinePolicy::HeuristicClosedLoop),
    ),
    ("random", Policy::Random),
    ("solvers", Policy::Solvers),
];

/// 64-bit FNV-1a over the wire format, which keeps every bit of a value, and the feature bits.
struct Digest(u64);

impl std::fmt::Write for Digest {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        for byte in s.bytes() {
            self.0 = (self.0 ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3);
        }
        Ok(())
    }
}

impl Digest {
    fn observe(&mut self, env: &RlvrEnv, observation: &Observation) {
        let features = observation.to_feature_vector(env.task()).unwrap();
        self.write_str(&observation.to_json().unwrap()).unwrap();
        for feature in features {
            write!(self, " {:016x}", feature.to_bits()).unwrap();
        }
    }
}

struct SplitMix(u64);

impl SplitMix {
    /// A multiple of `2^-31` in `[-1, 1)`.
    fn next(&mut self) -> f64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        f64::from((z >> 32) as u32 as i32) / 2_147_483_648.0
    }
}

fn random_action(env: &RlvrEnv, rng: &mut SplitMix) -> Action {
    let dim = action_space_spec(env.task()).unwrap().dim;
    let raw: Vec<f64> = (0..dim).map(|_| rng.next()).collect();
    decode_normalized_action(env.task(), &raw).unwrap()
}

fn solver_action(env: &RlvrEnv, step: usize, rng: &mut SplitMix) -> Action {
    let solver = SOLVERS[step % SOLVERS.len()];
    let relaxation = if step.is_multiple_of(2) { 1.0 } else { 0.75 };
    match env.task().goal {
        TaskGoal::AdaptiveWhistler {
            max_timestep,
            background_k,
            ..
        } => Action::AdaptiveStep {
            timestep: max_timestep * 0.125,
            solver: match solver {
                SolverProposal::NewtonBackground { krylov_dim, .. } => {
                    SolverProposal::NewtonBackground {
                        krylov_dim,
                        background_k,
                    }
                }
                other => other,
            },
            relaxation,
        },
        TaskGoal::ResistiveControl {
            max_timestep,
            max_emf_amplitude,
            ..
        } => Action::DrivenStep {
            timestep: max_timestep * 0.375,
            solver,
            relaxation,
            drives: vec![CoilDrive {
                axis: (step % 3) as u8,
                wavevector: [1, -1, 2],
                amplitude: max_emf_amplitude * 0.25,
                phase_rad: rng.next(),
            }],
        },
        TaskGoal::StokesShearControl {
            max_timestep,
            max_induction_tesla,
            ..
        } => Action::StokesStep {
            timestep: max_timestep * 0.0625,
            induction: [0.75, -0.25, 0.5].map(|b| b * max_induction_tesla),
            anderson_depth: [0, 1, 2, 4, 8, 16, 32, 3][step % 8],
        },
        _ => unreachable!("the other families take no solver choice"),
    }
}

fn episode(
    kind: TaskKind,
    difficulty: Difficulty,
    seed: u64,
    policy: Policy,
    max_steps: usize,
) -> String {
    let mut env = RlvrEnv::from_seed(kind, difficulty, seed).unwrap();
    let mut digest = Digest(0xcbf2_9ce4_8422_2325);
    let mut rng = SplitMix(seed);
    let mut observation = env.observation().unwrap();
    digest.observe(&env, &observation);
    for step in 0..max_steps {
        if env.is_done() {
            break;
        }
        let action = match policy {
            Policy::Baseline(baseline) => baseline.act(&env, &observation),
            Policy::Random => random_action(&env, &mut rng),
            Policy::Solvers => solver_action(&env, step, &mut rng),
        };
        let outcome = env.step(action).unwrap();
        digest.write_str(&outcome.to_json().unwrap()).unwrap();
        observation = outcome.observation;
        digest.observe(&env, &observation);
    }
    let verdict = env.verdict();
    let bytes = env.transcript().unwrap().encode_bytes().unwrap();
    let transcript = Transcript::decode_bytes(&bytes).unwrap();
    assert_eq!(replay_and_verify(&transcript).unwrap(), verdict);
    digest.write_str(&verdict.to_json().unwrap()).unwrap();
    format!(
        "{} accepted, {} refused, {:016x}",
        verdict.steps_accepted, verdict.steps_refused, digest.0
    )
}

fn check(kind: TaskKind) {
    let name = format!("{kind:?}");
    let mut actual = String::new();
    for difficulty in [Difficulty::Easy, Difficulty::Medium, Difficulty::Hard] {
        for (label, policy) in POLICIES {
            let has_solvers = !matches!(
                kind,
                TaskKind::BranchWitnessSynthesis | TaskKind::MaterialWaveDesign
            );
            if matches!(policy, Policy::Solvers) && !has_solvers {
                continue;
            }
            let line = episode(kind, difficulty, 11, policy, MAX_STEPS);
            writeln!(actual, "{name} {difficulty:?} {label}: {line}").unwrap();
        }
        // Even seeds of this family ask for damping. Run them until the environment ends.
        if kind == TaskKind::ResistiveControl {
            let policy = Policy::Baseline(BaselinePolicy::HeuristicClosedLoop);
            let line = episode(kind, difficulty, 12, policy, usize::MAX);
            writeln!(actual, "{name} {difficulty:?} finished: {line}").unwrap();
        }
    }
    let expected: String = FIXTURE
        .lines()
        .filter(|line| line.split(' ').next() == Some(&name))
        .flat_map(|line| [line, "\n"])
        .collect();
    assert!(
        actual == expected,
        "expected:\n{expected}\nactual:\n{actual}"
    );
}

/// Navier takes its Fourier symbols from the platform sine. The seeded Stokes grid has four
/// cells per axis, so it needs only these two values. A failure here explains one in the
/// Stokes episodes.
#[test]
#[ignore = "depends on the platform sine"]
fn platform_sine_on_the_seeded_stokes_grid() {
    use std::f64::consts::{FRAC_PI_2, FRAC_PI_4};
    assert_eq!(FRAC_PI_4.sin().to_bits(), 0x3fe6_a09e_667f_3bcc);
    assert_eq!(FRAC_PI_2.sin(), 1.0);
}

#[test]
fn adaptive_whistler_replays_on_every_platform() {
    check(TaskKind::AdaptiveWhistler);
}

#[test]
fn resistive_control_replays_on_every_platform() {
    check(TaskKind::ResistiveControl);
}

#[test]
fn branch_witness_replays_on_every_platform() {
    check(TaskKind::BranchWitnessSynthesis);
}

#[test]
fn material_wave_replays_on_every_platform() {
    check(TaskKind::MaterialWaveDesign);
}

#[test]
#[ignore = "depends on the platform sine and RustFFT"]
fn stokes_control_matches_the_recorded_platforms() {
    check(TaskKind::StokesShearControl);
}
