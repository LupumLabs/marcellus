//! Nine fixed episodes. State snapshots never reconstruct a live owner.

use std::{collections::TryReserveError, error::Error, fmt};

use navier::{
    NumericalError,
    hybrid::{
        DelayBudget, DelayObservation, Horizon, HybridError, MassTolerance, Particle, Simulation,
        State,
        program::{
            AdmissionError, AuditedDispatch, AuditedOwner, AuditedReleaseResult, Execution, Fuel,
            Instruction, Next, Owner, Program, Target,
        },
    },
    inventory::{InventoryBudget, InventoryError, InventoryPolicy},
    periodic::PeriodicTransport,
    reference::release::audit::AuditBudget,
};

pub const TOTAL_AMOUNT: f64 = 18.0;
pub const TOTAL_TOLERANCE: f64 = 1e-12 + TOTAL_AMOUNT * 1e-12;
pub const POST_RELEASE_MIN_CHANGE: f64 = 1e-3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scenario {
    ObservationStop,
    ObservationContinue,
    Cancellation,
    InventoryWork,
    AuditRetry,
    Dimension65,
    PostReleaseEvolution,
    SameEndpointEmptyChecker,
    SameEndpointAvailableChecker,
}

pub const SCENARIOS: [Scenario; 9] = [
    Scenario::ObservationStop,
    Scenario::ObservationContinue,
    Scenario::Cancellation,
    Scenario::InventoryWork,
    Scenario::AuditRetry,
    Scenario::Dimension65,
    Scenario::PostReleaseEvolution,
    Scenario::SameEndpointEmptyChecker,
    Scenario::SameEndpointAvailableChecker,
];

impl Scenario {
    pub const fn name(self) -> &'static str {
        match self {
            Self::ObservationStop => "1a-checker-selects-stop",
            Self::ObservationContinue => "1b-checker-selects-later-horizon",
            Self::Cancellation => "2-cancel-after-one-commit",
            Self::InventoryWork => "3-checker-refuses-third-call",
            Self::AuditRetry => "4-explicit-audit-credit-retry",
            Self::Dimension65 => "5-charged-dimension-65",
            Self::PostReleaseEvolution => "6-evolve-returned-released-owner",
            Self::SameEndpointEmptyChecker => "7a-refused-return-with-empty-checker",
            Self::SameEndpointAvailableChecker => "7b-refused-return-with-one-checker",
        }
    }
}

#[derive(Debug)]
pub enum EpisodeError {
    Transport(NumericalError),
    Simulation(HybridError),
    Policy(InventoryError),
    Admission(AdmissionError),
    InvalidFixedHorizon(f64),
    FieldDimension { before: usize, after: usize },
}

impl fmt::Display for EpisodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Transport(error) => write!(f, "building the fixed periodic transport: {error}"),
            Self::Simulation(error) => write!(f, "building the fixed simulation: {error}"),
            Self::Policy(error) => write!(f, "building the fixed checker policy: {error}"),
            Self::Admission(error) => write!(f, "admitting the fixed source: {error}"),
            Self::InvalidFixedHorizon(time) => write!(f, "invalid fixed horizon {time}"),
            Self::FieldDimension { before, after } => {
                write!(
                    f,
                    "comparing field snapshots with {before} and {after} cells"
                )
            }
        }
    }
}

impl Error for EpisodeError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Transport(error) => Some(error),
            Self::Simulation(error) => Some(error),
            Self::Policy(error) => Some(error),
            Self::Admission(error) => Some(error),
            Self::InvalidFixedHorizon(_) | Self::FieldDimension { .. } => None,
        }
    }
}

/// Observation only: this type has no constructor for a live simulation/owner.
#[derive(Debug, Clone, PartialEq)]
pub struct Snapshot {
    pub state: State,
    pub delays: DelayBudget,
    pub marking: Vec<u64>,
    pub actions: u64,
    pub checks: u64,
    pub fuel: usize,
    pub audits: usize,
}

impl Snapshot {
    pub fn observe(owner: &AuditedOwner) -> Self {
        let control = owner.control();
        Self {
            state: control.simulation.state().clone(),
            delays: control.simulation.delay_budget(),
            marking: control.simulation.marking().to_vec(),
            actions: control.simulation.remaining_actions(),
            checks: control.checks.remaining(),
            fuel: control.fuel.remaining(),
            audits: owner.audit_remaining(),
        }
    }
}

pub struct Run {
    pub label: &'static str,
    pub source_instructions: usize,
    pub cancellation_checks: usize,
    pub before: Snapshot,
    pub after: Snapshot,
    pub execution: Result<Execution<AuditedReleaseResult>, TryReserveError>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OwnerFlow {
    OneCall,
    ReturnedOwner,
    /// An intervention breaks equality of the full audited-owner endpoints.
    NewAuditCredit {
        inflow: usize,
        discarded: usize,
    },
}

pub struct Trace {
    pub scenario: Scenario,
    pub flow: OwnerFlow,
    pub runs: Vec<Run>,
    pub returned: AuditedOwner,
}

fn fixture(cells: usize, checks: u64, audits: usize) -> Result<AuditedOwner, EpisodeError> {
    let transport =
        PeriodicTransport::new(cells, 1.0, 0.03125, 0.125).map_err(EpisodeError::Transport)?;
    let simulation = Simulation::new(
        transport,
        vec![1.0; cells],
        Particle {
            position: 0.8125,
            salt_amount: 2.0,
        },
        1,
        DelayBudget {
            attempts: 4,
            accepted: 4,
        },
        MassTolerance {
            absolute: 1e-12,
            relative: 1e-12,
        },
    )
    .map_err(EpisodeError::Simulation)?;
    Ok(AuditedOwner::new(
        Owner {
            simulation,
            checks: InventoryBudget::new(checks),
            fuel: Fuel::new(4),
        },
        AuditBudget::new(audits),
    ))
}

fn policy() -> Result<InventoryPolicy, EpisodeError> {
    InventoryPolicy::new(16, 1, 1_000_000_000).map_err(EpisodeError::Policy)
}

fn horizon(time: f64) -> Result<Horizon, EpisodeError> {
    Horizon::new(time).ok_or(EpisodeError::InvalidFixedHorizon(time))
}

fn linear(times: &[f64]) -> Result<Program, EpisodeError> {
    let source = times
        .iter()
        .enumerate()
        .map(|(index, &time)| {
            Ok(Instruction {
                horizon: horizon(time)?,
                next: Next::Always(if index + 1 == times.len() {
                    Target::Stop
                } else {
                    Target::Instruction(index + 1)
                }),
            })
        })
        .collect::<Result<Vec<_>, EpisodeError>>()?;
    Program::new(&source).map_err(EpisodeError::Admission)
}

fn observed_source() -> Result<Program, EpisodeError> {
    Program::new(&[
        Instruction {
            horizon: horizon(0.25)?,
            next: Next::Observe {
                observation: DelayObservation::CheckerCredit,
                when_true: Target::Instruction(1),
                when_false: Target::Stop,
            },
        },
        Instruction {
            horizon: horizon(0.5)?,
            next: Next::Always(Target::Stop),
        },
    ])
    .map_err(EpisodeError::Admission)
}

fn invoke(
    label: &'static str,
    source: &Program,
    source_instructions: usize,
    policy: InventoryPolicy,
    owner: AuditedOwner,
    mut cancelled: impl FnMut() -> bool,
) -> (Run, AuditedOwner) {
    let before = Snapshot::observe(&owner);
    let mut cancellation_checks = 0;
    let AuditedDispatch { execution, owner } =
        source.execute_then_audited_release(owner, policy, || {
            cancellation_checks += 1;
            cancelled()
        });
    let after = Snapshot::observe(&owner);
    (
        Run {
            label,
            source_instructions,
            cancellation_checks,
            before,
            after,
            execution,
        },
        owner,
    )
}

/// Executes one fixed trace. Every second invocation consumes the actual first return.
pub fn run_scenario(scenario: Scenario) -> Result<Trace, EpisodeError> {
    let (cells, checks, audits) = match scenario {
        Scenario::ObservationStop => (16, 1, 2),
        Scenario::InventoryWork => (16, 2, 2),
        Scenario::AuditRetry => (16, 4, 0),
        Scenario::Dimension65 => (65, 4, 2),
        Scenario::SameEndpointEmptyChecker => (16, 1, 0),
        Scenario::SameEndpointAvailableChecker => (16, 2, 0),
        _ => (16, 4, 2),
    };
    let (first_source, count) = match scenario {
        Scenario::ObservationStop | Scenario::ObservationContinue => (observed_source()?, 2),
        Scenario::Dimension65 => (linear(&[])?, 0),
        Scenario::InventoryWork => (linear(&[0.25, 0.5, 0.75])?, 3),
        Scenario::SameEndpointEmptyChecker | Scenario::SameEndpointAvailableChecker => {
            (linear(&[0.25])?, 1)
        }
        _ => (linear(&[0.25, 0.5])?, 2),
    };
    let second_source = match scenario {
        Scenario::AuditRetry => Some((linear(&[])?, 0)),
        Scenario::PostReleaseEvolution => Some((linear(&[0.75])?, 1)),
        Scenario::SameEndpointEmptyChecker | Scenario::SameEndpointAvailableChecker => {
            Some((linear(&[0.5])?, 1))
        }
        _ => None,
    };
    let policy = policy()?;
    // Finish fallible source admission before acquiring an owner or committing work.
    let mut runs = Vec::with_capacity(if second_source.is_some() { 2 } else { 1 });
    let owner = fixture(cells, checks, audits)?;
    let mut polls = 0;
    let (first, returned) = invoke("call-1", &first_source, count, policy, owner, || {
        polls += 1;
        matches!(scenario, Scenario::Cancellation) && polls == 2
    });
    // The native allocation refusal returns custody. No automatic retry follows it.
    let allocation_refused = first.execution.is_err();
    runs.push(first);
    if allocation_refused {
        return Ok(Trace {
            scenario,
            flow: OwnerFlow::OneCall,
            runs,
            returned,
        });
    }
    let (returned, flow) = if let Some((source, count)) = second_source {
        let (owner, flow) = if matches!(scenario, Scenario::AuditRetry) {
            // Consume the actual return; only its audit budget is replaced by declared inflow.
            let (control, spent_audit) = returned.into_parts();
            let discarded = spent_audit.remaining();
            let new_audit_credit = AuditBudget::new(1);
            let retry_owner = AuditedOwner::new(control, new_audit_credit);
            (
                retry_owner,
                OwnerFlow::NewAuditCredit {
                    inflow: 1,
                    discarded,
                },
            )
        } else {
            (returned, OwnerFlow::ReturnedOwner)
        };
        let (second, returned) = invoke("call-2", &source, count, policy, owner, || false);
        runs.push(second);
        (returned, flow)
    } else {
        (returned, OwnerFlow::OneCall)
    };
    Ok(Trace {
        scenario,
        flow,
        runs,
        returned,
    })
}

/// Freshly derives words from the independent physical snapshots and returned receipt.
pub fn audit_matches_physical_return(run: &Run) -> Option<bool> {
    let navier::hybrid::program::Termination::Completed(Ok((retired, _, audit))) =
        &run.execution.as_ref().ok()?.termination
    else {
        return None;
    };
    let source: Vec<_> = retired
        .dissolved()
        .iter()
        .map(|amount| amount.to_bits())
        .collect();
    let candidate: Vec<_> = run
        .after
        .state
        .dissolved()
        .iter()
        .map(|amount| amount.to_bits())
        .collect();
    let Some(particle) = retired.particle() else {
        return Some(false);
    };
    let words = audit.words();
    Some(
        words.source == source
            && words.candidate == candidate
            && words.length == 1.0_f64.to_bits()
            && words.position == particle.position.to_bits()
            && words.stock == particle.salt_amount.to_bits(),
    )
}

pub fn field_change(before: &State, after: &State) -> Result<(usize, f64), EpisodeError> {
    if before.dissolved().len() != after.dissolved().len() {
        return Err(EpisodeError::FieldDimension {
            before: before.dissolved().len(),
            after: after.dissolved().len(),
        });
    }
    Ok(before.dissolved().iter().zip(after.dissolved()).fold(
        (0, 0.0_f64),
        |(changed, norm), (before, after)| {
            (
                changed + usize::from(before.to_bits() != after.to_bits()),
                norm.max((after - before).abs()),
            )
        },
    ))
}
