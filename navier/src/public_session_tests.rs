//! A bounded caller over the actual guarded APIs, for private extraction only.

use crate::{
    hybrid::{
        GuardedBeginError, GuardedEpisode, GuardedEpisodeDelay, GuardedRun, GuardedRunError,
        GuardedRunInstruction, GuardedRunOutcome, GuardedRunStop, program::Fuel,
    },
    reference::{
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{
            CellGuardBudget, EndpointBudget, EndpointLimit,
            polygon::{PolygonBudget, PolygonCaptureBudget},
        },
    },
};

#[expect(
    clippy::large_enum_variant,
    reason = "Retain the actual bounded commit receipt inline without allocation."
)]
pub enum SessionReport {
    Committed(GuardedEpisodeDelay),
    Canceled(GuardedRunStop),
    Refused(GuardedRunError),
    BeginRefused(GuardedBeginError),
}

pub enum SecondBeginReport {
    Canceled,
    Refused(GuardedBeginError),
}

pub struct SessionPairReport {
    pub first: SessionReport,
    pub second: SecondBeginReport,
    pub fuel: Fuel,
}

fn settle(outcome: GuardedRunOutcome<'_>) -> (SessionReport, Fuel) {
    match outcome {
        GuardedRunOutcome::Ready { prepared, fuel } => {
            (SessionReport::Committed(prepared.commit()), fuel)
        }
        GuardedRunOutcome::Pending { run, stop } => (SessionReport::Canceled(stop), run.cancel()),
        GuardedRunOutcome::Refused { run, error } => (SessionReport::Refused(error), run.cancel()),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "Keep each independent budget borrow explicit in the extracted caller."
)]
pub fn first_session(
    owner: &mut GuardedEpisode,
    target: f64,
    limit: EndpointLimit,
    fuel: Fuel,
    first: &[GuardedRunInstruction<'_>],
    second: &[GuardedRunInstruction<'_>],
    rhs: &mut RhsBudget,
    endpoint: &mut EndpointBudget,
    polygon: &mut PolygonBudget,
    capture: &mut PolygonCaptureBudget,
    guards: &mut CellGuardBudget,
) -> (SessionReport, Fuel) {
    let run = match GuardedRun::begin(owner, target, limit, fuel, rhs, endpoint) {
        Ok(run) => run,
        Err(refusal) => {
            let (fuel, error) = refusal.into_parts();
            return (SessionReport::BeginRefused(error), fuel);
        }
    };
    match run.run(first, polygon, capture, guards) {
        GuardedRunOutcome::Pending { run, .. } => settle(run.run(second, polygon, capture, guards)),
        terminal => settle(terminal),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "Keep both targets and independent resource borrows explicit across rebegin."
)]
pub fn session_then_begin(
    owner: &mut GuardedEpisode,
    first_target: f64,
    second_target: f64,
    limit: EndpointLimit,
    fuel: Fuel,
    first: &[GuardedRunInstruction<'_>],
    second: &[GuardedRunInstruction<'_>],
    rhs: &mut RhsBudget,
    endpoint: &mut EndpointBudget,
    polygon: &mut PolygonBudget,
    capture: &mut PolygonCaptureBudget,
    guards: &mut CellGuardBudget,
) -> SessionPairReport {
    let (first, fuel) = first_session(
        owner,
        first_target,
        limit,
        fuel,
        first,
        second,
        rhs,
        endpoint,
        polygon,
        capture,
        guards,
    );
    let (second, fuel) = match GuardedRun::begin(owner, second_target, limit, fuel, rhs, endpoint) {
        Ok(run) => (SecondBeginReport::Canceled, run.cancel()),
        Err(refusal) => {
            let (fuel, error) = refusal.into_parts();
            (SecondBeginReport::Refused(error), fuel)
        }
    };
    SessionPairReport {
        first,
        second,
        fuel,
    }
}

// Scoped copies of the accepted public guarded-episode regression fixtures.
use crate::{
    hybrid::{
        CellDelayBoundary, DelayBudget, EpisodeSnapshot, GuardedAnalysisError, MassTolerance,
        Particle, ReferenceEpisode, Simulation,
    },
    periodic::PeriodicTransport,
    reference::{
        duration::Duration,
        observation::Threshold,
        operations::FiniteBinary64,
        transport::periodic::audit::polygon::{PolygonError, PolygonSlab},
    },
};

const H: f64 = 1.0 / 16.0;
const DELAYS: DelayBudget = DelayBudget {
    attempts: 8,
    accepted: 8,
};

fn duration(value: f64) -> Duration {
    Duration::from_bits(value.to_bits()).unwrap()
}
fn limit(value: f64) -> EndpointLimit {
    EndpointLimit::from_bits(value.to_bits()).unwrap()
}
fn boundary(cell: usize, threshold: f64) -> CellDelayBoundary {
    CellDelayBoundary::new(cell, Threshold::from_bits(threshold.to_bits()).unwrap())
}
fn simulation_with_packet(
    field: Vec<f64>,
    diffusivity: f64,
    velocity: f64,
    packet: Particle,
    budget: DelayBudget,
) -> Simulation {
    let cells = field.len();
    Simulation::new(
        PeriodicTransport::new(cells, cells as f64, diffusivity, velocity).unwrap(),
        field,
        packet,
        3,
        budget,
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )
    .unwrap()
}
fn simulation(field: Vec<f64>, diffusivity: f64, budget: DelayBudget) -> Simulation {
    simulation_with_packet(
        field,
        diffusivity,
        0.0,
        Particle {
            position: 0.5,
            salt_amount: 0.1,
        },
        budget,
    )
}
fn episode(field: Vec<f64>, diffusivity: f64) -> ReferenceEpisode {
    simulation(field, diffusivity, DELAYS)
        .into_reference_episode()
        .unwrap()
}
fn uniform() -> ReferenceEpisode {
    episode(vec![1.0; 3], 0.0)
}
fn nodes(words: &[u64]) -> Vec<FiniteBinary64> {
    words
        .iter()
        .map(|word| FiniteBinary64::from_bits(*word).unwrap())
        .collect()
}
struct Work {
    rhs: RhsBudget,
    endpoint: EndpointBudget,
    polygon: PolygonBudget,
    guards: CellGuardBudget,
}
impl Work {
    fn new(rhs: usize, endpoint: usize, polygon: usize, guards: usize) -> Self {
        Self {
            rhs: RhsBudget::new(rhs),
            endpoint: EndpointBudget::new(endpoint),
            polygon: PolygonBudget::new(polygon),
            guards: CellGuardBudget::new(guards),
        }
    }
    fn left(&self) -> [usize; 4] {
        [
            self.rhs.remaining(),
            self.endpoint.remaining(),
            self.polygon.remaining(),
            self.guards.remaining(),
        ]
    }
}
fn assert_same_cut(before: &EpisodeSnapshot, after: &EpisodeSnapshot) {
    assert_eq!(after.origin(), before.origin());
    assert_eq!(after.field(), before.field());
    assert_eq!(after.time_bits(), before.time_bits());
    assert_eq!(after.packet_bits(), before.packet_bits());
    assert_eq!(after.radius(), before.radius());
    assert_eq!(after.elapsed(), before.elapsed());
    assert_eq!(after.ordinal(), before.ordinal());
    assert_eq!(after.packet_status(), before.packet_status());
    assert_eq!(after.remaining_actions(), before.remaining_actions());
    assert_eq!(after.marking(), before.marking());
    assert_eq!(
        after.delay_budget().accepted,
        before.delay_budget().accepted
    );
}
fn assert_refusal_cut(owner: &GuardedEpisode, before: &EpisodeSnapshot, attempts: u64) {
    let after = owner.episode().snapshot();
    assert_same_cut(before, &after);
    assert_eq!(
        after.delay_budget().attempts,
        before.delay_budget().attempts - attempts
    );
}

fn committed_then_begin_canceled() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let source_ptr = owner.episode().state().dissolved().as_ptr();
    let endpoint = nodes(before.field());
    let valid = [PolygonSlab::new(duration(H), &endpoint)];
    let invalid_unused = [PolygonSlab::new(duration(0.0), &[])];
    let first = [
        GuardedRunInstruction::Resume,
        GuardedRunInstruction::ReplaceAnalysis(&valid),
    ];
    let second = [
        GuardedRunInstruction::Resume,
        GuardedRunInstruction::ReplaceAnalysis(&invalid_unused),
    ];
    let mut work = Work::new(4, 2, 2, 2);
    let mut capture = PolygonCaptureBudget::new(2);
    let pair = session_then_begin(
        &mut owner,
        H,
        2.0 * H,
        limit(1.0),
        Fuel::new(6),
        &first,
        &second,
        &mut work.rhs,
        &mut work.endpoint,
        &mut work.polygon,
        &mut capture,
        &mut work.guards,
    );
    let SessionReport::Committed(returned) = &pair.first else {
        panic!("expected commit");
    };
    assert!(matches!(pair.second, SecondBeginReport::Canceled));
    assert_eq!(pair.fuel.remaining(), 1);
    assert_eq!(work.left(), [0, 0, 1, 1]);
    assert_eq!(capture.remaining(), 1);
    let after = owner.episode().snapshot();
    assert_eq!(
        after.field(),
        owner
            .episode()
            .state()
            .dissolved()
            .iter()
            .map(|value| value.to_bits())
            .collect::<Vec<_>>()
    );
    assert_eq!(after.time_bits(), H.to_bits());
    assert_eq!(after.origin(), before.origin());
    assert_eq!(after.ordinal(), before.ordinal() + 1);
    assert_eq!(after.remaining_actions(), before.remaining_actions());
    assert_eq!(after.marking(), before.marking());
    assert_eq!(
        after.delay_budget(),
        DelayBudget {
            attempts: before.delay_budget().attempts - 2,
            accepted: before.delay_budget().accepted - 1,
        }
    );
    let committed = returned.delay().snapshot();
    assert_eq!(committed.field(), after.field());
    assert_eq!(committed.time_bits(), after.time_bits());
    assert_eq!(committed.ordinal(), after.ordinal());
    assert_eq!(
        committed.delay_budget().attempts,
        before.delay_budget().attempts - 1
    );
    assert_eq!(returned.delay().retired().dissolved().as_ptr(), source_ptr);
    assert_eq!(returned.delay().assessment().candidate(), after.field());
    assert_eq!(
        returned.delay().assessment().audit().words().source,
        before.field()
    );
    assert_eq!(returned.interval().source(), &before);
    assert_eq!(
        returned.interval().slab_endpoint(0).unwrap(),
        before.field()
    );
    println!(
        "commit -> second begin canceled: fuel=1 work=[0,0,1,1] capture=1 attempts=2 accepted=1"
    );
}

fn pending_then_begin_canceled() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let source_ptr = owner.episode().state().dissolved().as_ptr();
    let plan = [GuardedRunInstruction::Resume];
    let mut work = Work::new(4, 2, 2, 2);
    let mut capture = PolygonCaptureBudget::new(2);
    let pair = session_then_begin(
        &mut owner,
        H,
        H,
        limit(1.0),
        Fuel::new(5),
        &plan,
        &plan,
        &mut work.rhs,
        &mut work.endpoint,
        &mut work.polygon,
        &mut capture,
        &mut work.guards,
    );
    assert!(matches!(
        pair.first,
        SessionReport::Canceled(GuardedRunStop::BatchEnded)
    ));
    assert!(matches!(pair.second, SecondBeginReport::Canceled));
    assert_eq!(pair.fuel.remaining(), 1);
    assert_eq!(work.left(), [0, 0, 2, 2]);
    assert_eq!(capture.remaining(), 2);
    assert_refusal_cut(&owner, &before, 2);
    assert_eq!(owner.episode().state().dissolved().as_ptr(), source_ptr);
    println!(
        "pending canceled -> second begin canceled: fuel=1 work=[0,0,2,2] capture=2 attempts=2 accepted=0"
    );
}

fn refused_then_begin_canceled() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let source_ptr = owner.episode().state().dissolved().as_ptr();
    let short = [FiniteBinary64::ZERO; 2];
    let malformed = [PolygonSlab::new(duration(H), &short)];
    let first = [GuardedRunInstruction::Resume];
    let second = [GuardedRunInstruction::ReplaceAnalysis(&malformed)];
    let mut work = Work::new(4, 2, 2, 2);
    let mut capture = PolygonCaptureBudget::new(2);
    let pair = session_then_begin(
        &mut owner,
        H,
        H,
        limit(1.0),
        Fuel::new(5),
        &first,
        &second,
        &mut work.rhs,
        &mut work.endpoint,
        &mut work.polygon,
        &mut capture,
        &mut work.guards,
    );
    assert!(matches!(
        pair.first,
        SessionReport::Refused(GuardedRunError::Analysis {
            instruction: 0,
            error: GuardedAnalysisError::Polygon(PolygonError::CellCount {
                slab: 0,
                actual: 2,
                expected: 3
            }),
        })
    ));
    assert!(matches!(pair.second, SecondBeginReport::Canceled));
    assert_eq!(pair.fuel.remaining(), 1);
    assert_eq!(work.left(), [0, 0, 1, 2]);
    assert_eq!(capture.remaining(), 2);
    assert_refusal_cut(&owner, &before, 2);
    assert_eq!(owner.episode().state().dissolved().as_ptr(), source_ptr);
    println!(
        "analysis refused/canceled -> second begin canceled: fuel=1 work=[0,0,1,2] capture=2 attempts=2 accepted=0"
    );
}

fn exhausted_begins_preserve_everything() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let source_ptr = owner.episode().state().dissolved().as_ptr();
    let plan = [GuardedRunInstruction::Resume];
    let mut work = Work::new(4, 2, 2, 2);
    let mut capture = PolygonCaptureBudget::new(2);
    let pair = session_then_begin(
        &mut owner,
        H,
        H,
        limit(1.0),
        Fuel::new(0),
        &plan,
        &plan,
        &mut work.rhs,
        &mut work.endpoint,
        &mut work.polygon,
        &mut capture,
        &mut work.guards,
    );
    assert!(matches!(
        pair.first,
        SessionReport::BeginRefused(GuardedBeginError::FuelExhausted)
    ));
    assert!(matches!(
        pair.second,
        SecondBeginReport::Refused(GuardedBeginError::FuelExhausted)
    ));
    assert_eq!(pair.fuel.remaining(), 0);
    assert_eq!(work.left(), [4, 2, 2, 2]);
    assert_eq!(capture.remaining(), 2);
    assert_eq!(owner.episode().snapshot(), before);
    assert_eq!(owner.episode().state().dissolved().as_ptr(), source_ptr);
    println!("both begins fuel-refused: fuel=0 work=[4,2,2,2] capture=2 attempts=0 accepted=0");
}

#[test]
#[ignore = "dedicated proof fixture: run with CARGO_PROFILE_TEST_OPT_LEVEL=1 and --ignored"]
fn concrete_public_sessions() {
    committed_then_begin_canceled();
    pending_then_begin_canceled();
    refused_then_begin_canceled();
    exhausted_begins_preserve_everything();
}
