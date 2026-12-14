//! Observable acceptance and custody checks for the owning stop-only capability.

#[path = "guarded_episode/pending.rs"]
mod pending;
#[path = "guarded_episode/run.rs"]
mod run;
#[path = "guarded_episode/witnesses.rs"]
mod witnesses;

use navier::{
    hybrid::{
        AuditedDelayError, CellDelayBoundary, DelayBudget, EpisodeError, EpisodePacketStatus,
        EpisodeSnapshot, GuardedAdmissionError, GuardedDelayBudgets, GuardedDelayError,
        GuardedEpisode, GuardedEpisodeDelay, HybridError, MassTolerance, Particle,
        ReferenceEpisode, Simulation,
    },
    periodic::{EndpointAssessmentError, PeriodicTransport},
    reference::{
        Register,
        duration::Duration,
        history::{AmountRadius, ElapsedTime, PositionRadius},
        observation::Threshold,
        operations::FiniteBinary64,
        release::audit::AuditBudget as ReleaseBudget,
        rhs::{AuditBudget as RhsBudget, AuditError as RhsError},
        transport::periodic::audit::{
            AuditedError, CellGuardBudget, CellGuardError, EndpointAuditError, EndpointBudget,
            EndpointConclusion, EndpointError, EndpointLimit,
            polygon::{PolygonBudget, PolygonError, PolygonSlab},
        },
    },
};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use proptest::prelude::*;

type Q = BigRational;
const H: f64 = 1.0 / 16.0;
const DELAYS: DelayBudget = DelayBudget {
    attempts: 8,
    accepted: 8,
};

fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

// Independent IEEE decoding; no production decoder or floating conversion.
fn decode(word: u64) -> Q {
    let exponent = ((word >> 52) & 0x7ff) as i32;
    assert_ne!(exponent, 0x7ff);
    let fraction = word & ((1_u64 << 52) - 1);
    let (significand, shift) = if exponent == 0 {
        (fraction, -1074)
    } else {
        ((1_u64 << 52) | fraction, exponent - 1075)
    };
    let mut numerator = BigInt::from(significand);
    if word >> 63 != 0 {
        numerator = -numerator;
    }
    if shift >= 0 {
        Q::from_integer(numerator << shift as usize)
    } else {
        Q::new(numerator, BigInt::from(1_u8) << (-shift) as usize)
    }
}

fn integer<const N: usize>(register: &Register<N>) -> BigInt {
    let bytes: Vec<_> = register
        .limbs()
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .collect();
    BigInt::from(BigUint::from_bytes_le(&bytes))
}

fn scaled<const N: usize>(register: &Register<N>, bits: usize) -> Q {
    Q::new(integer(register), BigInt::from(1_u8) << bits)
}

fn amount(radius: &AmountRadius) -> Q {
    scaled(radius.numerator(), 4297)
}

fn elapsed(time: &ElapsedTime) -> Q {
    scaled(time.numerator(), 1074)
}

fn position(radius: &PositionRadius) -> Q {
    scaled(radius.numerator(), 2148)
}

fn abs(value: Q) -> Q {
    if value < q(0, 1) { -value } else { value }
}

fn outward_amount(value: Q) -> Q {
    assert!(value >= q(0, 1));
    let scale = BigInt::from(1_u8) << 4297_usize;
    let raw = value * Q::from_integer(scale.clone());
    let mut ceiling = raw.to_integer();
    if Q::from_integer(ceiling.clone()) < raw {
        ceiling += 1;
    }
    Q::new(ceiling, scale)
}

// Assemble paired face fluxes, independently of the production residual rows.
fn operator(values: &[Q], rates: [u64; 2]) -> Vec<Q> {
    let right = decode(rates[0]);
    let left = decode(rates[1]);
    let mut result = vec![q(0, 1); values.len()];
    for tail in 0..values.len() {
        let head = (tail + 1) % values.len();
        let flux = &right * &values[tail] - &left * &values[head];
        result[tail] -= &flux;
        result[head] += flux;
    }
    result
}

fn polygon_charge(first: &[u64], last: &[u64], rates: [u64; 2], duration: u64) -> Q {
    assert_eq!(first.len(), last.len());
    let first: Vec<_> = first.iter().copied().map(decode).collect();
    let last: Vec<_> = last.iter().copied().map(decode).collect();
    let h = decode(duration);
    let mut norm = q(0, 1);
    for at in [&first, &last] {
        let applied = operator(at, rates);
        for cell in 0..first.len() {
            norm += abs(&last[cell] - &first[cell] - &h * &applied[cell]);
        }
    }
    norm / q(2, 1)
}

fn bits(values: &[f64]) -> Vec<u64> {
    values.iter().map(|value| value.to_bits()).collect()
}

fn nodes(words: &[u64]) -> Vec<FiniteBinary64> {
    words
        .iter()
        .map(|word| FiniteBinary64::from_bits(*word).unwrap())
        .collect()
}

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

    fn budgets(&mut self) -> GuardedDelayBudgets<'_> {
        GuardedDelayBudgets::new(
            &mut self.rhs,
            &mut self.endpoint,
            &mut self.polygon,
            &mut self.guards,
        )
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

fn refused<T>(result: Result<T, GuardedDelayError>) -> GuardedDelayError {
    match result {
        Err(error) => error,
        Ok(_) => panic!("expected guarded refusal"),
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

fn assert_committed(
    owner: &GuardedEpisode,
    before: &EpisodeSnapshot,
    returned: &GuardedEpisodeDelay,
    candidate: &navier::hybrid::State,
) {
    let delay = returned.delay();
    let after = delay.snapshot();
    assert_eq!(*after, owner.episode().snapshot());
    assert_eq!(owner.episode().state(), candidate);
    assert_eq!(bits(delay.retired().dissolved()), before.field());
    assert_eq!(after.field(), bits(candidate.dissolved()));
    assert_eq!(delay.assessment().candidate(), after.field());
    assert_eq!(delay.assessment().audit().words().source, before.field());
    assert_eq!(after.origin(), before.origin());
    assert_eq!(after.time_bits(), candidate.time().to_bits());
    assert_eq!(after.ordinal(), before.ordinal() + 1);
    assert_eq!(
        elapsed(after.elapsed()),
        elapsed(before.elapsed()) + decode(delay.assessment().duration().to_bits())
    );
    assert_eq!(
        amount(after.radius()),
        amount(before.radius()) + scaled(delay.assessment().numerator(), 4297)
    );
    assert_eq!(
        after.delay_budget(),
        DelayBudget {
            attempts: before.delay_budget().attempts - 1,
            accepted: before.delay_budget().accepted - 1,
        }
    );
    assert_eq!(after.remaining_actions(), before.remaining_actions());
    assert_eq!(after.marking(), before.marking());
    assert_eq!(returned.interval().source(), before);
    assert_eq!(
        returned.interval().duration_bits(),
        delay.assessment().duration().to_bits()
    );
    assert_eq!(returned.interval().rate_bits(), before.origin().rate_bits());
}

#[test]
fn admission_empty_overfull_and_invalid_cell_restores_the_actual_history() {
    let declarations = [
        (vec![], GuardedAdmissionError::Count { actual: 0 }),
        (
            vec![boundary(0, 100.0); 65],
            GuardedAdmissionError::Count { actual: 65 },
        ),
        (
            vec![boundary(1, 100.0), boundary(3, 100.0)],
            GuardedAdmissionError::Cell {
                entry: 1,
                cell: 3,
                cells: 3,
            },
        ),
    ];
    for (declaration, expected) in declarations {
        let mut raw = episode(vec![2.0, 1.0, 1.0], 1.0);
        raw.advance_until_audited(
            H,
            limit(1.0),
            &mut RhsBudget::new(2),
            &mut EndpointBudget::new(1),
        )
        .unwrap();
        let before = raw.snapshot();
        let refusal = match GuardedEpisode::new(raw, &declaration) {
            Err(refusal) => refusal,
            Ok(_) => panic!("expected declaration refusal"),
        };
        assert_eq!(refusal.error(), &expected);
        assert_eq!(refusal.episode().snapshot(), before);
        let (mut restored, cause) = refusal.into_parts();
        assert_eq!(cause, expected);
        assert_eq!(restored.snapshot(), before);
        let following = restored
            .advance_until_audited(
                2.0 * H,
                limit(1.0),
                &mut RhsBudget::new(2),
                &mut EndpointBudget::new(1),
            )
            .unwrap();
        assert_eq!(bits(following.retired().dissolved()), before.field());
        assert_eq!(restored.ordinal(), before.ordinal() + 1);
    }
}

#[test]
fn declaration_owns_repeated_ordered_entries_after_input_changes() {
    let expected = [boundary(2, 3.0), boundary(0, 2.0), boundary(2, 4.0)];
    let mut declaration = expected.to_vec();
    let mut owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
    declaration.fill(boundary(0, 0.0));
    drop(declaration);
    assert_eq!(owner.boundaries(), expected);
    let endpoint = nodes(owner.episode().snapshot().field());
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    let mut work = Work::new(2, 1, 1, 3);
    let prepared = owner
        .prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets())
        .unwrap();
    assert_eq!(prepared.interval().boundaries(), expected);
    assert_eq!(work.left(), [0; 4]);
    drop(prepared);
    assert_eq!(owner.boundaries(), expected);
}

fn successful_mode(raw: ReferenceEpisode) {
    let before = raw.snapshot();
    let endpoint = nodes(before.field());
    let declaration = [boundary(0, 100.0), boundary(2, 100.0)];
    let mut owner = GuardedEpisode::new(raw, &declaration).unwrap();
    let slabs = [
        PolygonSlab::new(duration(H / 2.0), &endpoint),
        PolygonSlab::new(duration(H / 2.0), &endpoint),
    ];
    let target = f64::from_bits(before.time_bits()) + H;
    let mut work = Work::new(2, 1, 1, 2);
    let prepared = owner
        .prepare_until_guarded(target, limit(0.0), &slabs, &mut work.budgets())
        .unwrap();
    let candidate = prepared.candidate().clone();
    assert_eq!(
        prepared.assessment().candidate(),
        bits(candidate.dissolved())
    );
    assert_eq!(prepared.interval().source(), &before);
    assert_eq!(prepared.interval().boundaries(), declaration);
    assert_eq!(work.left(), [0; 4]);
    let returned = prepared.commit();
    assert_committed(&owner, &before, &returned, &candidate);
    assert_eq!(elapsed(returned.interval().slab_cut(1).unwrap()), q(1, 16));
    assert!(returned.interval().slab_endpoint(2).is_none());
    assert!(returned.interval().slab_charge(2).is_none());
    match before.packet_status() {
        EpisodePacketStatus::Present(_) => {
            assert!(matches!(
                returned.delay().snapshot().packet_status(),
                EpisodePacketStatus::Present(_)
            ));
            assert_eq!(
                returned.delay().snapshot().packet_bits().unwrap().1,
                before.packet_bits().unwrap().1
            );
        }
        _ => assert_eq!(
            returned.delay().snapshot().packet_status(),
            before.packet_status()
        ),
    }
}

#[test]
fn present_success_commits_actual_candidate_and_exact_prospective_snapshot() {
    successful_mode(episode(vec![2.0, 1.0, 1.0], 1.0));
}

#[test]
fn released_success_preserves_the_original_release_cut_and_ordinal() {
    let mut raw = episode(vec![2.0, 1.0, 1.0], 1.0);
    raw.advance_until_audited(
        H,
        limit(1.0),
        &mut RhsBudget::new(2),
        &mut EndpointBudget::new(1),
    )
    .unwrap();
    raw.release_audited(&mut ReleaseBudget::new(1)).unwrap();
    assert!(matches!(
        raw.packet_status(),
        EpisodePacketStatus::Released { elapsed: cut, ordinal: 2 }
            if elapsed(cut) == q(1, 16)
    ));
    successful_mode(raw);
}

#[test]
fn initially_absent_success_starts_at_the_converted_cut() {
    let mut raw = simulation(vec![2.0, 1.0, 1.0], 1.0, DELAYS);
    raw.release_audited(&mut ReleaseBudget::new(1)).unwrap();
    raw.advance_until(H).unwrap();
    let reference = raw.into_reference_episode().unwrap();
    assert!(matches!(
        reference.packet_status(),
        EpisodePacketStatus::InitiallyAbsent
    ));
    assert_eq!(reference.state().time(), H);
    assert!(reference.elapsed().numerator().is_zero());
    successful_mode(reference);
}

#[test]
fn different_analysis_terminal_never_replaces_candidate_or_endpoint_grade() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 10.0)]).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = [FiniteBinary64::ZERO; 3];
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    let mut work = Work::new(2, 1, 1, 1);
    let prepared = owner
        .prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets())
        .unwrap();
    let candidate = prepared.candidate().clone();
    assert_ne!(bits(candidate.dissolved()), vec![0; 3]);
    assert_eq!(
        scaled(prepared.interval().slab_charge(0).unwrap(), 4297),
        q(3, 1)
    );
    assert_ne!(
        prepared.interval().slab_charge(0).unwrap(),
        prepared.assessment().numerator()
    );
    let returned = prepared.commit();
    assert_committed(&owner, &before, &returned, &candidate);
    assert_ne!(
        owner.episode().radius(),
        returned.interval().slab_radius(0).unwrap()
    );
    assert_eq!(work.left(), [0; 4]);
}

#[test]
fn inconclusive_endpoint_assessment_keeps_the_existing_installation_policy() {
    let mut owner =
        GuardedEpisode::new(episode(vec![2.0, 1.0, 1.0], 1.0), &[boundary(0, 100.0)]).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    let mut work = Work::new(2, 1, 1, 1);
    let prepared = owner
        .prepare_until_guarded(H, limit(0.0), &slabs, &mut work.budgets())
        .unwrap();
    assert_eq!(
        prepared.assessment().conclusion(),
        EndpointConclusion::Inconclusive
    );
    let candidate = prepared.candidate().clone();
    let returned = prepared.commit();
    assert_committed(&owner, &before, &returned, &candidate);
    assert_eq!(
        returned.delay().assessment().conclusion(),
        EndpointConclusion::Inconclusive
    );
}

#[test]
fn owned_receipt_survives_caller_local_nodes_slabs_and_the_closed_owner() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(1, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let mut work = Work::new(2, 1, 1, 1);
    let prepared = {
        let local_nodes = nodes(before.field());
        let local_slabs = [PolygonSlab::new(duration(H), &local_nodes)];
        owner
            .prepare_until_guarded(H, limit(1.0), &local_slabs, &mut work.budgets())
            .unwrap()
    };
    assert_eq!(
        prepared.interval().slab_endpoint(0).unwrap(),
        before.field()
    );
    let returned = prepared.commit();
    let closed = owner.close();
    assert_eq!(*returned.delay().snapshot(), closed);
    assert_eq!(returned.interval().source(), &before);
    assert_eq!(
        returned.interval().slab_endpoint(0).unwrap(),
        before.field()
    );
    assert_eq!(returned.interval().slab_duration_bits(0), Some(H.to_bits()));
    assert_eq!(work.left(), [0; 4]);
}

#[test]
fn drop_cancels_candidate_and_staged_ledger_but_keeps_every_reached_debit() {
    let mut owner =
        GuardedEpisode::new(episode(vec![2.0, 1.0, 1.0], 1.0), &[boundary(0, 100.0)]).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    let mut work = Work::new(4, 2, 2, 2);
    let prepared = owner
        .prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets())
        .unwrap();
    assert_ne!(bits(prepared.candidate().dissolved()), before.field());
    assert_eq!(work.left(), [2, 1, 1, 1]);
    drop(prepared);
    assert_refusal_cut(&owner, &before, 1);
    let retry_before = owner.episode().snapshot();
    let prepared = owner
        .prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets())
        .unwrap();
    let candidate = prepared.candidate().clone();
    let returned = prepared.commit();
    assert_committed(&owner, &retry_before, &returned, &candidate);
    assert_eq!(returned.interval().source().field(), before.field());
    assert_eq!(returned.interval().source().ordinal(), before.ordinal());
    assert_eq!(work.left(), [0; 4]);
}

#[test]
fn last_manifest_entry_blocks_commit_and_retains_all_sixty_four_guard_debits() {
    let mut declaration = vec![boundary(0, 2.0); 64];
    declaration[63] = boundary(0, 1.0);
    let mut owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    let mut work = Work::new(2, 1, 1, 64);
    let error = refused(owner.prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets()));
    assert!(matches!(
        error,
        GuardedDelayError::Unresolved { entry: 63, slab: 0 }
    ));
    assert_refusal_cut(&owner, &before, 1);
    assert_eq!(work.left(), [0; 4]);
}

#[test]
fn nine_repeated_boundaries_each_consume_work_without_changing_the_declaration() {
    let declaration = vec![boundary(1, 2.0); 9];
    let mut owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    let mut work = Work::new(2, 1, 1, 9);
    let prepared = owner
        .prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets())
        .unwrap();
    assert_eq!(prepared.interval().boundaries(), declaration);
    assert_eq!(work.left(), [0; 4]);
    drop(prepared);
    assert_eq!(owner.boundaries(), declaration);
    assert_refusal_cut(&owner, &before, 1);
}

#[test]
fn first_declared_boundary_precedes_an_earlier_slab_in_a_later_boundary() {
    let declaration = [boundary(0, 2.0), boundary(1, 1.0)];
    let mut owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
    let before = owner.episode().snapshot();
    let join = nodes(before.field());
    let endpoint = [FiniteBinary64::ZERO; 3];
    let slabs = [
        PolygonSlab::new(duration(H / 2.0), &join),
        PolygonSlab::new(duration(H / 2.0), &endpoint),
    ];
    // The first entry separates slab zero; the later entry is already equal there.
    assert!(decode(before.field()[0]) < q(2, 1));
    assert_eq!(decode(before.field()[1]), q(1, 1));
    let mut work = Work::new(2, 1, 1, 2);
    let error = refused(owner.prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets()));
    assert!(matches!(
        error,
        GuardedDelayError::Unresolved { entry: 0, slab: 1 }
    ));
    assert_eq!(work.left(), [0, 0, 0, 1]);
    assert_eq!(owner.boundaries(), declaration);
    assert_refusal_cut(&owner, &before, 1);
}

#[test]
fn guard_exhaustion_after_sixty_three_separated_entries_preserves_the_owner() {
    let declaration = vec![boundary(0, 2.0); 64];
    let mut owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    let mut work = Work::new(2, 1, 1, 63);
    let error = refused(owner.prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets()));
    assert!(matches!(
        error,
        GuardedDelayError::Guard {
            entry: 63,
            error: CellGuardError::Exhausted
        }
    ));
    assert_refusal_cut(&owner, &before, 1);
    assert_eq!(work.left(), [0; 4]);
}

#[test]
fn exact_duration_rejects_one_plus_min_subnormal_despite_rounded_float_equality() {
    let tiny = f64::from_bits(1);
    assert_eq!(1.0 + tiny, 1.0);
    assert!(decode(1.0_f64.to_bits()) + decode(tiny.to_bits()) > q(1, 1));
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let slabs = [
        PolygonSlab::new(duration(1.0), &endpoint),
        PolygonSlab::new(duration(tiny), &endpoint),
    ];
    let mut work = Work::new(2, 1, 1, 5);
    let error = refused(owner.prepare_until_guarded(1.0, limit(1.0), &slabs, &mut work.budgets()));
    assert!(matches!(
        error,
        GuardedDelayError::DurationMismatch { prepared_bits } if prepared_bits == 1.0_f64.to_bits()
    ));
    assert_refusal_cut(&owner, &before, 1);
    assert_eq!(work.left(), [0, 0, 0, 5]);
}

#[test]
fn large_exact_duration_mismatch_keeps_the_source_and_all_guard_credit() {
    let large = f64::from_bits(1983_u64 << 52);
    let extra = f64::from_bits(1923_u64 << 52);
    assert_eq!(large + extra, large);
    assert!(decode(large.to_bits()) + decode(extra.to_bits()) > decode(large.to_bits()));
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let slabs = [
        PolygonSlab::new(duration(large), &endpoint),
        PolygonSlab::new(duration(extra), &endpoint),
    ];
    let mut work = Work::new(2, 1, 1, 5);
    let error =
        refused(owner.prepare_until_guarded(large, limit(1.0), &slabs, &mut work.budgets()));
    assert!(matches!(
        error,
        GuardedDelayError::DurationMismatch { prepared_bits } if prepared_bits == large.to_bits()
    ));
    assert_refusal_cut(&owner, &before, 1);
    assert_eq!(work.left(), [0, 0, 0, 5]);
}

#[test]
fn large_exact_duration_accepts_two_equal_halves_and_commits_the_same_cut() {
    let large = f64::from_bits(1983_u64 << 52);
    let half = f64::from_bits(1982_u64 << 52);
    assert_eq!(decode(half.to_bits()) * q(2, 1), decode(large.to_bits()));
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let slabs = [
        PolygonSlab::new(duration(half), &endpoint),
        PolygonSlab::new(duration(half), &endpoint),
    ];
    let mut work = Work::new(2, 1, 1, 5);
    let prepared = owner
        .prepare_until_guarded(large, limit(1.0), &slabs, &mut work.budgets())
        .unwrap();
    assert_eq!(prepared.interval().source(), &before);
    let expected = prepared.candidate().time().to_bits();
    let installed = prepared.commit();
    assert_eq!(installed.delay().snapshot().time_bits(), expected);
    assert_eq!(
        elapsed(installed.delay().snapshot().elapsed()),
        decode(large.to_bits())
    );
    assert_eq!(work.left(), [0, 0, 0, 4]);
}

#[test]
fn actual_preparation_duration_is_not_the_nominal_decimal_or_cumulative_time() {
    let mut raw = simulation(vec![1.0; 3], 0.0, DELAYS);
    raw.advance_until(1.0).unwrap();
    let reference = raw.into_reference_episode().unwrap();
    let mut owner = GuardedEpisode::new(reference, &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let target = 1.1;
    let actual = target - owner.episode().state().time();
    assert_ne!(actual.to_bits(), 0.1_f64.to_bits());
    let bad = [PolygonSlab::new(duration(0.1), &endpoint)];
    let mut work = Work::new(4, 2, 2, 1);
    let error = refused(owner.prepare_until_guarded(target, limit(1.0), &bad, &mut work.budgets()));
    assert!(matches!(
        error,
        GuardedDelayError::DurationMismatch { prepared_bits } if prepared_bits == actual.to_bits()
    ));
    assert_refusal_cut(&owner, &before, 1);
    assert_eq!(work.left(), [2, 1, 1, 1]);
    let good = [PolygonSlab::new(duration(actual), &endpoint)];
    let retry_before = owner.episode().snapshot();
    let prepared = owner
        .prepare_until_guarded(target, limit(1.0), &good, &mut work.budgets())
        .unwrap();
    let candidate = prepared.candidate().clone();
    let returned = prepared.commit();
    assert_committed(&owner, &retry_before, &returned, &candidate);
    assert_eq!(elapsed(owner.episode().elapsed()), decode(actual.to_bits()));
    assert_eq!(work.left(), [0; 4]);
}

#[test]
fn current_source_and_captured_rates_determine_the_interval_charge_not_the_origin() {
    let mut raw = simulation_with_packet(
        vec![2.0, 1.0, 1.0],
        1.0,
        0.25,
        Particle {
            position: 0.5,
            salt_amount: 0.1,
        },
        DELAYS,
    )
    .into_reference_episode()
    .unwrap();
    raw.advance_until_audited(
        H,
        limit(1.0),
        &mut RhsBudget::new(2),
        &mut EndpointBudget::new(1),
    )
    .unwrap();
    let before = raw.snapshot();
    assert_ne!(before.field(), before.origin().field());
    let expected_rates = [1.25_f64.to_bits(), 1.0_f64.to_bits()];
    let expected = polygon_charge(before.field(), before.field(), expected_rates, H.to_bits());
    let stale = polygon_charge(
        before.origin().field(),
        before.field(),
        expected_rates,
        H.to_bits(),
    );
    assert_ne!(expected, stale);
    let endpoint = nodes(before.field());
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    let mut owner = GuardedEpisode::new(raw, &[boundary(0, 100.0)]).unwrap();
    let mut work = Work::new(2, 1, 1, 1);
    let prepared = owner
        .prepare_until_guarded(2.0 * H, limit(1.0), &slabs, &mut work.budgets())
        .unwrap();
    assert_eq!(prepared.interval().source(), &before);
    assert_eq!(prepared.interval().rate_bits(), expected_rates);
    assert_eq!(
        scaled(prepared.interval().slab_charge(0).unwrap(), 4297),
        expected
    );
    assert_eq!(
        amount(prepared.interval().slab_radius(0).unwrap()),
        amount(before.radius()) + expected
    );
    drop(prepared);
    assert_refusal_cut(&owner, &before, 1);
}

#[test]
fn inherited_radius_blocks_an_apparent_safe_zero_radius_restart() {
    let mut raw = episode(vec![2.0, 1.0, 1.0], 1.0);
    raw.advance_until_audited(
        H,
        limit(1.0),
        &mut RhsBudget::new(2),
        &mut EndpointBudget::new(1),
    )
    .unwrap();
    let before = raw.snapshot();
    let local = polygon_charge(
        before.field(),
        before.field(),
        before.origin().rate_bits(),
        H.to_bits(),
    );
    let apparent_upper = decode(before.field()[0]) + local;
    let theta = q(17, 8);
    assert!(apparent_upper < theta);
    assert!(theta <= &apparent_upper + amount(before.radius()));
    let declaration = [boundary(0, 17.0 / 8.0)];
    let endpoint = nodes(before.field());
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    let mut owner = GuardedEpisode::new(raw, &declaration).unwrap();
    let mut work = Work::new(2, 1, 1, 1);
    let error =
        refused(owner.prepare_until_guarded(2.0 * H, limit(1.0), &slabs, &mut work.budgets()));
    assert!(matches!(
        error,
        GuardedDelayError::Unresolved { entry: 0, slab: 0 }
    ));
    assert_refusal_cut(&owner, &before, 1);
    assert_eq!(work.left(), [0; 4]);

    // A fresh zero-radius reference would pass. It is a different reference
    // family, so that outcome cannot discharge the continuing owner's grade.
    let mut restarted = GuardedEpisode::new(
        episode(
            before
                .field()
                .iter()
                .map(|word| f64::from_bits(*word))
                .collect(),
            1.0,
        ),
        &declaration,
    )
    .unwrap();
    assert!(restarted.episode().radius().numerator().is_zero());
    let mut work = Work::new(2, 1, 1, 1);
    let prepared = restarted
        .prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets())
        .unwrap();
    drop(prepared);
}

#[test]
fn initial_equality_and_active_boundaries_refuse_without_urgent_release() {
    for threshold in [1.0, 0.5, 0.0, -0.0] {
        let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, threshold)]).unwrap();
        let before = owner.episode().snapshot();
        let endpoint = nodes(before.field());
        let slabs = [PolygonSlab::new(duration(H), &endpoint)];
        let mut work = Work::new(2, 1, 1, 1);
        let error =
            refused(owner.prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets()));
        assert!(matches!(
            error,
            GuardedDelayError::Unresolved { entry: 0, slab: 0 }
        ));
        assert_refusal_cut(&owner, &before, 1);
        assert!(owner.episode().state().particle().is_some());
        assert_eq!(work.left(), [0; 4]);
    }
}

#[test]
fn safe_analysis_nodes_cannot_replace_the_actual_active_source() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 0.5)]).unwrap();
    let before = owner.episode().snapshot();
    let fake_safe = [FiniteBinary64::ZERO; 3];
    let slabs = [PolygonSlab::new(duration(H), &fake_safe)];
    let mut work = Work::new(2, 1, 1, 1);
    let error = refused(owner.prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets()));
    assert!(matches!(
        error,
        GuardedDelayError::Unresolved { entry: 0, slab: 0 }
    ));
    assert_refusal_cut(&owner, &before, 1);
    assert_eq!(work.left(), [0; 4]);
}

#[test]
fn below_threshold_analysis_endpoints_still_require_the_closed_interval_residual_bound() {
    let raw = simulation_with_packet(
        vec![1.0, 0.0, 0.0],
        0.0,
        1.0,
        Particle {
            position: 0.5,
            salt_amount: 0.1,
        },
        DELAYS,
    )
    .into_reference_episode()
    .unwrap();
    let mut owner = GuardedEpisode::new(raw, &[boundary(1, 3.0 / 8.0)]).unwrap();
    let before = owner.episode().snapshot();
    let end_words = bits(&[1.0 / 3.0; 3]);
    let endpoint = nodes(&end_words);
    let theta = q(3, 8);
    assert!(decode(before.field()[1]) < theta);
    assert!(decode(end_words[1]) < theta);
    let charge = polygon_charge(
        before.field(),
        &end_words,
        [1.0_f64.to_bits(), 0.0_f64.to_bits()],
        4.0_f64.to_bits(),
    );
    assert!(decode(end_words[1]) + charge >= theta);
    let slabs = [PolygonSlab::new(duration(4.0), &endpoint)];
    let mut work = Work::new(2, 1, 1, 1);
    let error =
        refused(owner.prepare_until_guarded(4.0, limit(100.0), &slabs, &mut work.budgets()));
    assert!(matches!(
        error,
        GuardedDelayError::Unresolved { entry: 0, slab: 0 }
    ));
    assert_refusal_cut(&owner, &before, 1);
    assert_eq!(work.left(), [0; 4]);
}

#[test]
fn traversal_reports_the_second_unresolved_slab_after_a_separated_first_slab() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(1, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let join_words = before.field().to_vec();
    let end_words = bits(&[0.0; 3]);
    let join = nodes(&join_words);
    let endpoint = nodes(&end_words);
    let rates = [0.0_f64.to_bits(); 2];
    let first_charge = polygon_charge(before.field(), &join_words, rates, (H / 2.0).to_bits());
    let second_charge = polygon_charge(&join_words, &end_words, rates, (H / 2.0).to_bits());
    assert_eq!(first_charge, q(0, 1));
    assert_eq!(second_charge, q(3, 1));
    assert!(decode(before.field()[1]) + &first_charge < q(2, 1));
    assert!(decode(join_words[1]) + &first_charge < q(2, 1));
    assert!(decode(join_words[1]) + first_charge + second_charge >= q(2, 1));
    let slabs = [
        PolygonSlab::new(duration(H / 2.0), &join),
        PolygonSlab::new(duration(H / 2.0), &endpoint),
    ];
    let mut work = Work::new(2, 1, 1, 1);
    let error = refused(owner.prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets()));
    assert!(matches!(
        error,
        GuardedDelayError::Unresolved { entry: 0, slab: 1 }
    ));
    assert_refusal_cut(&owner, &before, 1);
    assert_eq!(work.left(), [0; 4]);
}

#[test]
fn malformed_empty_overfull_and_both_zero_duration_paths_keep_reached_work() {
    let endpoint = [FiniteBinary64::from_bits(1.0_f64.to_bits()).unwrap(); 3];
    let short = &endpoint[..2];
    let cases = [
        (vec![], PolygonError::SlabCount { actual: 0 }),
        (
            vec![PolygonSlab::new(duration(H / 9.0), &endpoint); 9],
            PolygonError::SlabCount { actual: 9 },
        ),
        (
            vec![PolygonSlab::new(duration(H), short)],
            PolygonError::CellCount {
                slab: 0,
                actual: 2,
                expected: 3,
            },
        ),
        (
            vec![PolygonSlab::new(duration(0.0), &endpoint)],
            PolygonError::ZeroDuration { slab: 0 },
        ),
        (
            vec![PolygonSlab::new(duration(-0.0), &endpoint)],
            PolygonError::ZeroDuration { slab: 0 },
        ),
    ];
    for (slabs, expected) in cases {
        let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
        let before = owner.episode().snapshot();
        let mut work = Work::new(2, 1, 1, 7);
        let error =
            refused(owner.prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets()));
        match error {
            GuardedDelayError::Polygon(error) => assert_eq!(error, expected),
            other => panic!("unexpected error: {other}"),
        }
        assert_refusal_cut(&owner, &before, 1);
        assert_eq!(work.left(), [0, 0, 0, 7]);
    }
}

#[test]
fn interval_and_delay_allowance_priority_precede_all_new_checker_work() {
    for (budget, target, expected) in [
        (
            DelayBudget {
                attempts: 0,
                accepted: 0,
            },
            0.0,
            HybridError::Time,
        ),
        (
            DelayBudget {
                attempts: 0,
                accepted: 0,
            },
            H,
            HybridError::Delays,
        ),
        (
            DelayBudget {
                attempts: 0,
                accepted: 1,
            },
            H,
            HybridError::Attempts,
        ),
    ] {
        let raw = simulation(vec![1.0; 3], 0.0, budget)
            .into_reference_episode()
            .unwrap();
        let mut owner = GuardedEpisode::new(raw, &[boundary(0, 2.0)]).unwrap();
        let before = owner.episode().snapshot();
        let mut work = Work::new(2, 1, 1, 1);
        let error =
            refused(owner.prepare_until_guarded(target, limit(1.0), &[], &mut work.budgets()));
        match (error, expected) {
            (
                GuardedDelayError::Episode(EpisodeError::Delay(AuditedDelayError::Preparation(
                    HybridError::Time,
                ))),
                HybridError::Time,
            )
            | (
                GuardedDelayError::Episode(EpisodeError::Delay(AuditedDelayError::Preparation(
                    HybridError::Delays,
                ))),
                HybridError::Delays,
            )
            | (
                GuardedDelayError::Episode(EpisodeError::Delay(AuditedDelayError::Preparation(
                    HybridError::Attempts,
                ))),
                HybridError::Attempts,
            ) => {}
            (error, _) => panic!("unexpected priority: {error}"),
        }
        assert_eq!(owner.episode().snapshot(), before);
        assert_eq!(work.left(), [2, 1, 1, 1]);
    }
}

#[test]
fn numerical_audits_and_polygon_exhaustion_precede_guard_work() {
    for (credits, expected_left) in [
        ([0, 1, 1, 1], [0, 1, 1, 1]),
        ([1, 1, 1, 1], [0, 1, 1, 1]),
        ([2, 0, 1, 1], [0, 0, 1, 1]),
        ([2, 1, 0, 1], [0, 0, 0, 1]),
        ([2, 1, 1, 0], [0, 0, 0, 0]),
    ] {
        let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
        let before = owner.episode().snapshot();
        let endpoint = nodes(before.field());
        let slabs = [PolygonSlab::new(duration(H), &endpoint)];
        let [rhs, endpoint, polygon, guards] = credits;
        let mut work = Work::new(rhs, endpoint, polygon, guards);
        let error =
            refused(owner.prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets()));
        let expected = match credits {
            [0, ..] => matches!(
                error,
                GuardedDelayError::Episode(EpisodeError::Delay(AuditedDelayError::Assessment(
                    EndpointAssessmentError::Audit(EndpointAuditError::Derivative(
                        AuditedError::Audit(RhsError::Exhausted)
                    ))
                )))
            ),
            [1, ..] => matches!(
                error,
                GuardedDelayError::Episode(EpisodeError::Delay(AuditedDelayError::Assessment(
                    EndpointAssessmentError::Audit(EndpointAuditError::Affine(RhsError::Exhausted))
                )))
            ),
            [2, 0, ..] => matches!(
                error,
                GuardedDelayError::Episode(EpisodeError::Delay(AuditedDelayError::Assessment(
                    EndpointAssessmentError::Audit(EndpointAuditError::Endpoint(
                        EndpointError::Exhausted
                    ))
                )))
            ),
            [2, 1, 0, ..] => matches!(error, GuardedDelayError::Polygon(PolygonError::Exhausted)),
            [2, 1, 1, 0] => matches!(
                error,
                GuardedDelayError::Guard {
                    entry: 0,
                    error: CellGuardError::Exhausted
                }
            ),
            _ => unreachable!(),
        };
        assert!(expected, "unexpected refusal for {credits:?}: {error}");
        assert_refusal_cut(&owner, &before, 1);
        assert_eq!(work.left(), expected_left);
    }
}

#[test]
fn duration_mismatch_precedes_exhausted_guard_work() {
    let mut owner = GuardedEpisode::new(uniform(), &[boundary(0, 2.0)]).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let slabs = [PolygonSlab::new(duration(2.0 * H), &endpoint)];
    let mut work = Work::new(2, 1, 1, 0);
    let error = refused(owner.prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets()));
    assert!(matches!(error, GuardedDelayError::DurationMismatch { .. }));
    assert_refusal_cut(&owner, &before, 1);
    assert_eq!(work.left(), [0; 4]);
}

#[test]
fn maximum_cells_slabs_and_manifest_preserve_exact_prefixes_and_credit_counts() {
    let declaration: Vec<_> = (0..64).map(|cell| boundary(cell, 2.0)).collect();
    let mut owner = GuardedEpisode::new(episode(vec![1.0; 64], 0.0), &declaration).unwrap();
    let before = owner.episode().snapshot();
    let endpoint = nodes(before.field());
    let slabs = [PolygonSlab::new(duration(H / 8.0), &endpoint); 8];
    let mut work = Work::new(2, 1, 1, 64);
    let prepared = owner
        .prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets())
        .unwrap();
    assert_eq!(prepared.interval().boundaries(), declaration);
    assert_eq!(prepared.interval().slab_count(), 8);
    for slab in 0..8 {
        assert!(prepared.interval().slab_charge(slab).unwrap().is_zero());
        assert_eq!(
            prepared.interval().slab_radius(slab).unwrap(),
            before.radius()
        );
        assert_eq!(
            elapsed(prepared.interval().slab_cut(slab).unwrap()),
            q(slab as i64 + 1, 128)
        );
    }
    assert_eq!(work.left(), [0; 4]);
    let candidate = prepared.candidate().clone();
    let returned = prepared.commit();
    assert_committed(&owner, &before, &returned, &candidate);
}

#[test]
fn guarded_delay_explicit_reset_and_next_delay_preserve_inherited_reset_grade() {
    let raw = simulation_with_packet(
        vec![2.0, 1.0, 1.0],
        1.0,
        0.1,
        Particle {
            position: 2.99,
            salt_amount: 0.1,
        },
        DELAYS,
    )
    .into_reference_episode()
    .unwrap();
    let declaration = [boundary(0, 100.0), boundary(2, 100.0)];
    let mut owner = GuardedEpisode::new(raw, &declaration).unwrap();
    let initial = owner.episode().snapshot();
    let endpoint = nodes(initial.field());
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    let mut work = Work::new(4, 2, 2, 4);
    let first = owner
        .advance_until_guarded(H, limit(1.0), &slabs, &mut work.budgets())
        .unwrap();
    assert_eq!(*first.delay().snapshot(), owner.episode().snapshot());
    let before_reset = owner.episode().snapshot();
    let EpisodePacketStatus::Present(motion) = before_reset.packet_status() else {
        panic!("expected packet before explicit reset");
    };
    assert!(position(motion) > q(0, 1));
    assert!(amount(before_reset.radius()) > q(0, 1));
    let mut release_work = ReleaseBudget::new(1);
    let reset = owner.release_audited(&mut release_work).unwrap();
    assert_eq!(release_work.remaining(), 0);
    let after_reset = owner.episode().snapshot();
    assert_eq!(*reset.snapshot(), after_reset);
    assert_eq!(after_reset.elapsed(), before_reset.elapsed());
    assert_eq!(after_reset.time_bits(), before_reset.time_bits());
    assert_eq!(after_reset.ordinal(), before_reset.ordinal() + 1);
    assert!(matches!(
        after_reset.packet_status(),
        EpisodePacketStatus::Released { elapsed: cut, ordinal: 2 }
            if cut == before_reset.elapsed()
    ));
    let local_reset = Q::new(
        integer(reset.audit().numerator()),
        integer(reset.audit().scaled_length()) * (BigInt::from(1_u8) << 1074),
    );
    let (_, stock) = before_reset.origin().packet_bits().unwrap();
    let sensitivity = decode(stock)
        * q(2, 1).min(
            q(2 * before_reset.origin().cells() as i64, 1) * position(motion)
                / decode(before_reset.origin().length_bits()),
        );
    assert!(sensitivity > q(0, 1));
    assert_eq!(
        amount(after_reset.radius()),
        amount(before_reset.radius()) + outward_amount(local_reset + sensitivity)
    );
    assert_eq!(owner.boundaries(), declaration);
    let endpoint = nodes(after_reset.field());
    let slabs = [PolygonSlab::new(duration(H), &endpoint)];
    let prepared = owner
        .prepare_until_guarded(2.0 * H, limit(1.0), &slabs, &mut work.budgets())
        .unwrap();
    assert_eq!(prepared.interval().source(), &after_reset);
    let candidate = prepared.candidate().clone();
    let following = prepared.commit();
    assert_committed(&owner, &after_reset, &following, &candidate);
    assert_eq!(
        following.delay().snapshot().packet_status(),
        after_reset.packet_status()
    );
    assert_eq!(owner.episode().ordinal(), 3);
    assert_eq!(work.left(), [0; 4]);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]
    #[test]
    fn ordered_manifest_checks_every_entry_through_the_first_blocker(
        count in 1usize..=64,
        selector in 0usize..64,
    ) {
        let blocker = selector % count;
        let declaration: Vec<_> = (0..count)
            .map(|entry| boundary(entry % 3, if entry == blocker { 1.0 } else { 2.0 }))
            .collect();
        let mut owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
        let before = owner.episode().snapshot();
        let endpoint = nodes(before.field());
        let slabs = [PolygonSlab::new(duration(H), &endpoint)];
        let mut work = Work::new(2, 1, 1, count);
        let error = refused(owner.prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets()));
        prop_assert!(
            matches!(error, GuardedDelayError::Unresolved { entry, slab: 0 } if entry == blocker),
            "the first unresolved manifest entry must be the declared blocker"
        );
        prop_assert_eq!(work.left(), [0, 0, 0, count - blocker - 1]);
        prop_assert_eq!(owner.boundaries(), declaration);
        assert_refusal_cut(&owner, &before, 1);
    }

    #[test]
    fn manifest_refusal_priority_retains_only_reached_guard_debits(
        count in 1usize..=64,
        selector in 0usize..64,
        credits in 0usize..=64,
    ) {
        let blocker = selector % count;
        let declaration: Vec<_> = (0..count)
            .map(|entry| boundary(entry % 3, if entry == blocker { 1.0 } else { 2.0 }))
            .collect();
        let mut owner = GuardedEpisode::new(uniform(), &declaration).unwrap();
        let before = owner.episode().snapshot();
        let endpoint = nodes(before.field());
        let slabs = [PolygonSlab::new(duration(H), &endpoint)];
        let mut work = Work::new(2, 1, 1, credits);
        let error = refused(owner.prepare_until_guarded(H, limit(1.0), &slabs, &mut work.budgets()));
        if credits <= blocker {
            prop_assert!(
                matches!(error, GuardedDelayError::Guard {
                    entry, error: CellGuardError::Exhausted
                } if entry == credits),
                "exhaustion must precede the unpaid boundary decision"
            );
            prop_assert_eq!(work.left(), [0; 4]);
        } else {
            prop_assert!(
                matches!(error, GuardedDelayError::Unresolved { entry, slab: 0 } if entry == blocker),
                "the first unresolved boundary must retain its own paid attempt"
            );
            prop_assert_eq!(work.left(), [0, 0, 0, credits - blocker - 1]);
        }
        prop_assert_eq!(owner.boundaries(), declaration);
        assert_refusal_cut(&owner, &before, 1);
    }
}
