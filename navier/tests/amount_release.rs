//! Scheduled physical observations control release on the actual delayed owner.
//! The reference oracle is local to each report's captured native source.

use minerva::metis::PetriSelectionError;
use navier::{
    hybrid::{
        AmountReleaseAction, AmountReleaseError, AmountReleaseOutcome, AmountReleaseRequest,
        AmountThreshold, AuditedDelayError, AuditedReleaseError, CellObservationError, DelayBudget,
        Horizon, HybridError, MassTolerance, Occurrence, Particle, ReleaseAudit, Simulation, State,
        ThresholdDecision,
    },
    periodic::{EndpointAssessmentError, PeriodicTransport},
    reference::{
        Register,
        release::audit::{AuditBudget as ReleaseBudget, AuditError as ReleaseError},
        rhs::{AuditBudget as RhsBudget, AuditError as RhsError},
        transport::periodic::audit::{
            AuditedError, EndpointAuditError, EndpointBudget, EndpointConclusion, EndpointError,
            EndpointLimit, EndpointReport,
        },
    },
};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;

type Q = BigRational;

const ARRIVAL: f64 = 1.0 / 16.0;
const NEXT: f64 = 1.0 / 8.0;

fn q(numerator: i64, denominator: i64) -> Q {
    Q::new(BigInt::from(numerator), BigInt::from(denominator))
}

// Independent IEEE decoding; neither Navier decoding nor from_float is used.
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

fn words(values: &[f64]) -> Vec<u64> {
    values.iter().map(|value| value.to_bits()).collect()
}

fn integer<const N: usize>(register: &Register<N>) -> BigInt {
    let bytes: Vec<_> = register
        .limbs()
        .iter()
        .flat_map(|limb| limb.to_le_bytes())
        .collect();
    BigInt::from(BigUint::from_bytes_le(&bytes))
}

fn radius(report: &EndpointReport) -> Q {
    Q::new(integer(report.numerator()), BigInt::from(1_u8) << 4297)
}

fn abs(value: Q) -> Q {
    if value < q(0, 1) { -value } else { value }
}

#[derive(Debug)]
struct Interval {
    lower: Q,
    upper: Q,
}

// Alternating terms decrease for 0 <= 3h <= 3/4. Thus S_21 <= exp(-3h)
// <= S_20, with rational operations independent of native FFT and exp.
fn decay_interval(duration: &Q) -> Interval {
    assert!(&q(0, 1) <= duration && duration <= &q(1, 4));
    let x = q(3, 1) * duration;
    let mut term = q(1, 1);
    let mut sum = term.clone();
    let mut upper = sum.clone();
    for k in 1..=21 {
        term = -term * &x / q(k, 1);
        sum += &term;
        if k == 20 {
            upper = sum.clone();
        }
    }
    assert!(sum <= upper);
    Interval { lower: sum, upper }
}

// The stored three-cell operator is A = J - 3I. Apply its exponential to
// this report's source, including rounded sources of subsequent advances.
fn reference_intervals(report: &EndpointReport) -> [Interval; 3] {
    let source: [Q; 3] = std::array::from_fn(|cell| decode(report.audit().words().source[cell]));
    let mean = source.iter().cloned().sum::<Q>() / q(3, 1);
    let decay = decay_interval(&decode(report.duration().to_bits()));
    std::array::from_fn(|cell| {
        let deviation = &source[cell] - &mean;
        let (lower, upper) = if deviation >= q(0, 1) {
            (&decay.lower, &decay.upper)
        } else {
            (&decay.upper, &decay.lower)
        };
        Interval {
            lower: &mean + &deviation * lower,
            upper: &mean + &deviation * upper,
        }
    })
}

fn oracle(report: &EndpointReport, request: AmountReleaseRequest) -> ThresholdDecision {
    let center = decode(report.candidate()[request.cell]);
    let bound = radius(report);
    let threshold = decode(request.threshold.to_bits());
    if &center + &bound < threshold {
        ThresholdDecision::Below
    } else if threshold <= &center - &bound {
        ThresholdDecision::AtOrAbove
    } else {
        ThresholdDecision::Unresolved
    }
}

fn limit(value: f64) -> EndpointLimit {
    EndpointLimit::from_bits(value.to_bits()).unwrap()
}

fn request(time: f64, threshold: f64) -> AmountReleaseRequest {
    AmountReleaseRequest {
        horizon: Horizon::new(time).unwrap(),
        limit: limit(1.0),
        cell: 0,
        threshold: AmountThreshold::from_bits(threshold.to_bits()).unwrap(),
    }
}

fn simulation() -> Simulation {
    Simulation::new(
        PeriodicTransport::new(3, 3.0, 1.0, 0.0).unwrap(),
        vec![2.0, 1.0, 1.0],
        Particle {
            position: 0.0,
            salt_amount: 1.0,
        },
        2,
        DelayBudget {
            attempts: 4,
            accepted: 3,
        },
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )
    .unwrap()
}

#[derive(Debug, PartialEq, Eq)]
struct Ledger {
    delays: DelayBudget,
    rhs: usize,
    endpoint: usize,
    release: usize,
    actions: u64,
    marking: u64,
}

fn ledger(
    sim: &Simulation,
    rhs: &RhsBudget,
    endpoint: &EndpointBudget,
    release: &ReleaseBudget,
) -> Ledger {
    assert_eq!(sim.marking().len(), 1);
    Ledger {
        delays: sim.delay_budget(),
        rhs: rhs.remaining(),
        endpoint: endpoint.remaining(),
        release: release.remaining(),
        actions: sim.remaining_actions(),
        marking: sim.marking()[0],
    }
}

fn assert_local_report(
    report: &EndpointReport,
    source: &State,
    candidate: &State,
) -> [Interval; 3] {
    assert_eq!(report.audit().words().source, words(source.dissolved()));
    assert_eq!(report.candidate(), words(candidate.dissolved()));
    assert_eq!(report.audit().words().right_rate, 1.0_f64.to_bits());
    assert_eq!(report.audit().words().left_rate, 1.0_f64.to_bits());
    assert_eq!(
        report.duration().to_bits(),
        (candidate.time() - source.time()).to_bits()
    );
    let reference = reference_intervals(report);
    let discrepancy: Q = (0..3)
        .map(|cell| {
            let actual = decode(report.candidate()[cell]);
            abs(&actual - &reference[cell].lower).max(abs(actual - &reference[cell].upper))
        })
        .sum();
    assert!(discrepancy <= radius(report));
    let field: Vec<_> = report
        .candidate()
        .iter()
        .map(|word| decode(*word))
        .collect();
    assert!(field.iter().all(|value| value >= &q(0, 1)));
    reference
}

fn assert_release_report(audit: &ReleaseAudit) {
    let captured = audit.words();
    assert_eq!(captured.position, 0.0_f64.to_bits());
    assert_eq!(captured.length, 3.0_f64.to_bits());
    // Position zero puts the entire stock in cell zero. Native addition can
    // round; compare the actual audit to exact rational deposition.
    let discrepancy: Q = (0..3)
        .map(|cell| {
            let mut expected = decode(captured.source[cell]);
            if cell == 0 {
                expected += decode(captured.stock);
            }
            abs(decode(captured.candidate[cell]) - expected)
        })
        .sum();
    assert_eq!(
        Q::new(
            integer(audit.numerator()),
            integer(audit.scaled_length()) * (BigInt::from(1_u8) << 1074),
        ),
        discrepancy
    );
}

fn assert_observation(outcome: &AmountReleaseOutcome, delayed: &State) {
    let request = outcome.request();
    let reference = assert_local_report(outcome.assessment(), outcome.retired(), delayed);
    assert_eq!(outcome.decision(), oracle(outcome.assessment(), request));
    assert_eq!(delayed.time().to_bits(), request.horizon.value().to_bits());
    assert_eq!(
        outcome.receipt().occurrence,
        Occurrence::Delay {
            from: outcome.retired().time(),
            to: request.horizon.value(),
        }
    );
    assert_eq!(
        outcome.receipt().total_salt.to_bits(),
        delayed.total_salt().to_bits()
    );
    let threshold = decode(request.threshold.to_bits());
    match outcome.decision() {
        ThresholdDecision::Below => assert!(reference[request.cell].upper < threshold),
        ThresholdDecision::AtOrAbove => assert!(threshold <= reference[request.cell].lower),
        ThresholdDecision::Unresolved => {
            let center = decode(outcome.assessment().candidate()[request.cell]);
            let bound = radius(outcome.assessment());
            assert!(&center - &bound < threshold && threshold <= &center + &bound);
        }
    }
}

// A scalar threshold may be chosen from a previous report. The operation still
// obtains a fresh report and decision on its own owner; no records are supplied.
fn center_threshold() -> f64 {
    let mut sim = simulation();
    let (_, _, report) = sim
        .advance_until_audited(
            ARRIVAL,
            limit(1.0),
            &mut RhsBudget::new(2),
            &mut EndpointBudget::new(1),
        )
        .unwrap();
    assert!(radius(&report) > q(0, 1));
    f64::from_bits(report.candidate()[0])
}

#[test]
fn all_three_physical_decisions_preserve_actual_records_and_continue_the_owner() {
    for (threshold, expected) in [
        (2.25, ThresholdDecision::Below),
        (1.5, ThresholdDecision::AtOrAbove),
        (center_threshold(), ThresholdDecision::Unresolved),
    ] {
        let mut sim = simulation();
        let source = sim.state().clone();
        let mut rhs = RhsBudget::new(4);
        let mut endpoint = EndpointBudget::new(2);
        let mut release = ReleaseBudget::new(2);
        let query = request(ARRIVAL, threshold);
        let outcome = sim
            .advance_then_release_if_amount(query, &mut rhs, &mut endpoint, &mut release)
            .unwrap();
        assert_eq!(outcome.request(), query);
        assert_eq!(outcome.retired(), &source);
        assert_eq!(outcome.decision(), expected);
        let released = expected == ThresholdDecision::AtOrAbove;
        let delayed = match outcome.action() {
            AmountReleaseAction::Below => {
                assert_eq!(expected, ThresholdDecision::Below);
                sim.state()
            }
            AmountReleaseAction::Unresolved => {
                assert_eq!(expected, ThresholdDecision::Unresolved);
                assert_eq!(
                    query.threshold.to_bits(),
                    outcome.assessment().candidate()[0]
                );
                sim.state()
            }
            AmountReleaseAction::Attempted(Ok((retired, receipt, audit))) => {
                assert_eq!(expected, ThresholdDecision::AtOrAbove);
                assert_eq!(audit.words().source, outcome.assessment().candidate());
                assert_eq!(audit.words().candidate, words(sim.state().dissolved()));
                assert_eq!(audit.words().length, 3.0_f64.to_bits());
                assert_eq!(
                    audit.words().position,
                    retired.particle().unwrap().position.to_bits()
                );
                assert_eq!(
                    audit.words().stock,
                    retired.particle().unwrap().salt_amount.to_bits()
                );
                assert_eq!(receipt.occurrence, Occurrence::Release { at: ARRIVAL });
                assert_eq!(sim.state().time().to_bits(), retired.time().to_bits());
                assert!(sim.state().particle().is_none());
                assert_release_report(audit);
                retired
            }
            AmountReleaseAction::Attempted(Err(error)) => {
                panic!("unexpected release refusal: {error}")
            }
        };
        assert_eq!(delayed.particle(), source.particle());
        assert_ne!(words(delayed.dissolved()), words(source.dissolved()));
        assert_observation(&outcome, delayed);
        assert_eq!(
            outcome.assessment().conclusion(),
            EndpointConclusion::WithinLimit
        );
        assert_eq!(
            ledger(&sim, &rhs, &endpoint, &release),
            Ledger {
                delays: DelayBudget {
                    attempts: 3,
                    accepted: 2
                },
                rhs: 2,
                endpoint: 1,
                release: if released { 1 } else { 2 },
                actions: if released { 1 } else { 2 },
                marking: u64::from(!released),
            }
        );

        // Continuation uses the actual owner, including the release's changed
        // field when selected, rather than reconstructing the delayed state.
        let continuing = sim.state().clone();
        let (retired, _, report) = sim
            .advance_until_audited(NEXT, limit(1.0), &mut rhs, &mut endpoint)
            .unwrap();
        assert_eq!(retired, continuing);
        assert_local_report(&report, &retired, sim.state());
        assert_eq!(sim.state().time().to_bits(), NEXT.to_bits());
        assert_eq!(
            ledger(&sim, &rhs, &endpoint, &release),
            Ledger {
                delays: DelayBudget {
                    attempts: 2,
                    accepted: 1
                },
                rhs: 0,
                endpoint: 0,
                release: if released { 1 } else { 2 },
                actions: if released { 1 } else { 2 },
                marking: u64::from(!released),
            }
        );
        if released {
            let before = ledger(&sim, &rhs, &endpoint, &release);
            let state = sim.state().clone();
            assert!(matches!(
                sim.release_audited(&mut release),
                Err(AuditedReleaseError::Preparation(HybridError::Selection(
                    PetriSelectionError::Disabled
                )))
            ));
            assert_eq!(sim.state(), &state);
            assert_eq!(ledger(&sim, &rhs, &endpoint, &release), before);
        }

        let (actual_query, retired, receipt, assessment, action) = outcome.into_parts();
        assert_eq!(actual_query, query);
        assert_eq!(retired, source);
        assert_eq!(
            receipt.occurrence,
            Occurrence::Delay {
                from: 0.0,
                to: ARRIVAL
            }
        );
        assert_eq!(assessment.audit().words().source, words(source.dissolved()));
        assert_eq!(assessment.duration().to_bits(), ARRIVAL.to_bits());
        assert!(matches!(
            (expected, action),
            (ThresholdDecision::Below, AmountReleaseAction::Below)
                | (
                    ThresholdDecision::Unresolved,
                    AmountReleaseAction::Unresolved
                )
                | (
                    ThresholdDecision::AtOrAbove,
                    AmountReleaseAction::Attempted(Ok(_))
                )
        ));
    }
}

#[test]
fn valid_nonzero_cells_select_their_own_below_windows_and_preserve_release_resources() {
    for cell in [1, 2] {
        let mut sim = simulation();
        let source = sim.state().clone();
        let mut rhs = RhsBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        let mut release = ReleaseBudget::new(2);
        let query = AmountReleaseRequest {
            cell,
            ..request(ARRIVAL, 1.5)
        };
        let outcome = sim
            .advance_then_release_if_amount(query, &mut rhs, &mut endpoint, &mut release)
            .unwrap();
        assert_eq!(outcome.request(), query);
        assert_eq!(outcome.retired(), &source);
        assert_eq!(outcome.decision(), ThresholdDecision::Below);
        assert!(matches!(outcome.action(), AmountReleaseAction::Below));
        assert_observation(&outcome, sim.state());
        assert_eq!(
            oracle(
                outcome.assessment(),
                AmountReleaseRequest { cell: 0, ..query }
            ),
            ThresholdDecision::AtOrAbove
        );
        assert_eq!(sim.state().particle(), source.particle());
        assert!(sim.release_enabled());
        assert_eq!(
            ledger(&sim, &rhs, &endpoint, &release),
            Ledger {
                delays: DelayBudget {
                    attempts: 3,
                    accepted: 2
                },
                rhs: 0,
                endpoint: 0,
                release: 2,
                actions: 2,
                marking: 1,
            }
        );
    }
}

#[test]
fn malformed_cell_precedes_time_admission_and_every_work_debit() {
    for cell in [3, usize::MAX] {
        let mut sim = simulation();
        let source = sim.state().clone();
        let mut rhs = RhsBudget::new(0);
        let mut endpoint = EndpointBudget::new(0);
        let mut release = ReleaseBudget::new(0);
        let before = ledger(&sim, &rhs, &endpoint, &release);
        let mut query = request(0.0, 1.5);
        query.cell = cell;
        assert!(matches!(
            sim.advance_then_release_if_amount(query, &mut rhs, &mut endpoint, &mut release),
            Err(AmountReleaseError::Observation(CellObservationError::Cell { cell: actual, cells: 3 })) if actual == cell
        ));
        assert_eq!(sim.state(), &source);
        assert_eq!(ledger(&sim, &rhs, &endpoint, &release), before);
    }
}

#[test]
fn invalid_or_backward_horizon_spends_no_work() {
    for nonfinite in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(Horizon::new(nonfinite).is_none());
    }
    for (prefix, horizon) in [
        (0.0, 0.0),
        (0.0, -0.0),
        (0.0, -1.0),
        (ARRIVAL, ARRIVAL),
        (ARRIVAL, ARRIVAL / 2.0),
    ] {
        let mut sim = simulation();
        if prefix > 0.0 {
            sim.advance_until(prefix).unwrap();
        }
        let source = sim.state().clone();
        let mut rhs = RhsBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        let mut release = ReleaseBudget::new(2);
        let before = ledger(&sim, &rhs, &endpoint, &release);
        assert!(matches!(
            sim.advance_then_release_if_amount(
                request(horizon, 1.5),
                &mut rhs,
                &mut endpoint,
                &mut release
            ),
            Err(AmountReleaseError::Delay(AuditedDelayError::Preparation(
                HybridError::Time
            )))
        ));
        assert_eq!(sim.state(), &source);
        assert_eq!(ledger(&sim, &rhs, &endpoint, &release), before);
    }
}

#[test]
fn delay_audit_exhaustion_preserves_the_source_and_reached_work() {
    for (rhs_credit, endpoint_credit) in [(0, 1), (1, 1), (2, 0)] {
        let mut sim = simulation();
        let source = sim.state().clone();
        let mut rhs = RhsBudget::new(rhs_credit);
        let mut endpoint = EndpointBudget::new(endpoint_credit);
        let mut release = ReleaseBudget::new(2);
        let error = match sim.advance_then_release_if_amount(
            request(ARRIVAL, 1.5),
            &mut rhs,
            &mut endpoint,
            &mut release,
        ) {
            Err(AmountReleaseError::Delay(AuditedDelayError::Assessment(
                EndpointAssessmentError::Audit(error),
            ))) => error,
            _ => panic!("expected reached audit exhaustion"),
        };
        match rhs_credit {
            0 => assert_eq!(
                error,
                EndpointAuditError::Derivative(AuditedError::Audit(RhsError::Exhausted))
            ),
            1 => assert_eq!(error, EndpointAuditError::Affine(RhsError::Exhausted)),
            2 => assert_eq!(
                error,
                EndpointAuditError::Endpoint(EndpointError::Exhausted)
            ),
            _ => unreachable!(),
        }
        assert_eq!(sim.state(), &source);
        assert_eq!(
            ledger(&sim, &rhs, &endpoint, &release),
            Ledger {
                delays: DelayBudget {
                    attempts: 3,
                    accepted: 3
                },
                rhs: 0,
                endpoint: if rhs_credit < 2 { endpoint_credit } else { 0 },
                release: 2,
                actions: 2,
                marking: 1,
            }
        );
    }
}

#[test]
fn release_exhaustion_retains_the_delay_then_a_fresh_observation_uses_the_actual_owner() {
    let mut sim = simulation();
    let source = sim.state().clone();
    let mut rhs = RhsBudget::new(4);
    let mut endpoint = EndpointBudget::new(2);
    let mut release = ReleaseBudget::new(0);
    let first = sim
        .advance_then_release_if_amount(
            request(ARRIVAL, 1.5),
            &mut rhs,
            &mut endpoint,
            &mut release,
        )
        .unwrap();
    assert!(matches!(
        first.action(),
        AmountReleaseAction::Attempted(Err(AuditedReleaseError::Audit(ReleaseError::Exhausted)))
    ));
    assert_eq!(first.decision(), ThresholdDecision::AtOrAbove);
    assert_observation(&first, sim.state());
    assert_eq!(sim.state().particle(), source.particle());
    assert_eq!(
        ledger(&sim, &rhs, &endpoint, &release),
        Ledger {
            delays: DelayBudget {
                attempts: 3,
                accepted: 2
            },
            rhs: 2,
            endpoint: 1,
            release: 0,
            actions: 2,
            marking: 1,
        }
    );
    let prefix = sim.state().clone();

    // Explicit new work credit is an external inflow, never a refund. The next
    // operation advances and observes this owner again before attempting release.
    release = ReleaseBudget::new(1);
    let second = sim
        .advance_then_release_if_amount(request(NEXT, 1.5), &mut rhs, &mut endpoint, &mut release)
        .unwrap();
    assert_eq!(second.retired(), &prefix);
    assert_eq!(
        second.assessment().audit().words().source,
        first.assessment().candidate()
    );
    let AmountReleaseAction::Attempted(Ok((delayed, receipt, audit))) = second.action() else {
        panic!("expected fresh release");
    };
    assert_observation(&second, delayed);
    assert_eq!(audit.words().source, second.assessment().candidate());
    assert_release_report(audit);
    assert_eq!(receipt.occurrence, Occurrence::Release { at: NEXT });
    assert_eq!(sim.state().time().to_bits(), NEXT.to_bits());
    assert!(sim.state().particle().is_none());
    assert_eq!(
        ledger(&sim, &rhs, &endpoint, &release),
        Ledger {
            delays: DelayBudget {
                attempts: 2,
                accepted: 1
            },
            rhs: 0,
            endpoint: 0,
            release: 0,
            actions: 1,
            marking: 0,
        }
    );
    assert_eq!(first.retired(), &source);
    assert_eq!(first.assessment().candidate(), words(prefix.dissolved()));
}

#[test]
fn disabled_release_preparation_retains_the_newly_installed_delay_and_audit_credit() {
    let mut sim = simulation();
    let mut release = ReleaseBudget::new(2);
    sim.release_audited(&mut release).unwrap();
    let source = sim.state().clone();
    let mut rhs = RhsBudget::new(2);
    let mut endpoint = EndpointBudget::new(1);
    let outcome = sim
        .advance_then_release_if_amount(
            request(ARRIVAL, 1.5),
            &mut rhs,
            &mut endpoint,
            &mut release,
        )
        .unwrap();
    assert!(matches!(
        outcome.action(),
        AmountReleaseAction::Attempted(Err(AuditedReleaseError::Preparation(
            HybridError::Selection(PetriSelectionError::Disabled)
        )))
    ));
    assert_eq!(outcome.decision(), ThresholdDecision::AtOrAbove);
    assert_eq!(outcome.retired(), &source);
    assert_observation(&outcome, sim.state());
    assert_ne!(sim.state(), &source);
    assert!(sim.state().particle().is_none());
    assert_eq!(
        ledger(&sim, &rhs, &endpoint, &release),
        Ledger {
            delays: DelayBudget {
                attempts: 3,
                accepted: 2
            },
            rhs: 0,
            endpoint: 0,
            release: 1,
            actions: 1,
            marking: 0,
        }
    );
}

#[test]
fn inconclusive_endpoint_assessment_can_still_make_either_definite_decision() {
    for (threshold, expected) in [
        (2.25, ThresholdDecision::Below),
        (1.5, ThresholdDecision::AtOrAbove),
    ] {
        let mut sim = simulation();
        let mut rhs = RhsBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        let mut release = ReleaseBudget::new(2);
        let mut query = request(ARRIVAL, threshold);
        query.limit = limit(0.0);
        let outcome = sim
            .advance_then_release_if_amount(query, &mut rhs, &mut endpoint, &mut release)
            .unwrap();
        assert_eq!(
            outcome.assessment().conclusion(),
            EndpointConclusion::Inconclusive
        );
        assert_eq!(outcome.assessment().limit(), query.limit);
        assert!(radius(outcome.assessment()) > q(0, 1));
        assert_eq!(outcome.decision(), expected);
        let delayed = match outcome.action() {
            AmountReleaseAction::Below => sim.state(),
            AmountReleaseAction::Attempted(Ok((retired, _, _))) => retired,
            _ => panic!("expected definite action"),
        };
        assert_observation(&outcome, delayed);
        assert_eq!(sim.state().time().to_bits(), ARRIVAL.to_bits());
        assert_eq!((rhs.remaining(), endpoint.remaining()), (0, 0));
        assert_eq!(
            release.remaining(),
            if expected == ThresholdDecision::AtOrAbove {
                1
            } else {
                2
            }
        );
    }
}

#[test]
fn dropping_an_existing_prepared_delay_keeps_work_before_a_fresh_amount_release() {
    let mut sim = simulation();
    let source = sim.state().clone();
    let mut rhs = RhsBudget::new(4);
    let mut endpoint = EndpointBudget::new(2);
    let mut release = ReleaseBudget::new(2);
    let pending = sim
        .prepare_until_audited(ARRIVAL, limit(1.0), &mut rhs, &mut endpoint)
        .unwrap();
    assert_eq!(
        pending.assessment().audit().words().source,
        words(source.dissolved())
    );
    drop(pending);
    assert_eq!(sim.state(), &source);
    assert_eq!(
        ledger(&sim, &rhs, &endpoint, &release),
        Ledger {
            delays: DelayBudget {
                attempts: 3,
                accepted: 3
            },
            rhs: 2,
            endpoint: 1,
            release: 2,
            actions: 2,
            marking: 1,
        }
    );
    let outcome = sim
        .advance_then_release_if_amount(
            request(ARRIVAL, 1.5),
            &mut rhs,
            &mut endpoint,
            &mut release,
        )
        .unwrap();
    let AmountReleaseAction::Attempted(Ok((delayed, _, _))) = outcome.action() else {
        panic!("expected release after a fresh delay");
    };
    assert_eq!(outcome.retired(), &source);
    assert_observation(&outcome, delayed);
    assert_eq!(
        ledger(&sim, &rhs, &endpoint, &release),
        Ledger {
            delays: DelayBudget {
                attempts: 2,
                accepted: 2
            },
            rhs: 0,
            endpoint: 0,
            release: 1,
            actions: 1,
            marking: 0,
        }
    );
}
