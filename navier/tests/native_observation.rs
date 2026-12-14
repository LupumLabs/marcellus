//! A small native release/delay/observation experiment, not a continuum or
//! autonomous-event claim. The caller chooses continuations; the installed
//! observation tests use the production local cell-amount decision boundary.
//!
//! Position 0.0 transfers the stock entirely to cell 0 under the existing
//! deposition convention, so the actual release produces [2, 1, 1].

use minerva::metis::PetriSelectionError;
use navier::{
    hybrid::{
        Acceptance, AmountThreshold, AmountThresholdError, AuditedDelayError, AuditedReleaseError,
        CellObservationError, DelayBudget, HybridError, MassTolerance, Occurrence, Particle,
        ReleaseAudit, Simulation, State, ThresholdDecision,
    },
    periodic::{EndpointAssessmentError, PeriodicTransport},
    reference::{
        Register,
        release::audit::AuditBudget as ReleaseBudget,
        rhs::{AuditBudget as RhsBudget, AuditError as RhsError},
        transport::periodic::audit::{
            EndpointAuditError, EndpointBudget, EndpointConclusion, EndpointLimit, EndpointReport,
        },
    },
};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;

type Q = BigRational;

const PREFIX_TIME: f64 = 1.0 / 16.0;
const BELOW_HORIZON: f64 = 1.0 / 8.0;
const ABOVE_HORIZON: f64 = 3.0 / 16.0;
const ABSOLUTE_TOLERANCE: f64 = 1e-10;
const RELATIVE_TOLERANCE: f64 = 1e-10;

fn q(numerator: i64, denominator: i64) -> Q {
    Q::new(BigInt::from(numerator), BigInt::from(denominator))
}

// Independent IEEE-754 decoder: never uses Navier's decoder or from_float.
// Exact rational decoding merges signed zeros; native binding retains words.
fn decode(word: u64) -> Q {
    let exponent = ((word >> 52) & 0x7ff) as i32;
    assert_ne!(exponent, 0x7ff, "oracle accepts finite words only");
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

fn field(captured: &[u64]) -> [Q; 3] {
    assert_eq!(captured.len(), 3);
    std::array::from_fn(|cell| decode(captured[cell]))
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

#[derive(Debug, Clone)]
struct Interval {
    lower: Q,
    upper: Q,
}

// For 0 <= 3t <= 3/4 the alternating terms decrease in magnitude to zero.
// Thus S_21 <= exp(-3t) <= S_20. Every operation here is rational; native
// exp, FFT output, and a measured tolerance play no part in these bounds.
fn decay_interval(time: &Q) -> Interval {
    assert!(&q(0, 1) <= time && time <= &q(1, 4));
    let x = q(3, 1) * time;
    let mut term = q(1, 1);
    let mut sum = term.clone();
    let mut upper = q(1, 1);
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

// A has diagonal -2 and off-diagonal 1, so A = J - 3I. Its mean is constant
// and every zero-sum deviation has eigenvalue -3. This formula also handles
// the actual rounded native source of a subsequent delay, without assuming
// that that source equals an exact reference endpoint.
fn reference_intervals(source: &[Q; 3], time: &Q) -> [Interval; 3] {
    let mean = source.iter().cloned().sum::<Q>() / q(3, 1);
    let decay = decay_interval(time);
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

fn l1_upper(actual: &[Q; 3], reference: &[Interval; 3]) -> Q {
    (0..3)
        .map(|cell| {
            abs(&actual[cell] - &reference[cell].lower)
                .max(abs(&actual[cell] - &reference[cell].upper))
        })
        .sum()
}

fn limit() -> EndpointLimit {
    EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap()
}

fn simulation() -> Simulation {
    Simulation::new(
        PeriodicTransport::new(3, 3.0, 1.0, 0.0).unwrap(),
        vec![1.0; 3],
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
            absolute: ABSOLUTE_TOLERANCE,
            relative: RELATIVE_TOLERANCE,
        },
    )
    .unwrap()
}

#[derive(Debug, PartialEq, Eq)]
struct Ledger {
    attempts: u64,
    successes: u64,
    rhs: usize,
    endpoints: usize,
    releases: usize,
    actions: u64,
    marking: u64,
}

fn ledger(
    simulation: &Simulation,
    rhs: &RhsBudget,
    endpoints: &EndpointBudget,
    releases: &ReleaseBudget,
) -> Ledger {
    assert_eq!(simulation.marking().len(), 1);
    Ledger {
        attempts: simulation.delay_budget().attempts,
        successes: simulation.delay_budget().accepted,
        rhs: rhs.remaining(),
        endpoints: endpoints.remaining(),
        releases: releases.remaining(),
        actions: simulation.remaining_actions(),
        marking: simulation.marking()[0],
    }
}

fn release(simulation: &mut Simulation, releases: &mut ReleaseBudget) -> ReleaseAudit {
    let initial = simulation.state().clone();
    let (retired, measured, report) = simulation.release_audited(releases).unwrap();
    assert_eq!(retired, initial);
    assert_eq!(report.words().source, [1.0_f64.to_bits(); 3]);
    assert_eq!(report.words().source, words(retired.dissolved()));
    assert_eq!(
        report.words().candidate,
        [2.0_f64.to_bits(), 1.0_f64.to_bits(), 1.0_f64.to_bits()]
    );
    assert_eq!(
        report.words().candidate,
        words(simulation.state().dissolved())
    );
    assert_eq!(report.words().length, 3.0_f64.to_bits());
    assert_eq!(report.words().position, 0.0_f64.to_bits());
    assert_eq!(report.words().stock, 1.0_f64.to_bits());
    assert_eq!(field(report.words().candidate), [q(2, 1), q(1, 1), q(1, 1)]);
    assert_eq!(
        Q::new(integer(report.scaled_length()), BigInt::from(1_u8) << 1074),
        decode(report.words().length)
    );
    assert_eq!(integer(report.numerator()), BigInt::from(0));
    assert_eq!(measured.occurrence, Occurrence::Release { at: 0.0 });
    assert_eq!(measured.total_salt, 4.0);
    assert_eq!(measured.mass_error, 0.0);
    assert_eq!(simulation.state().time().to_bits(), 0.0_f64.to_bits());
    assert!(simulation.state().particle().is_none());
    assert!(!simulation.release_enabled());

    // Spare action/audit credits make disabled marking, rather than exhaustion,
    // the reason that the actual owner cannot release this stock again.
    let checkpoint = simulation.state().clone();
    let credits = releases.remaining();
    assert!(matches!(
        simulation.release_audited(releases),
        Err(AuditedReleaseError::Preparation(HybridError::Selection(
            PetriSelectionError::Disabled
        )))
    ));
    assert_eq!(simulation.state(), &checkpoint);
    assert_eq!(simulation.marking(), &[0]);
    assert_eq!(simulation.remaining_actions(), 1);
    assert_eq!(releases.remaining(), credits);
    report
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Decision {
    Below,
    AtOrAbove,
    Unresolved,
}

#[derive(Debug)]
struct Window {
    center: Q,
    radius: Q,
}

impl Window {
    fn lower(&self) -> Q {
        &self.center - &self.radius
    }
    fn upper(&self) -> Q {
        &self.center + &self.radius
    }

    // The convention is the predicate threshold <= value, including equality.
    fn audit(&self, threshold: &Q) -> Decision {
        if &self.upper() < threshold {
            Decision::Below
        } else if threshold <= &self.lower() {
            Decision::AtOrAbove
        } else {
            Decision::Unresolved
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
enum BindingError {
    Source,
    Candidate,
    Operator,
    Duration,
}

// These are fixture value checks, not general fresh-occurrence identity. Two
// independently reached equal source/candidate/rate/duration tuples can pass.
fn window_for_step(
    report: &EndpointReport,
    source: &State,
    candidate: &State,
) -> Result<Window, BindingError> {
    if report.audit().words().source != words(source.dissolved()) {
        return Err(BindingError::Source);
    }
    if report.candidate() != words(candidate.dissolved()) {
        return Err(BindingError::Candidate);
    }
    let rates = report.audit().words();
    if rates.source.len() != 3
        || rates.right_rate != 1.0_f64.to_bits()
        || rates.left_rate != 1.0_f64.to_bits()
    {
        return Err(BindingError::Operator);
    }
    if report.duration().to_bits() != (candidate.time() - source.time()).to_bits() {
        return Err(BindingError::Duration);
    }
    Ok(Window {
        center: decode(report.candidate()[0]),
        radius: radius(report),
    })
}

fn selected_horizon(decision: Decision) -> Option<f64> {
    match decision {
        Decision::Below => Some(BELOW_HORIZON),
        Decision::AtOrAbove => Some(ABOVE_HORIZON),
        Decision::Unresolved => None,
    }
}

// This physical account uses the configured inventory policy, independently
// of the report radius and the semidiscrete endpoint-error enclosure below.
fn assert_physical_account(measured: &Acceptance, installed: &State) {
    assert!(installed.particle().is_none());
    // Independent decoding rejects each nonfinite stored cell word.
    let amounts = field(&words(installed.dissolved()));
    assert!(amounts.iter().all(|amount| amount >= &q(0, 1)));
    let total = amounts.iter().cloned().sum::<Q>();
    let allowed =
        decode(ABSOLUTE_TOLERANCE.to_bits()) + decode(RELATIVE_TOLERANCE.to_bits()) * q(4, 1);
    assert!(abs(total - q(4, 1)) <= allowed);

    // Tie the actual measured receipt to its installed field. Its rounded
    // sum may differ from 4; neither account requires exact conservation.
    assert!(measured.total_salt.is_finite());
    assert_eq!(
        measured.total_salt.to_bits(),
        installed.total_salt().to_bits()
    );
    assert_eq!(
        decode(measured.mass_error.to_bits()),
        abs(decode(measured.total_salt.to_bits()) - q(4, 1))
    );
    assert!(measured.mass_error <= ABSOLUTE_TOLERANCE + RELATIVE_TOLERANCE * 4.0);
    assert_eq!(
        decode(measured.minimum_dissolved.to_bits()),
        amounts.iter().min().unwrap().clone()
    );
}

fn validate_step(
    report: &EndpointReport,
    measured: &Acceptance,
    retired: &State,
    installed: &State,
) -> [Interval; 3] {
    assert_delay_receipt(measured.occurrence, retired.time(), installed.time());
    assert_physical_account(measured, installed);
    let window = window_for_step(report, retired, installed).unwrap();
    let source = field(report.audit().words().source);
    let actual = field(report.candidate());
    let duration = decode(report.duration().to_bits());
    let reference = reference_intervals(&source, &duration);
    assert!(l1_upper(&actual, &reference) <= window.radius);
    // A single-cell coefficient 1 has probe bound 1 and exact readout error 0.
    assert!(window.lower() <= reference[0].lower);
    assert!(reference[0].upper <= window.upper());
    assert!(window.radius > q(0, 1));
    assert_eq!(report.limit(), limit());
    assert_eq!(report.conclusion(), EndpointConclusion::WithinLimit);
    assert!(window.radius <= decode(report.limit().to_bits()));
    assert!(installed.particle().is_none());
    reference
}

fn assert_delay_receipt(occurrence: Occurrence, from: f64, to: f64) {
    let Occurrence::Delay {
        from: actual_from,
        to: actual_to,
    } = occurrence
    else {
        panic!("expected native delay receipt");
    };
    assert_eq!(actual_from.to_bits(), from.to_bits());
    assert_eq!(actual_to.to_bits(), to.to_bits());
}

#[test]
fn audited_stock_native_transport_and_three_way_cell_observation_choose_actual_continuation() {
    for expected in [Decision::Below, Decision::AtOrAbove, Decision::Unresolved] {
        let mut simulation = simulation();
        let mut rhs = RhsBudget::new(4);
        let mut endpoints = EndpointBudget::new(2);
        let mut releases = ReleaseBudget::new(2);
        assert_eq!(
            ledger(&simulation, &rhs, &endpoints, &releases),
            Ledger {
                attempts: 4,
                successes: 3,
                rhs: 4,
                endpoints: 2,
                releases: 2,
                actions: 2,
                marking: 1,
            }
        );
        let release_report = release(&mut simulation, &mut releases);
        assert_eq!(
            ledger(&simulation, &rhs, &endpoints, &releases),
            Ledger {
                attempts: 4,
                successes: 3,
                rhs: 4,
                endpoints: 2,
                releases: 1,
                actions: 1,
                marking: 0,
            }
        );

        let (retired, measured, report) = simulation
            .advance_until_audited(PREFIX_TIME, limit(), &mut rhs, &mut endpoints)
            .unwrap();
        let prefix = simulation.state().clone();
        assert_eq!(
            report.audit().words().source,
            release_report.words().candidate
        );
        assert_ne!(report.candidate(), report.audit().words().source);
        assert_eq!(
            ledger(&simulation, &rhs, &endpoints, &releases),
            Ledger {
                attempts: 3,
                successes: 2,
                rhs: 2,
                endpoints: 1,
                releases: 1,
                actions: 1,
                marking: 0,
            }
        );
        let reference = validate_step(&report, &measured, &retired, &prefix);
        let window = window_for_step(&report, &retired, &prefix).unwrap();
        let threshold = match expected {
            Decision::Below => q(9, 4),
            Decision::AtOrAbove => q(3, 2),
            Decision::Unresolved => window.center.clone(),
        };
        let decision = window.audit(&threshold);
        assert_eq!(decision, expected);
        match decision {
            Decision::Below => assert!(reference[0].upper < threshold),
            Decision::AtOrAbove => assert!(threshold <= reference[0].lower),
            Decision::Unresolved => {
                assert!(window.lower() < threshold && threshold <= window.upper());
            }
        }

        // Continue this same mutable Simulation only after a resolved reading.
        // Ambiguity retains the already installed physical prefix and credits.
        let Some(horizon) = selected_horizon(decision) else {
            assert_eq!(simulation.state(), &prefix);
            assert_eq!(simulation.state().time().to_bits(), PREFIX_TIME.to_bits());
            assert_eq!(
                ledger(&simulation, &rhs, &endpoints, &releases),
                Ledger {
                    attempts: 3,
                    successes: 2,
                    rhs: 2,
                    endpoints: 1,
                    releases: 1,
                    actions: 1,
                    marking: 0,
                }
            );
            continue;
        };
        let (next_retired, next_measured, next_report) = simulation
            .advance_until_audited(horizon, limit(), &mut rhs, &mut endpoints)
            .unwrap();
        assert_eq!(next_retired, prefix);
        assert_eq!(next_report.audit().words().source, report.candidate());
        validate_step(
            &next_report,
            &next_measured,
            &next_retired,
            simulation.state(),
        );
        assert_eq!(
            ledger(&simulation, &rhs, &endpoints, &releases),
            Ledger {
                attempts: 2,
                successes: 1,
                rhs: 0,
                endpoints: 0,
                releases: 1,
                actions: 1,
                marking: 0,
            }
        );
        let global_reference = reference_intervals(
            &field(release_report.words().candidate),
            &decode(simulation.state().time().to_bits()),
        );
        assert!(
            l1_upper(&field(next_report.candidate()), &global_reference)
                <= radius(&report) + radius(&next_report)
        );

        // Crossing actual source/candidate records is rejected before readout.
        assert_eq!(
            window_for_step(&report, &next_retired, simulation.state()).unwrap_err(),
            BindingError::Source
        );
        assert_eq!(
            window_for_step(&report, &retired, simulation.state()).unwrap_err(),
            BindingError::Candidate
        );
        assert_eq!(
            window_for_step(&next_report, &retired, simulation.state()).unwrap_err(),
            BindingError::Source
        );
        assert_eq!(report.candidate(), words(prefix.dissolved()));
        assert_eq!(
            report.audit().words().source,
            release_report.words().candidate
        );
    }
}

#[test]
fn equal_physical_prefix_different_rhs_credit_and_replenishment_keep_the_reached_owner() {
    let mut low = simulation();
    let mut high = simulation();
    let mut low_rhs = RhsBudget::new(3);
    let mut high_rhs = RhsBudget::new(4);
    let mut low_endpoints = EndpointBudget::new(2);
    let mut high_endpoints = EndpointBudget::new(2);
    let mut low_releases = ReleaseBudget::new(2);
    let mut high_releases = ReleaseBudget::new(2);
    let low_release = release(&mut low, &mut low_releases);
    let high_release = release(&mut high, &mut high_releases);
    let (low_source, low_measured, low_first) = low
        .advance_until_audited(PREFIX_TIME, limit(), &mut low_rhs, &mut low_endpoints)
        .unwrap();
    let (high_source, high_measured, high_first) = high
        .advance_until_audited(PREFIX_TIME, limit(), &mut high_rhs, &mut high_endpoints)
        .unwrap();
    let prefix = low.state().clone();
    assert_eq!(low.state(), high.state());
    assert_eq!(
        words(low.state().dissolved()),
        words(high.state().dissolved())
    );
    assert_eq!(
        low_first.audit().words().source,
        low_release.words().candidate
    );
    assert_eq!(
        high_first.audit().words().source,
        high_release.words().candidate
    );
    assert_eq!(low_first.candidate(), high_first.candidate());
    validate_step(&low_first, &low_measured, &low_source, low.state());
    validate_step(&high_first, &high_measured, &high_source, high.state());
    assert_eq!(
        ledger(&low, &low_rhs, &low_endpoints, &low_releases),
        Ledger {
            attempts: 3,
            successes: 2,
            rhs: 1,
            endpoints: 1,
            releases: 1,
            actions: 1,
            marking: 0,
        }
    );
    assert_eq!(
        ledger(&high, &high_rhs, &high_endpoints, &high_releases),
        Ledger {
            attempts: 3,
            successes: 2,
            rhs: 2,
            endpoints: 1,
            releases: 1,
            actions: 1,
            marking: 0,
        }
    );
    let low_window = window_for_step(&low_first, &low_source, low.state()).unwrap();
    let high_window = window_for_step(&high_first, &high_source, high.state()).unwrap();
    assert_eq!(low_window.center, high_window.center);
    assert_eq!(low_window.radius, high_window.radius);
    // Value binding intentionally also accepts a separately reached equal tuple.
    assert!(window_for_step(&high_first, &low_source, low.state()).is_ok());
    let decision = low_window.audit(&q(3, 2));
    assert_eq!(decision, Decision::AtOrAbove);
    assert_eq!(high_window.audit(&q(3, 2)), decision);
    let horizon = selected_horizon(decision).unwrap();

    // One remaining RHS credit reaches the derivative audit, then refuses the
    // affine audit. The actual numerical attempt remains spent on this owner.
    assert!(matches!(
        low.advance_until_audited(horizon, limit(), &mut low_rhs, &mut low_endpoints),
        Err(AuditedDelayError::Assessment(
            EndpointAssessmentError::Audit(EndpointAuditError::Affine(RhsError::Exhausted))
        ))
    ));
    assert_eq!(low.state(), &prefix);
    assert_eq!(words(low.state().dissolved()), low_first.candidate());
    assert_eq!(low.state().time().to_bits(), PREFIX_TIME.to_bits());
    assert_eq!(
        ledger(&low, &low_rhs, &low_endpoints, &low_releases),
        Ledger {
            attempts: 2,
            successes: 2,
            rhs: 0,
            endpoints: 1,
            releases: 1,
            actions: 1,
            marking: 0,
        }
    );

    let (high_retired, high_next_measured, high_next) = high
        .advance_until_audited(horizon, limit(), &mut high_rhs, &mut high_endpoints)
        .unwrap();
    assert_eq!(high_retired, prefix);
    assert_eq!(high_next.audit().words().source, high_first.candidate());
    validate_step(&high_next, &high_next_measured, &high_retired, high.state());
    assert_eq!(
        ledger(&high, &high_rhs, &high_endpoints, &high_releases),
        Ledger {
            attempts: 2,
            successes: 1,
            rhs: 0,
            endpoints: 0,
            releases: 1,
            actions: 1,
            marking: 0,
        }
    );

    // Explicit external work replenishment changes no Simulation component.
    // It is a new allowance, not a refund or a reconstructed physical owner.
    low_rhs = RhsBudget::new(2);
    assert_eq!(low.state(), &prefix);
    assert_eq!(low.state().time().to_bits(), PREFIX_TIME.to_bits());
    assert_eq!(
        low_first.audit().words().source,
        low_release.words().candidate
    );
    assert_eq!(low_first.candidate(), words(low.state().dissolved()));
    assert_eq!(
        ledger(&low, &low_rhs, &low_endpoints, &low_releases),
        Ledger {
            attempts: 2,
            successes: 2,
            rhs: 2,
            endpoints: 1,
            releases: 1,
            actions: 1,
            marking: 0,
        }
    );
    let (low_retired, low_next_measured, low_next) = low
        .advance_until_audited(horizon, limit(), &mut low_rhs, &mut low_endpoints)
        .unwrap();
    assert_eq!(low_retired, prefix);
    assert_eq!(low.state(), high.state());
    assert_eq!(
        words(low.state().dissolved()),
        words(high.state().dissolved())
    );
    assert_eq!(low.state().time().to_bits(), horizon.to_bits());
    assert_eq!(low_next.audit().words().source, low_first.candidate());
    validate_step(&low_next, &low_next_measured, &low_retired, low.state());
    assert_eq!(
        ledger(&low, &low_rhs, &low_endpoints, &low_releases),
        Ledger {
            attempts: 1,
            successes: 1,
            rhs: 0,
            endpoints: 0,
            releases: 1,
            actions: 1,
            marking: 0,
        }
    );
    let global_reference = reference_intervals(
        &field(low_release.words().candidate),
        &decode(horizon.to_bits()),
    );
    assert!(
        l1_upper(&field(low_next.candidate()), &global_reference)
            <= radius(&low_first) + radius(&low_next)
    );
    assert_eq!(low_first.candidate(), words(prefix.dissolved()));
    assert_eq!(
        low_first.audit().words().source,
        low_release.words().candidate
    );
}

#[test]
fn installed_observer_decides_local_cell_amounts_and_retains_actual_records_and_credits() {
    let mut simulation = simulation();
    let mut rhs = RhsBudget::new(4);
    let mut endpoints = EndpointBudget::new(2);
    let mut releases = ReleaseBudget::new(2);
    let release_report = release(&mut simulation, &mut releases);

    let observed = simulation
        .advance_until_observed(PREFIX_TIME, limit(), &mut rhs, &mut endpoints)
        .unwrap();
    let reference = validate_step(
        observed.assessment(),
        observed.receipt(),
        observed.retired(),
        observed.installed(),
    );
    assert_eq!(
        observed.assessment().audit().words().source,
        release_report.words().candidate
    );
    let checkpoint = observed.installed().clone();
    let credits = ledger(observed.simulation(), &rhs, &endpoints, &releases);
    let center = observed.installed().dissolved()[0];

    for (threshold, expected) in [
        (2.25, ThresholdDecision::Below),
        (1.5, ThresholdDecision::AtOrAbove),
        (center, ThresholdDecision::Unresolved),
        (-f64::MAX, ThresholdDecision::AtOrAbove),
        (f64::MAX, ThresholdDecision::Below),
    ] {
        let admitted = AmountThreshold::from_bits(threshold.to_bits()).unwrap();
        let reading = observed.cell_amount(0, admitted).unwrap();
        assert_eq!(reading.cell(), 0);
        assert_eq!(reading.center_bits(), checkpoint.dissolved()[0].to_bits());
        assert_eq!(reading.threshold().to_bits(), threshold.to_bits());
        assert_eq!(
            reading.radius_numerator(),
            observed.assessment().numerator()
        );
        assert_eq!(reading.installed(), &checkpoint);
        assert_eq!(reading.decision(), expected);
        let exact_threshold = decode(threshold.to_bits());
        let window = window_for_step(
            reading.assessment(),
            observed.retired(),
            reading.installed(),
        )
        .unwrap();
        match expected {
            ThresholdDecision::Below => {
                assert_eq!(window.audit(&exact_threshold), Decision::Below);
                assert!(reference[0].upper < exact_threshold);
            }
            ThresholdDecision::AtOrAbove => {
                assert_eq!(window.audit(&exact_threshold), Decision::AtOrAbove);
                assert!(exact_threshold <= reference[0].lower);
            }
            ThresholdDecision::Unresolved => {
                assert_eq!(window.audit(&exact_threshold), Decision::Unresolved);
            }
        }
        assert_eq!(
            ledger(observed.simulation(), &rhs, &endpoints, &releases),
            credits
        );
    }
    for cell in [3, usize::MAX] {
        let threshold = AmountThreshold::from_bits(0).unwrap();
        assert!(matches!(
            observed.cell_amount(cell, threshold),
            Err(CellObservationError::Cell { cell: actual, cells: 3 }) if actual == cell
        ));
    }
    for threshold in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(
            AmountThreshold::from_bits(threshold.to_bits()),
            Err(AmountThresholdError::Nonfinite)
        );
    }
    assert_eq!(
        ledger(observed.simulation(), &rhs, &endpoints, &releases),
        credits
    );

    let (retired, measured, report) = observed.finish();
    validate_step(&report, &measured, &retired, simulation.state());
    assert_eq!(simulation.state(), &checkpoint);
    assert_eq!(ledger(&simulation, &rhs, &endpoints, &releases), credits);

    let next = simulation
        .advance_until_observed(BELOW_HORIZON, limit(), &mut rhs, &mut endpoints)
        .unwrap();
    assert_eq!(next.retired(), &checkpoint);
    assert_eq!(next.assessment().audit().words().source, report.candidate());
    let next_reference = validate_step(
        next.assessment(),
        next.receipt(),
        next.retired(),
        next.installed(),
    );
    let threshold = AmountThreshold::from_bits(2.25_f64.to_bits()).unwrap();
    assert_eq!(
        next.cell_amount(0, threshold).unwrap().decision(),
        ThresholdDecision::Below
    );
    assert!(next_reference[0].upper < q(9, 4));
    let next_checkpoint = next.installed().clone();
    drop(next);
    assert_eq!(simulation.state(), &next_checkpoint);
    assert_eq!(simulation.state().time().to_bits(), BELOW_HORIZON.to_bits());
    assert_eq!(rhs.remaining(), 0);
    assert_eq!(endpoints.remaining(), 0);
}

#[test]
fn installed_observer_preserves_inconclusive_assessment_and_ordinary_audit_refusal() {
    let mut simulation = simulation();
    let mut rhs = RhsBudget::new(2);
    let mut endpoints = EndpointBudget::new(2);
    let mut releases = ReleaseBudget::new(2);
    release(&mut simulation, &mut releases);
    let zero_limit = EndpointLimit::from_bits(0).unwrap();
    let observed = simulation
        .advance_until_observed(PREFIX_TIME, zero_limit, &mut rhs, &mut endpoints)
        .unwrap();
    assert_eq!(
        observed.assessment().conclusion(),
        EndpointConclusion::Inconclusive
    );
    let threshold = AmountThreshold::from_bits(2.25_f64.to_bits()).unwrap();
    assert_eq!(
        observed.cell_amount(0, threshold).unwrap().decision(),
        ThresholdDecision::Below
    );
    let checkpoint = observed.installed().clone();
    let credits = ledger(observed.simulation(), &rhs, &endpoints, &releases);
    drop(observed);
    assert_eq!(simulation.state(), &checkpoint);

    // A new allowance permits one derivative audit but not the affine audit.
    // This failed attempt cannot return an installed observation view.
    rhs = RhsBudget::new(1);
    assert!(matches!(
        simulation.advance_until_observed(BELOW_HORIZON, limit(), &mut rhs, &mut endpoints),
        Err(AuditedDelayError::Assessment(
            EndpointAssessmentError::Audit(EndpointAuditError::Affine(RhsError::Exhausted))
        ))
    ));
    assert_eq!(simulation.state(), &checkpoint);
    assert_eq!(simulation.delay_budget().attempts + 1, credits.attempts);
    assert_eq!(simulation.delay_budget().accepted, credits.successes);
    assert_eq!(simulation.remaining_actions(), credits.actions);
    assert_eq!(simulation.marking(), &[credits.marking]);
    assert_eq!(rhs.remaining(), 0);
    assert_eq!(endpoints.remaining(), credits.endpoints);
}
