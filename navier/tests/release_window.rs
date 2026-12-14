//! Independent endpoint and admission checks for stationary release-time families.

use navier::{
    hybrid::{
        AmountThreshold, DelayBudget, MassTolerance, Particle, ReferenceEpisode, ReleaseTimeWindow,
        ReleaseTimeWindowError, ReleaseWindowObservationError, Simulation, ThresholdDecision,
    },
    periodic::PeriodicTransport,
    reference::{
        Register,
        duration::DurationError,
        history::AmountRadius,
        release::audit::AuditBudget as ReleaseBudget,
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{EndpointBudget, EndpointLimit},
    },
};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;

type Q = BigRational;

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

// Independent IEEE decoding, including signed zeros and subnormals.
fn decode(bits: u64) -> Q {
    let exponent = (bits >> 52) & 0x7ff;
    assert_ne!(exponent, 0x7ff);
    let fraction = bits & ((1_u64 << 52) - 1);
    let (significand, shift) = if exponent == 0 {
        (fraction, -1074)
    } else {
        ((1_u64 << 52) | fraction, exponent as i32 - 1075)
    };
    let mut numerator = BigInt::from(significand);
    if bits >> 63 != 0 {
        numerator = -numerator;
    }
    if shift >= 0 {
        Q::from_integer(numerator << shift as usize)
    } else {
        Q::new(numerator, BigInt::from(1_u8) << (-shift) as usize)
    }
}

fn scaled<const N: usize>(register: &Register<N>, scale: usize) -> Q {
    let bytes: Vec<_> = register
        .limbs()
        .iter()
        .flat_map(|limb| limb.to_le_bytes())
        .collect();
    Q::new(
        BigInt::from(BigUint::from_bytes_le(&bytes)),
        BigInt::from(1_u8) << scale,
    )
}

fn radius(value: &AmountRadius) -> Q {
    scaled(value.numerator(), 4297)
}
fn abs(value: Q) -> Q {
    if value < q(0, 1) { -value } else { value }
}
fn threshold(value: f64) -> AmountThreshold {
    AmountThreshold::from_bits(value.to_bits()).unwrap()
}
fn window(lower: f64, upper: f64) -> ReleaseTimeWindow {
    ReleaseTimeWindow::from_bits(lower.to_bits(), upper.to_bits()).unwrap()
}

fn simulation(diffusion: f64, velocity: f64, position: f64) -> Simulation {
    Simulation::new(
        PeriodicTransport::new(3, 3.0, diffusion, velocity).unwrap(),
        vec![1.0; 3],
        Particle {
            position,
            salt_amount: 1.0,
        },
        1,
        DelayBudget {
            attempts: 8,
            accepted: 8,
        },
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )
    .unwrap()
}

fn episode(diffusion: f64, velocity: f64, position: f64) -> ReferenceEpisode {
    simulation(diffusion, velocity, position)
        .into_reference_episode()
        .unwrap()
}

fn advance(episode: &mut ReferenceEpisode, time: f64) {
    episode
        .advance_until_audited(
            time,
            EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap(),
            &mut RhsBudget::new(2),
            &mut EndpointBudget::new(1),
        )
        .unwrap();
}

fn release(episode: &mut ReferenceEpisode) {
    episode.release_audited(&mut ReleaseBudget::new(1)).unwrap();
}

// Alternating rational partial sums enclose exp(-x) on this declared range.
fn decay(x: Q) -> (Q, Q) {
    assert!(q(0, 1) <= x && x <= q(3, 4));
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
    (sum, upper)
}

#[test]
fn actual_endpoint_is_bound_to_the_whole_stationary_release_family() {
    let mut episode = episode(1.0, 0.0, 0.0);
    advance(&mut episode, 1.0 / 16.0);
    release(&mut episode);
    advance(&mut episode, 1.0 / 8.0);
    let before = episode.snapshot();
    let declared = window(3.0 / 64.0, 5.0 / 64.0);
    let nominal = episode.cell_amount(0, threshold(1.95)).unwrap();
    assert_eq!(nominal.decision(), ThresholdDecision::Below);
    let reading = episode
        .cell_amount_for_release_window(0, threshold(1.95), declared)
        .unwrap();
    assert_eq!(reading.decision(), ThresholdDecision::Unresolved);
    assert_eq!(reading.origin(), episode.origin());
    assert!(std::ptr::eq(reading.installed(), episode.state()));
    assert_eq!(reading.release_ordinal(), 2);
    assert_eq!(reading.ordinal(), 3);
    assert_eq!(
        scaled(reading.release_elapsed().numerator(), 1074),
        q(1, 16)
    );
    assert_eq!(radius(reading.timing_radius()), q(1, 16));
    assert_eq!(
        radius(reading.radius()),
        radius(reading.nominal_radius()) + q(1, 16)
    );
    assert_eq!(reading.window(), declared);
    assert_eq!(
        reading.center_bits(),
        episode.state().dissolved()[0].to_bits()
    );

    // The unit-rate three-cell solution is 4/3 + (q_i-1/3) exp(-3(b-tau)).
    // Monotonicity encloses every tau in the interval, without parameter sampling.
    let (earliest, _) = decay(q(3, 1) * (q(1, 8) - q(3, 64)));
    let (_, latest) = decay(q(3, 1) * (q(1, 8) - q(5, 64)));
    let mut enclosure_error = q(0, 1);
    for (cell, value) in episode.state().dissolved().iter().enumerate() {
        let (lo, hi) = if cell == 0 {
            (q(4, 3) + q(2, 3) * &earliest, q(4, 3) + q(2, 3) * &latest)
        } else {
            (q(4, 3) - q(1, 3) * &latest, q(4, 3) - q(1, 3) * &earliest)
        };
        let center = decode(value.to_bits());
        enclosure_error += abs(&center - lo).max(abs(center - hi));
    }
    assert!(enclosure_error <= radius(reading.radius()));
    assert_eq!(episode.snapshot(), before);
    assert_eq!(
        episode
            .cell_amount_for_release_window(0, threshold(2.5), declared)
            .unwrap()
            .decision(),
        ThresholdDecision::Below
    );
    assert_eq!(
        episode
            .cell_amount_for_release_window(0, threshold(0.0), declared)
            .unwrap()
            .decision(),
        ThresholdDecision::AtOrAbove
    );
}

#[test]
fn zero_width_and_zero_rates_retain_the_nominal_bound() {
    for diffusion in [0.0, 1.0] {
        let mut episode = episode(diffusion, -0.0, 2.99);
        advance(&mut episode, 1.0 / 16.0);
        release(&mut episode);
        advance(&mut episode, 1.0 / 8.0);
        let declared = if diffusion == 0.0 {
            window(0.0, 1.0 / 8.0)
        } else {
            window(1.0 / 16.0, 1.0 / 16.0)
        };
        let reading = episode
            .cell_amount_for_release_window(2, threshold(1.5), declared)
            .unwrap();
        assert_eq!(radius(reading.timing_radius()), q(0, 1));
        assert_eq!(reading.radius(), episode.radius());
        assert_eq!(
            reading.origin().packet_bits().unwrap().0,
            2.99_f64.to_bits()
        );
    }
}

#[test]
fn actual_release_at_either_edge_and_observation_at_upper_are_admitted() {
    for declared in [window(0.0, 1.0 / 16.0), window(1.0 / 16.0, 1.0 / 8.0)] {
        let mut episode = episode(1.0, 0.0, 0.5);
        advance(&mut episode, 1.0 / 16.0);
        release(&mut episode);
        if declared.upper().to_bits() != (1.0_f64 / 16.0).to_bits() {
            advance(&mut episode, 1.0 / 8.0);
        }
        let before = episode.snapshot();
        episode
            .cell_amount_for_release_window(0, threshold(0.0), declared)
            .unwrap();
        assert_eq!(episode.snapshot(), before);
    }
    let mut episode = episode(1.0, 0.0, 0.5);
    release(&mut episode);
    let declared = ReleaseTimeWindow::from_bits((-0.0_f64).to_bits(), 0).unwrap();
    assert_eq!(
        episode
            .cell_amount_for_release_window(0, threshold(0.0), declared)
            .unwrap()
            .timing_radius(),
        episode.radius()
    );
}

#[test]
fn malformed_windows_preserve_words_and_refuse_in_declared_order() {
    assert_eq!(
        ReleaseTimeWindow::from_bits(f64::NAN.to_bits(), f64::NAN.to_bits()),
        Err(ReleaseTimeWindowError::Lower(DurationError::Nonfinite))
    );
    assert_eq!(
        ReleaseTimeWindow::from_bits(0, f64::INFINITY.to_bits()),
        Err(ReleaseTimeWindowError::Upper(DurationError::Nonfinite))
    );
    assert_eq!(
        ReleaseTimeWindow::from_bits((-1.0_f64).to_bits(), 0),
        Err(ReleaseTimeWindowError::Lower(DurationError::Negative))
    );
    assert_eq!(
        ReleaseTimeWindow::from_bits(0, (-1.0_f64).to_bits()),
        Err(ReleaseTimeWindowError::Upper(DurationError::Negative))
    );
    assert_eq!(
        ReleaseTimeWindow::from_bits(1, 0),
        Err(ReleaseTimeWindowError::Reversed)
    );
    for (lo, hi) in [(0, 1_u64 << 63), (1_u64 << 63, 0)] {
        let declared = ReleaseTimeWindow::from_bits(lo, hi).unwrap();
        assert_eq!(declared.lower().to_bits(), lo);
        assert_eq!(declared.upper().to_bits(), hi);
    }
}

#[test]
fn reading_refusals_preserve_the_complete_episode_cut() {
    let mut live = episode(1.0, 0.0, 0.5);
    let before = live.snapshot();
    assert!(matches!(
        live.cell_amount_for_release_window(0, threshold(0.0), window(0.0, 0.0)),
        Err(ReleaseWindowObservationError::NotReleased)
    ));
    assert_eq!(live.snapshot(), before);
    advance(&mut live, 1.0 / 16.0);
    release(&mut live);
    let before = live.snapshot();
    for (lo, hi, outside) in [
        (0.0, 1.0 / 32.0, true),
        (3.0 / 32.0, 1.0 / 8.0, true),
        (0.0, 1.0 / 8.0, false),
    ] {
        let refused = live.cell_amount_for_release_window(0, threshold(0.0), window(lo, hi));
        assert!(if outside {
            matches!(refused, Err(ReleaseWindowObservationError::ReleaseOutside))
        } else {
            matches!(refused, Err(ReleaseWindowObservationError::BeforeClosure))
        });
        assert_eq!(live.snapshot(), before);
    }
    assert!(matches!(
        live.cell_amount_for_release_window(3, threshold(0.0), window(0.0, 0.0)),
        Err(ReleaseWindowObservationError::Cell(_))
    ));
    assert_eq!(live.snapshot(), before);
    let mut moving = episode(1.0, 0.1, 0.5);
    release(&mut moving);
    let before = moving.snapshot();
    assert!(matches!(
        moving.cell_amount_for_release_window(0, threshold(0.0), window(0.0, 0.0)),
        Err(ReleaseWindowObservationError::Moving)
    ));
    assert_eq!(moving.snapshot(), before);
    let mut raw = simulation(1.0, 0.0, 0.5);
    raw.release_audited(&mut ReleaseBudget::new(1)).unwrap();
    let absent = raw.into_reference_episode().unwrap();
    let before = absent.snapshot();
    assert!(matches!(
        absent.cell_amount_for_release_window(0, threshold(0.0), window(0.0, 0.0)),
        Err(ReleaseWindowObservationError::NotReleased)
    ));
    assert_eq!(absent.snapshot(), before);
}

#[test]
fn native_clock_never_replaces_origin_relative_elapsed_time() {
    let mut raw = simulation(1.0, 0.0, 0.5);
    raw.advance_until(1.0).unwrap();
    let mut late = raw.into_reference_episode().unwrap();
    release(&mut late);
    let before = late.snapshot();
    assert!(matches!(
        late.cell_amount_for_release_window(0, threshold(0.0), window(0.0, 0.25)),
        Err(ReleaseWindowObservationError::BeforeClosure)
    ));
    assert_eq!(late.snapshot(), before);
    assert_eq!(late.state().time(), 1.0);
    advance(&mut late, 1.25);
    assert_eq!(
        scaled(
            late.cell_amount_for_release_window(0, threshold(0.0), window(0.0, 0.25))
                .unwrap()
                .elapsed()
                .numerator(),
            1074
        ),
        q(1, 4)
    );

    let mut retained = episode(1.0, 0.0, 0.5);
    let tiny = 2.0_f64.powi(-54);
    advance(&mut retained, tiny);
    release(&mut retained);
    advance(&mut retained, 1.0);
    let reading = retained
        .cell_amount_for_release_window(0, threshold(0.0), window(0.0, 1.0))
        .unwrap();
    assert_eq!(
        scaled(reading.elapsed().numerator(), 1074),
        q(1, 1) + decode(tiny.to_bits())
    );
    assert_eq!(reading.installed().time(), 1.0);
}
