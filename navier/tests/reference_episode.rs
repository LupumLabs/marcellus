//! Independent stored-reference checks for the actual owning hybrid episode.

use minerva::metis::PetriSelectionError;
use navier::{
    hybrid::{
        AmountReleaseRequest, AmountThreshold, AuditedDelayError, AuditedReleaseError,
        CellObservationError, DelayBudget, EpisodeAdmissionError, EpisodeAmountAction,
        EpisodeDelay, EpisodeError, EpisodePacketStatus, EpisodeSnapshot, Horizon, HybridError,
        MassTolerance, Occurrence, Particle, ReferenceEpisode, ReleaseAudit, Simulation,
        ThresholdDecision,
    },
    periodic::{EndpointAssessmentError, PeriodicTransport},
    reference::{
        Register,
        history::{AmountRadius, ElapsedTime, PositionRadius},
        release::audit::{AuditBudget as ReleaseBudget, AuditError as ReleaseError},
        rhs::{AuditBudget as RhsBudget, AuditError as RhsError},
        transport::periodic::audit::{EndpointAuditError, EndpointBudget, EndpointLimit},
    },
};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;

type Q = BigRational;
const FIRST: f64 = 1.0 / 16.0;
const SECOND: f64 = 1.0 / 8.0;
const THIRD: f64 = 3.0 / 16.0;

fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

// Independent IEEE decoding, with no Navier decoder or from_float call.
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

fn floor(value: &Q) -> BigInt {
    let truncated = value.to_integer();
    if value < &Q::from_integer(truncated.clone()) {
        truncated - 1
    } else {
        truncated
    }
}

fn wrap(value: Q, length: &Q) -> Q {
    let turns = floor(&(&value / length));
    value - Q::from_integer(turns) * length
}

fn distance(a: &Q, b: &Q, length: &Q) -> Q {
    let direct = abs(a - b);
    direct.clone().min(length - direct)
}

fn outward(value: Q) -> Q {
    let scale = BigInt::from(1_u8) << 4297_usize;
    let scaled = value * Q::from_integer(scale.clone());
    let mut integer = floor(&scaled);
    if Q::from_integer(integer.clone()) < scaled {
        integer += 1;
    }
    Q::new(integer, scale)
}

#[derive(Debug, Clone)]
struct Interval {
    lower: Q,
    upper: Q,
}

// Alternating rational sums enclose exp(-x) for 0 <= x <= 3/4.
fn decay(x: &Q) -> Interval {
    assert!(&q(0, 1) <= x && x <= &q(3, 4));
    let mut term = q(1, 1);
    let mut sum = term.clone();
    let mut upper = sum.clone();
    for k in 1..=21 {
        term = -term * x / q(k, 1);
        sum += &term;
        if k == 20 {
            upper = sum.clone();
        }
    }
    Interval { lower: sum, upper }
}

// A = B - lambda I, where B has nonnegative off-diagonal stored rates.
// A 24-term rational uniformization sum plus a geometric tail encloses the
// exact exponential. Native FFT, native exp and measured tolerances are absent.
fn flow(source: &[Q; 3], duration: &Q, rates: [u64; 2]) -> [Interval; 3] {
    let right = decode(rates[0]);
    let left = decode(rates[1]);
    let x = (&right + &left) * duration;
    let exponential = decay(&x);
    let mut term = source.clone();
    let mut sum = term.clone();
    for k in 1..=24 {
        term = std::array::from_fn(|cell| {
            (&right * &term[(cell + 2) % 3] + &left * &term[(cell + 1) % 3]) * duration / q(k, 1)
        });
        for cell in 0..3 {
            sum[cell] += &term[cell];
        }
    }
    let mut tail = q(1, 1);
    for k in 1..=25 {
        tail = tail * &x / q(k, 1);
    }
    tail /= q(1, 1) - &x / q(26, 1);
    tail *= source.iter().cloned().sum::<Q>();
    std::array::from_fn(|cell| Interval {
        lower: &exponential.lower * &sum[cell],
        upper: &exponential.upper * &sum[cell] + &tail,
    })
}

fn deposit(position: &Q, stock: &Q, length: &Q) -> [Q; 3] {
    let coordinate = q(3, 1) * position / length;
    let index = floor(&coordinate);
    let left = (0..3).find(|cell| index == BigInt::from(*cell)).unwrap();
    let fraction = coordinate - Q::from_integer(index);
    let mut field = std::array::from_fn(|_| q(0, 1));
    field[left] = stock * (q(1, 1) - &fraction);
    field[(left + 1) % 3] = stock * fraction;
    field
}

fn reference(snapshot: &EpisodeSnapshot) -> [Interval; 3] {
    let origin = snapshot.origin();
    assert_eq!(origin.cells(), 3);
    let initial = std::array::from_fn(|cell| decode(origin.field()[cell]));
    let total = elapsed(snapshot.elapsed());
    let mut result = flow(&initial, &total, origin.rate_bits());
    if let EpisodePacketStatus::Released { elapsed: cut, .. } = snapshot.packet_status() {
        let cut = elapsed(cut);
        let (initial_position, stock) = origin.packet_bits().unwrap();
        let length = decode(origin.length_bits());
        let reset_position = wrap(
            decode(initial_position) + decode(origin.velocity_bits()) * &cut,
            &length,
        );
        let reset = deposit(&reset_position, &decode(stock), &length);
        let following = flow(&reset, &(total - cut), origin.rate_bits());
        for cell in 0..3 {
            result[cell].lower += &following[cell].lower;
            result[cell].upper += &following[cell].upper;
        }
    }
    result
}

fn assert_reference(snapshot: &EpisodeSnapshot) {
    let reference = reference(snapshot);
    let discrepancy: Q = (0..3)
        .map(|cell| {
            let actual = decode(snapshot.field()[cell]);
            abs(&actual - &reference[cell].lower).max(abs(actual - &reference[cell].upper))
        })
        .sum();
    // At the origin the true discrepancy is zero, although finite rational
    // exponential bounds have a small width. Check the identity directly there.
    if snapshot.elapsed().numerator().is_zero()
        && !matches!(
            snapshot.packet_status(),
            EpisodePacketStatus::Released { .. }
        )
    {
        assert_eq!(snapshot.field(), snapshot.origin().field());
    } else {
        assert!(discrepancy <= amount(snapshot.radius()));
    }
    if let EpisodePacketStatus::Present(radius) = snapshot.packet_status() {
        let origin = snapshot.origin();
        let length = decode(origin.length_bits());
        let (initial_position, stock) = origin.packet_bits().unwrap();
        let (actual_position, actual_stock) = snapshot.packet_bits().unwrap();
        assert_eq!(actual_stock, stock);
        let target = wrap(
            decode(initial_position) + decode(origin.velocity_bits()) * elapsed(snapshot.elapsed()),
            &length,
        );
        assert!(distance(&decode(actual_position), &target, &length) <= position(radius));
        assert!(position(radius) <= &length / q(2, 1));
    }
}

fn oracle(center: u64, radius: &Q, threshold: AmountThreshold) -> ThresholdDecision {
    let center = decode(center);
    let threshold = decode(threshold.to_bits());
    if &center + radius < threshold {
        ThresholdDecision::Below
    } else if threshold <= &center - radius {
        ThresholdDecision::AtOrAbove
    } else {
        ThresholdDecision::Unresolved
    }
}

fn local_radius(delay: &EpisodeDelay) -> Q {
    scaled(delay.assessment().numerator(), 4297)
}

fn assert_delay(before: &EpisodeSnapshot, delay: &EpisodeDelay) {
    let after = delay.snapshot();
    assert_eq!(after.origin(), before.origin());
    assert_eq!(delay.assessment().audit().words().source, before.field());
    assert_eq!(delay.assessment().candidate(), after.field());
    assert_eq!(words(delay.retired().dissolved()), before.field());
    assert_eq!(
        delay.assessment().audit().words().right_rate,
        before.origin().rate_bits()[0]
    );
    assert_eq!(
        delay.assessment().audit().words().left_rate,
        before.origin().rate_bits()[1]
    );
    assert_eq!(after.ordinal(), before.ordinal() + 1);
    let duration = decode(delay.assessment().duration().to_bits());
    assert_eq!(
        elapsed(after.elapsed()),
        elapsed(before.elapsed()) + &duration
    );
    assert_eq!(
        amount(after.radius()),
        amount(before.radius()) + local_radius(delay)
    );
    assert_eq!(
        delay.receipt().occurrence,
        Occurrence::Delay {
            from: f64::from_bits(before.time_bits()),
            to: f64::from_bits(after.time_bits()),
        }
    );
    if let (EpisodePacketStatus::Present(previous), EpisodePacketStatus::Present(current)) =
        (before.packet_status(), after.packet_status())
    {
        let length = decode(before.origin().length_bits());
        let (source, stock) = before.packet_bits().unwrap();
        let (candidate, next_stock) = after.packet_bits().unwrap();
        assert_eq!(stock, next_stock);
        let exact = wrap(
            decode(source) + decode(before.origin().velocity_bits()) * duration,
            &length,
        );
        let local = distance(&decode(candidate), &exact, &length);
        assert_eq!(
            position(current),
            (position(previous) + local).min(length / q(2, 1))
        );
    } else {
        assert_eq!(after.packet_status(), before.packet_status());
        assert!(after.packet_bits().is_none());
    }
    assert_reference(after);
}

fn native_release_discrepancy(audit: &ReleaseAudit) -> Q {
    let words = audit.words();
    let added = deposit(
        &decode(words.position),
        &decode(words.stock),
        &decode(words.length),
    );
    let discrepancy: Q = (0..3)
        .map(|cell| abs(decode(words.candidate[cell]) - decode(words.source[cell]) - &added[cell]))
        .sum();
    assert_eq!(
        Q::new(
            integer(audit.numerator()),
            integer(audit.scaled_length()) * (BigInt::from(1_u8) << 1074)
        ),
        discrepancy
    );
    discrepancy
}

fn reset_sensitivity(before: &EpisodeSnapshot) -> Q {
    let EpisodePacketStatus::Present(radius) = before.packet_status() else {
        panic!("expected stock");
    };
    let (_, stock) = before.origin().packet_bits().unwrap();
    decode(stock) * q(2, 1).min(q(6, 1) * position(radius) / decode(before.origin().length_bits()))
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

fn simulation(cells: usize, velocity: f64, packet_position: f64) -> Simulation {
    let mut field = vec![1.0; cells];
    field[0] = 2.0;
    Simulation::new(
        PeriodicTransport::new(cells, cells as f64, 1.0, velocity).unwrap(),
        field,
        Particle {
            position: packet_position,
            salt_amount: 0.1,
        },
        2,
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

fn episode(velocity: f64, packet_position: f64) -> ReferenceEpisode {
    simulation(3, velocity, packet_position)
        .into_reference_episode()
        .unwrap()
}

fn limit() -> EndpointLimit {
    EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap()
}

fn threshold(value: f64) -> AmountThreshold {
    AmountThreshold::from_bits(value.to_bits()).unwrap()
}

fn request(time: f64, value: f64) -> AmountReleaseRequest {
    AmountReleaseRequest {
        horizon: Horizon::new(time).unwrap(),
        limit: limit(),
        cell: 0,
        threshold: threshold(value),
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Resources {
    delay: DelayBudget,
    rhs: usize,
    endpoint: usize,
    release: usize,
    actions: u64,
    marking: Vec<u64>,
}

fn resources(
    owner: &ReferenceEpisode,
    rhs: &RhsBudget,
    endpoint: &EndpointBudget,
    release: &ReleaseBudget,
) -> Resources {
    Resources {
        delay: owner.delay_budget(),
        rhs: rhs.remaining(),
        endpoint: endpoint.remaining(),
        release: release.remaining(),
        actions: owner.remaining_actions(),
        marking: owner.marking().to_vec(),
    }
}

#[test]
fn accumulated_radius_changes_the_threshold_before_any_release_attempt() {
    let mut owner = episode(0.0, 0.37);
    let initial = owner.snapshot();
    let mut rhs = RhsBudget::new(4);
    let mut endpoint = EndpointBudget::new(2);
    let mut release = ReleaseBudget::new(2);
    let first = owner
        .advance_until_audited(FIRST, limit(), &mut rhs, &mut endpoint)
        .unwrap();
    assert_delay(&initial, &first);
    let query = request(SECOND, 1.74);
    let second = owner
        .advance_then_release_if_amount(query, &mut rhs, &mut endpoint, &mut release)
        .unwrap();
    assert_eq!(second.request(), query);
    assert_delay(first.snapshot(), second.delay());
    let center = second.delay().assessment().candidate()[query.cell];
    assert_eq!(
        oracle(center, &local_radius(second.delay()), query.threshold),
        ThresholdDecision::AtOrAbove
    );
    assert_eq!(
        oracle(
            center,
            &amount(second.delay().snapshot().radius()),
            query.threshold
        ),
        ThresholdDecision::Unresolved
    );
    assert_eq!(second.decision(), ThresholdDecision::Unresolved);
    assert!(matches!(second.action(), EpisodeAmountAction::Unresolved));
    let reading = owner.cell_amount(query.cell, query.threshold).unwrap();
    assert_eq!(reading.decision(), ThresholdDecision::Unresolved);
    assert_eq!(reading.cell(), query.cell);
    assert_eq!(reading.threshold(), query.threshold);
    assert_eq!(reading.origin(), initial.origin());
    assert_eq!(reading.ordinal(), 2);
    assert_eq!(reading.center_bits(), center);
    assert_eq!(reading.radius(), second.delay().snapshot().radius());
    assert_eq!(reading.elapsed(), second.delay().snapshot().elapsed());
    assert_eq!(reading.installed(), owner.state());
    for cell in [1, 2] {
        let reading = owner.cell_amount(cell, threshold(1.5)).unwrap();
        assert_eq!(reading.decision(), ThresholdDecision::Below);
        assert_eq!(
            reading.decision(),
            oracle(
                reading.center_bits(),
                &amount(reading.radius()),
                reading.threshold()
            )
        );
    }
    assert_eq!(owner.origin(), initial.origin());
    assert_eq!(
        owner.state().particle().unwrap().salt_amount.to_bits(),
        0.1_f64.to_bits()
    );
    assert_eq!(
        resources(&owner, &rhs, &endpoint, &release),
        Resources {
            delay: DelayBudget {
                attempts: 6,
                accepted: 6
            },
            rhs: 0,
            endpoint: 0,
            release: 2,
            actions: 2,
            marking: vec![1],
        }
    );
}

#[test]
fn moving_packet_release_and_continuation_preserve_both_reset_charges() {
    let mut owner = episode(0.1, 2.99);
    let origin = owner.snapshot();
    let mut rhs = RhsBudget::new(6);
    let mut endpoint = EndpointBudget::new(3);
    let mut release = ReleaseBudget::new(2);
    let first = owner
        .advance_until_audited(FIRST, limit(), &mut rhs, &mut endpoint)
        .unwrap();
    assert_delay(&origin, &first);
    let outcome = owner
        .advance_then_release_if_amount(request(SECOND, 1.5), &mut rhs, &mut endpoint, &mut release)
        .unwrap();
    assert_eq!(outcome.decision(), ThresholdDecision::AtOrAbove);
    assert_delay(first.snapshot(), outcome.delay());
    let before_release = outcome.delay().snapshot();
    assert!(decode(before_release.packet_bits().unwrap().0) < q(1, 100));
    let EpisodePacketStatus::Present(packet_radius) = before_release.packet_status() else {
        panic!("expected present packet");
    };
    assert!(position(packet_radius) > q(0, 1));
    let EpisodeAmountAction::Attempted(Ok(released)) = outcome.action() else {
        panic!("expected release");
    };
    let reset = native_release_discrepancy(released.audit());
    let sensitivity = reset_sensitivity(before_release);
    assert!(reset > q(0, 1));
    assert!(sensitivity > q(0, 1));
    assert_eq!(released.audit().words().source, before_release.field());
    assert_eq!(
        released.audit().words().candidate,
        released.snapshot().field()
    );
    assert_eq!(
        words(released.retired().dissolved()),
        before_release.field()
    );
    assert_eq!(
        released.retired().time().to_bits(),
        before_release.time_bits()
    );
    assert_eq!(
        released.receipt().occurrence,
        Occurrence::Release { at: SECOND }
    );
    assert_eq!(
        amount(released.snapshot().radius()),
        amount(before_release.radius()) + outward(reset + sensitivity)
    );
    assert_eq!(released.snapshot().elapsed(), before_release.elapsed());
    assert_eq!(released.snapshot().ordinal(), before_release.ordinal() + 1);
    assert_eq!(released.snapshot().time_bits(), before_release.time_bits());
    assert!(
        matches!(released.snapshot().packet_status(), EpisodePacketStatus::Released { elapsed, ordinal: 3 } if elapsed == before_release.elapsed())
    );
    assert_reference(released.snapshot());
    assert_eq!(owner.snapshot(), *released.snapshot());
    assert_eq!(
        resources(&owner, &rhs, &endpoint, &release),
        Resources {
            delay: DelayBudget {
                attempts: 6,
                accepted: 6
            },
            rhs: 2,
            endpoint: 1,
            release: 1,
            actions: 1,
            marking: vec![0],
        }
    );
    let following = owner
        .advance_until_audited(THIRD, limit(), &mut rhs, &mut endpoint)
        .unwrap();
    assert_delay(released.snapshot(), &following);
    assert_eq!(
        following.snapshot().packet_status(),
        released.snapshot().packet_status()
    );
    assert!(owner.state().particle().is_none());
    assert_eq!(owner.ordinal(), 4);
    assert_eq!(
        resources(&owner, &rhs, &endpoint, &release),
        Resources {
            delay: DelayBudget {
                attempts: 5,
                accepted: 5
            },
            rhs: 0,
            endpoint: 0,
            release: 1,
            actions: 1,
            marking: vec![0],
        }
    );
    let final_cut = owner.snapshot();
    assert!(matches!(
        owner.release_audited(&mut release),
        Err(EpisodeError::Release(AuditedReleaseError::Preparation(
            HybridError::Selection(PetriSelectionError::Disabled)
        )))
    ));
    assert_eq!(owner.snapshot(), final_cut);
    assert_eq!(release.remaining(), 1);
    assert_eq!(owner.close(), final_cut);
    assert_eq!(origin.origin(), final_cut.origin());
}

#[test]
fn both_carrier_signs_cross_the_seam_with_exact_motion_error() {
    for (velocity, start) in [(0.1, 2.99), (-0.1, 0.01)] {
        let mut owner = episode(velocity, start);
        let origin = owner.snapshot();
        let delayed = owner
            .advance_until_audited(
                SECOND,
                limit(),
                &mut RhsBudget::new(2),
                &mut EndpointBudget::new(1),
            )
            .unwrap();
        assert_delay(&origin, &delayed);
        let position = owner.state().particle().unwrap().position;
        if velocity > 0.0 {
            assert!(position < 0.01);
        } else {
            assert!(position > 2.99);
        }
        assert_eq!(owner.origin().velocity_bits(), velocity.to_bits());
    }
}

#[test]
fn delay_refusal_and_retry_keep_the_origin_and_completed_prefix() {
    let mut owner = episode(0.1, 2.99);
    let mut rhs = RhsBudget::new(3);
    let mut endpoint = EndpointBudget::new(2);
    let mut release = ReleaseBudget::new(2);
    let first = owner
        .advance_until_audited(FIRST, limit(), &mut rhs, &mut endpoint)
        .unwrap();
    let before = owner.snapshot();
    assert!(matches!(
        owner.advance_then_release_if_amount(
            request(SECOND, 1.5),
            &mut rhs,
            &mut endpoint,
            &mut release
        ),
        Err(EpisodeError::Delay(AuditedDelayError::Assessment(
            EndpointAssessmentError::Audit(EndpointAuditError::Affine(RhsError::Exhausted))
        )))
    ));
    assert_same_cut(&before, &owner.snapshot());
    assert_eq!(
        resources(&owner, &rhs, &endpoint, &release),
        Resources {
            delay: DelayBudget {
                attempts: 6,
                accepted: 7
            },
            rhs: 0,
            endpoint: 1,
            release: 2,
            actions: 2,
            marking: vec![1],
        }
    );
    rhs = RhsBudget::new(2); // Explicit new work allowance; no physical reconstruction.
    let retry = owner
        .advance_until_audited(SECOND, limit(), &mut rhs, &mut endpoint)
        .unwrap();
    assert_delay(first.snapshot(), &retry);
    assert_eq!(owner.ordinal(), 2);
    assert_eq!(owner.origin(), first.snapshot().origin());
    assert_eq!(
        resources(&owner, &rhs, &endpoint, &release),
        Resources {
            delay: DelayBudget {
                attempts: 5,
                accepted: 6
            },
            rhs: 0,
            endpoint: 0,
            release: 2,
            actions: 2,
            marking: vec![1],
        }
    );
}

#[test]
fn release_exhaustion_keeps_the_delay_and_retry_charges_the_same_reference() {
    let mut owner = episode(0.1, 2.99);
    let mut rhs = RhsBudget::new(4);
    let mut endpoint = EndpointBudget::new(2);
    let mut release = ReleaseBudget::new(0);
    owner
        .advance_until_audited(FIRST, limit(), &mut rhs, &mut endpoint)
        .unwrap();
    let outcome = owner
        .advance_then_release_if_amount(request(SECOND, 1.5), &mut rhs, &mut endpoint, &mut release)
        .unwrap();
    assert!(matches!(
        outcome.action(),
        EpisodeAmountAction::Attempted(Err(EpisodeError::Release(AuditedReleaseError::Audit(
            ReleaseError::Exhausted
        ))))
    ));
    assert_eq!(outcome.decision(), ThresholdDecision::AtOrAbove);
    assert_eq!(owner.snapshot(), *outcome.delay().snapshot());
    assert_eq!(
        resources(&owner, &rhs, &endpoint, &release),
        Resources {
            delay: DelayBudget {
                attempts: 6,
                accepted: 6
            },
            rhs: 0,
            endpoint: 0,
            release: 0,
            actions: 2,
            marking: vec![1],
        }
    );
    let before = owner.snapshot();
    release = ReleaseBudget::new(1);
    let retry = owner.release_audited(&mut release).unwrap();
    assert_eq!(retry.snapshot().origin(), before.origin());
    assert_eq!(retry.snapshot().elapsed(), before.elapsed());
    assert_eq!(retry.snapshot().ordinal(), 3);
    assert_eq!(
        amount(retry.snapshot().radius()),
        amount(before.radius())
            + outward(native_release_discrepancy(retry.audit()) + reset_sensitivity(&before))
    );
    assert_reference(retry.snapshot());
    assert_eq!(owner.delay_budget(), before.delay_budget());
    assert_eq!(release.remaining(), 0);
}

#[test]
fn admission_restores_the_actual_large_raw_owner_without_work() {
    let mut raw = simulation(65, 0.1, 64.99);
    raw.advance_until(FIRST).unwrap();
    let before = raw.state().clone();
    let delays = raw.delay_budget();
    let actions = raw.remaining_actions();
    let marking = raw.marking().to_vec();
    let refusal = match raw.into_reference_episode() {
        Err(refusal) => refusal,
        Ok(_) => panic!("expected bounded admission refusal"),
    };
    assert!(matches!(
        refusal.error(),
        EpisodeAdmissionError::Dimension { actual: 65 }
    ));
    assert_eq!(refusal.simulation().state(), &before);
    assert_eq!(refusal.simulation().delay_budget(), delays);
    assert_eq!(refusal.simulation().remaining_actions(), actions);
    assert_eq!(refusal.simulation().marking(), marking);
    let (mut restored, cause) = refusal.into_parts();
    assert!(matches!(
        cause,
        EpisodeAdmissionError::Dimension { actual: 65 }
    ));
    assert_eq!(restored.state(), &before);
    let (retired, _) = restored.advance_until(SECOND).unwrap();
    assert_eq!(retired, before);
}

#[test]
fn absent_conversion_starts_at_the_explicit_evolved_cut() {
    let mut raw = simulation(3, 0.1, 2.99);
    raw.release_audited(&mut ReleaseBudget::new(1)).unwrap();
    raw.advance_until(FIRST).unwrap();
    let actual_origin = raw.state().clone();
    let delay_budget = raw.delay_budget();
    let mut owner = raw.into_reference_episode().unwrap();
    let origin = owner.snapshot();
    assert_eq!(origin.origin().field(), words(actual_origin.dissolved()));
    assert_eq!(origin.origin().time_bits(), FIRST.to_bits());
    assert_eq!(owner.state(), &actual_origin);
    assert_eq!(owner.delay_budget(), delay_budget);
    assert!(matches!(
        owner.packet_status(),
        EpisodePacketStatus::InitiallyAbsent
    ));
    assert!(owner.origin().packet_bits().is_none());
    assert!(owner.radius().numerator().is_zero());
    assert!(owner.elapsed().numerator().is_zero());
    assert_eq!(owner.ordinal(), 0);
    let delayed = owner
        .advance_until_audited(
            SECOND,
            limit(),
            &mut RhsBudget::new(2),
            &mut EndpointBudget::new(1),
        )
        .unwrap();
    assert_delay(&origin, &delayed);
    assert!(matches!(
        owner.packet_status(),
        EpisodePacketStatus::InitiallyAbsent
    ));
    let after = owner.snapshot();
    let mut release = ReleaseBudget::new(1);
    assert!(matches!(
        owner.release_audited(&mut release),
        Err(EpisodeError::Release(AuditedReleaseError::Preparation(
            HybridError::Selection(PetriSelectionError::Disabled)
        )))
    ));
    assert_eq!(owner.snapshot(), after);
    assert_eq!(release.remaining(), 1);
}

#[test]
fn exact_elapsed_is_the_retained_word_sum_not_terminal_clock_subtraction() {
    let mut raw = simulation(3, 0.0, 0.37);
    raw.advance_until(0.1).unwrap();
    let mut owner = raw.into_reference_episode().unwrap();
    let origin = owner.origin().clone();
    let mut rhs = RhsBudget::new(4);
    let mut endpoint = EndpointBudget::new(2);
    let first = owner
        .advance_until_audited(1.0, limit(), &mut rhs, &mut endpoint)
        .unwrap();
    let second = owner
        .advance_until_audited(1.1, limit(), &mut rhs, &mut endpoint)
        .unwrap();
    let word_sum = decode(first.assessment().duration().to_bits())
        + decode(second.assessment().duration().to_bits());
    assert_eq!(elapsed(owner.elapsed()), word_sum);
    assert_ne!(
        word_sum,
        decode((owner.state().time() - f64::from_bits(origin.time_bits())).to_bits())
    );
    assert_eq!(owner.origin(), &origin);
    assert_eq!(owner.ordinal(), 2);
}

#[test]
fn invalid_cell_and_backward_horizon_preserve_every_resource_and_reference_cut() {
    let mut owner = episode(0.1, 2.99);
    let mut rhs = RhsBudget::new(2);
    let mut endpoint = EndpointBudget::new(1);
    let mut release = ReleaseBudget::new(2);
    let before = owner.snapshot();
    let ledger = resources(&owner, &rhs, &endpoint, &release);
    let invalid = AmountReleaseRequest {
        cell: 3,
        ..request(0.0, 1.5)
    };
    assert!(matches!(
        owner.advance_then_release_if_amount(invalid, &mut rhs, &mut endpoint, &mut release),
        Err(EpisodeError::Observation(CellObservationError::Cell {
            cell: 3,
            cells: 3
        }))
    ));
    assert_eq!(owner.snapshot(), before);
    assert_eq!(resources(&owner, &rhs, &endpoint, &release), ledger);
    assert!(matches!(
        owner.cell_amount(3, threshold(1.5)),
        Err(CellObservationError::Cell { cell: 3, cells: 3 })
    ));
    assert!(matches!(
        owner.advance_until_audited(0.0, limit(), &mut rhs, &mut endpoint),
        Err(EpisodeError::Delay(AuditedDelayError::Preparation(
            HybridError::Time
        )))
    ));
    assert_eq!(owner.snapshot(), before);
    assert_eq!(resources(&owner, &rhs, &endpoint, &release), ledger);
}
