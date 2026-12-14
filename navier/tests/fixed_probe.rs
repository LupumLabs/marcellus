//! Independent rational geometry, arithmetic and continuum comparison controls.

use navier::{
    hybrid::{
        AmountThreshold, DelayBudget, EpisodePacketStatus, FixedProbeError, MassTolerance,
        Particle, ReferenceEpisode, Simulation, ThresholdDecision,
    },
    periodic::PeriodicTransport,
    reference::{
        Register,
        release::audit::AuditBudget as ReleaseBudget,
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{EndpointBudget, EndpointLimit},
    },
};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;

type Q = BigRational;

fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

fn decode(bits: u64) -> Q {
    let exponent = ((bits >> 52) & 0x7ff) as i32;
    assert_ne!(exponent, 0x7ff);
    let fraction = bits & ((1 << 52) - 1);
    let (mantissa, power) = if exponent == 0 {
        (fraction, -1074)
    } else {
        ((1 << 52) | fraction, exponent - 1075)
    };
    let mut numerator = BigInt::from(mantissa);
    if bits >> 63 != 0 {
        numerator = -numerator;
    }
    if power >= 0 {
        Q::from_integer(numerator << power as usize)
    } else {
        Q::new(numerator, BigInt::from(1) << (-power) as usize)
    }
}

fn scaled<const N: usize>(value: &Register<N>, exponent: usize) -> Q {
    let bytes: Vec<_> = value
        .limbs()
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .collect();
    Q::new(
        BigInt::from(BigUint::from_bytes_le(&bytes)),
        BigInt::from(1) << exponent,
    )
}

fn abs(value: Q) -> Q {
    if value < q(0, 1) { -value } else { value }
}

fn tent(x: &Q) -> Q {
    // The geometry oracle works on a lift, independent of production cell cases.
    let shifted = x + q(1, 2);
    let mut turns = shifted.to_integer();
    if Q::from_integer(turns.clone()) > shifted {
        turns -= 1;
    }
    let distance = abs(x - Q::from_integer(turns));
    if distance >= q(1, 4) {
        q(0, 1)
    } else {
        q(1, 1) - q(4, 1) * distance
    }
}

fn cell_average(n: usize, cell: usize) -> Q {
    let left = q(2 * cell as i64 - 1, 2 * n as i64);
    let right = q(2 * cell as i64 + 1, 2 * n as i64);
    let mut cuts = vec![left.clone(), right.clone()];
    for turn in -1..=2 {
        for knot in [-1, 0, 1] {
            let cut = q(turn, 1) + q(knot, 4);
            if left < cut && cut < right {
                cuts.push(cut);
            }
        }
    }
    cuts.sort();
    let mut integral = q(0, 1);
    for segment in cuts.windows(2) {
        integral += (&segment[1] - &segment[0]) * (tent(&segment[0]) + tent(&segment[1])) / q(2, 1);
    }
    integral * q(n as i64, 1)
}

fn episode(
    n: usize,
    diffusivity: f64,
    velocity: f64,
    position: f64,
    initial: f64,
) -> ReferenceEpisode {
    episode_with_field(diffusivity, velocity, position, vec![initial / n as f64; n])
}

fn episode_with_field(
    diffusivity: f64,
    velocity: f64,
    position: f64,
    field: Vec<f64>,
) -> ReferenceEpisode {
    let n = field.len();
    Simulation::new(
        PeriodicTransport::new(n, 1.0, diffusivity, velocity).unwrap(),
        field,
        Particle {
            position,
            salt_amount: 0.125,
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
    .into_reference_episode()
    .unwrap()
}

fn threshold(value: f64) -> AmountThreshold {
    AmountThreshold::from_bits(value.to_bits()).unwrap()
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

fn operator_charge_oracle(owner: &ReferenceEpisode, diffusivity: f64) -> Q {
    let origin = owner.origin();
    let cells = q(origin.cells() as i64, 1);
    let length = decode(origin.length_bits());
    let diffusion = decode(diffusivity.to_bits()) * &cells * &cells / (&length * &length);
    let velocity = decode(origin.velocity_bits());
    let drift = abs(velocity.clone()) * cells / length;
    let (right, left) = if velocity >= q(0, 1) {
        (&diffusion + drift, diffusion)
    } else {
        (diffusion.clone(), diffusion + drift)
    };
    let rates = origin.rate_bits();
    let discrepancy = abs(decode(rates[0]) - right) + abs(decode(rates[1]) - left);
    q(2, 1) * discrepancy * operator_exposure_oracle(owner)
}

fn operator_exposure_oracle(owner: &ReferenceEpisode) -> Q {
    let origin = owner.origin();
    let words = origin.field();
    let initial_exposure = if words.windows(2).all(|pair| pair[0] == pair[1]) {
        q(0, 1)
    } else {
        words.iter().map(|&word| decode(word)).sum::<Q>()
            * scaled(owner.elapsed().numerator(), 1074)
    };
    let release_exposure = match owner.packet_status() {
        EpisodePacketStatus::Present(_) | EpisodePacketStatus::InitiallyAbsent => q(0, 1),
        EpisodePacketStatus::Released { elapsed, .. } => {
            let stock = decode(origin.packet_bits().unwrap().1);
            let age = scaled(owner.elapsed().numerator(), 1074) - scaled(elapsed.numerator(), 1074);
            assert!(age >= q(0, 1));
            stock * age
        }
    };
    initial_exposure + release_exposure
}

#[test]
fn stored_operator_charge_uses_original_cohorts_and_each_executed_release_age() {
    for velocity in [-0.13, 0.13] {
        let diffusivity = 0.017;
        let mut field = vec![0.03125; 7];
        field[0] += 0.125;
        let mut owner = episode_with_field(diffusivity, velocity, 0.99, field);
        advance(&mut owner, 0.01);
        assert!(matches!(
            owner.packet_status(),
            EpisodePacketStatus::Present(_)
        ));
        let pending = owner
            .seam_tent(threshold(0.2))
            .unwrap()
            .budget()
            .stored_operator_bits();
        let pending_exposure = operator_exposure_oracle(&owner);
        let expected = operator_charge_oracle(&owner, diffusivity);
        assert!(expected > q(0, 1));
        assert!(decode(pending) >= expected);
        // This fixture also rejects an excessively inflated charge. It does not
        // use the production outward arithmetic as its oracle.
        assert!(decode(pending) < q(1, 1_000_000_000_000));
        release(&mut owner);
        let at_release = owner
            .seam_tent(threshold(0.2))
            .unwrap()
            .budget()
            .stored_operator_bits();
        assert_eq!(at_release, pending);
        advance(&mut owner, 0.025);
        let before = owner.snapshot();
        let reading = owner.seam_tent(threshold(0.2)).unwrap();
        let aged = reading.budget().stored_operator_bits();
        assert!(decode(aged) >= operator_charge_oracle(&owner, diffusivity));
        assert!(aged > at_release);
        assert!(decode(aged) < q(1, 1_000_000_000_000));
        let predicted = decode(pending) * operator_exposure_oracle(&owner) / pending_exposure;
        // A generous rounding allowance still rejects a packet charged before
        // release, use of the current population, or use of the full episode age.
        assert!(abs(decode(aged) - &predicted) <= q(1, 1 << 44) * predicted);
        assert_eq!(owner.snapshot(), before);
    }
}

#[test]
fn stationary_uniform_origin_does_not_erase_the_aged_release_charge() {
    let diffusivity = 0.017;
    let mut owner = episode(7, diffusivity, -0.13, 0.99, 0.5);
    advance(&mut owner, 0.01);
    let reading = owner.seam_tent(threshold(0.2)).unwrap();
    assert_eq!(reading.budget().initial_spatial_bits(), 0);
    assert_eq!(reading.budget().stored_operator_bits(), 0);
    release(&mut owner);
    assert_eq!(
        owner
            .seam_tent(threshold(0.2))
            .unwrap()
            .budget()
            .stored_operator_bits(),
        0
    );
    advance(&mut owner, 0.025);
    let reading = owner.seam_tent(threshold(0.2)).unwrap();
    assert_eq!(reading.budget().initial_spatial_bits(), 0);
    assert!(reading.budget().stored_operator_bits() != 0);
    assert!(
        decode(reading.budget().stored_operator_bits())
            >= operator_charge_oracle(&owner, diffusivity)
    );
}

#[test]
fn exact_tent_cell_geometry_and_executed_scalar_for_every_admitted_dimension() {
    for n in 3..=64 {
        let owner = episode(n, 1.0 / 64.0, 0.0, 0.0, 0.5);
        let before = owner.snapshot();
        let reading = owner.seam_tent(threshold(0.2)).unwrap();
        let mut exact_stored = q(0, 1);
        let mut exact_physical = q(0, 1);
        let mut hardware = 0.0_f64;
        for cell in 0..n {
            let encoded = decode(reading.coefficient_bits()[cell]);
            let average = cell_average(n, cell);
            assert!(average <= encoded);
            if reading.coefficient_bits()[cell] != 0 {
                assert!(decode(reading.coefficient_bits()[cell] - 1) < average);
            }
            let amount = decode(owner.state().dissolved()[cell].to_bits());
            exact_stored += &encoded * &amount;
            exact_physical += average * amount;
            hardware +=
                f64::from_bits(reading.coefficient_bits()[cell]) * owner.state().dissolved()[cell];
        }
        assert_eq!(reading.value_bits(), hardware.to_bits());
        assert_eq!(
            scaled(reading.evaluation_numerator(), 2148),
            abs(decode(reading.value_bits()) - exact_stored)
        );
        assert!(
            abs(decode(reading.value_bits()) - exact_physical)
                <= scaled(reading.radius_numerator(), 4297)
        );
        assert_eq!(
            reading.coefficient_bits()[1],
            reading.coefficient_bits()[n - 1]
        );
        assert_eq!(reading.budget().initial_spatial_bits(), 0);
        assert_eq!(reading.budget().release_spatial_bits(), 0);
        assert_eq!(owner.snapshot(), before);
    }
}

#[test]
fn inclusive_threshold_equality_and_three_way_decisions_at_zero_age() {
    let owner = episode(8, 1.0 / 64.0, 0.0, 0.0, 0.5);
    let equal = owner.seam_tent(threshold(0.125)).unwrap();
    assert!(equal.radius_numerator().is_zero());
    assert_eq!(equal.decision(), ThresholdDecision::AtOrAbove);
    assert_eq!(
        owner.seam_tent(threshold(0.25)).unwrap().decision(),
        ThresholdDecision::Below
    );
    let mut owner = owner;
    release(&mut owner);
    assert_eq!(
        owner.seam_tent(threshold(0.2)).unwrap().decision(),
        ThresholdDecision::Unresolved
    );
}

#[test]
fn zero_age_release_and_both_periodic_seams_retain_the_original_source() {
    for position in [0.0, 1.0 / 128.0, 127.0 / 128.0] {
        let mut owner = episode(64, 1.0 / 64.0, 0.0, position, 0.5);
        let origin = owner.origin().clone();
        release(&mut owner);
        let reading = owner.seam_tent(threshold(0.3)).unwrap();
        let physical = q(1, 8) + q(1, 8) * tent(&decode(position.to_bits()));
        assert!(
            abs(decode(reading.value_bits()) - physical)
                <= scaled(reading.radius_numerator(), 4297)
        );
        assert!(reading.budget().release_spatial_bits() != 0);
        assert_eq!(owner.origin(), &origin);
        assert!(std::ptr::eq(reading.episode(), &owner));
    }
}

#[test]
fn very_young_release_uses_finite_geometry_without_a_reciprocal_age() {
    let mut owner = episode(32, 1.0 / 64.0, 1.0 / 16.0, 0.0, 0.5);
    release(&mut owner);
    let at_release = owner
        .seam_tent(threshold(0.3))
        .unwrap()
        .budget()
        .release_spatial_bits();
    advance(&mut owner, 2.0_f64.powi(-100));
    let reading = owner.seam_tent(threshold(0.3)).unwrap();
    assert!(reading.budget().release_spatial_bits() >= at_release);
    assert!(f64::from_bits(reading.budget().release_spatial_bits()) < 0.02);
    assert_eq!(reading.decision(), ThresholdDecision::Below);
}

#[test]
fn native_field_budget_and_exact_chronology_are_retained_through_a_scheduled_release() {
    let mut field = vec![1.0 / 32.0; 16];
    field[0] += 1.0 / 8.0;
    let mut owner = episode_with_field(1.0 / 64.0, 1.0 / 16.0, 31.0 / 32.0, field);
    advance(&mut owner, 1.0 / 64.0);
    release(&mut owner);
    advance(&mut owner, 1.0 / 32.0);
    let before = owner.snapshot();
    let reading = owner.seam_tent(threshold(0.3)).unwrap();
    assert!(std::ptr::eq(reading.numerical_radius(), owner.radius()));
    assert!(scaled(reading.radius_numerator(), 4297) >= scaled(owner.radius().numerator(), 4297));
    assert_eq!(scaled(reading.elapsed().numerator(), 1074), q(1, 32));
    assert!(reading.budget().initial_spatial_bits() != 0);
    assert!(reading.budget().release_spatial_bits() != 0);
    assert_eq!(owner.snapshot(), before);
}

#[test]
fn physical_zero_diffusion_is_unavailable_without_mutating_the_owner() {
    let owner = episode(8, 0.0, 0.0, 0.0, 0.5);
    let before = owner.snapshot();
    assert!(matches!(
        owner.seam_tent(threshold(0.1)),
        Err(FixedProbeError::Diffusion)
    ));
    assert_eq!(owner.snapshot(), before);
}

#[test]
fn zero_population_has_an_exact_zero_observation_before_release() {
    let owner = episode(8, 1.0 / 64.0, 0.0, 0.0, 0.0);
    let reading = owner.seam_tent(threshold(0.0)).unwrap();
    assert_eq!(reading.value_bits(), 0);
    assert!(reading.radius_numerator().is_zero());
    assert_eq!(reading.decision(), ThresholdDecision::AtOrAbove);
}

#[test]
fn unchanged_physical_probe_and_population_have_a_decreasing_zero_age_mesh_radius() {
    let mut previous = q(1, 1);
    for n in [4, 8, 16, 32, 64] {
        let mut owner = episode(n, 1.0 / 64.0, 0.0, 0.0, 0.5);
        release(&mut owner);
        let reading = owner.seam_tent(threshold(0.3)).unwrap();
        let radius = scaled(reading.radius_numerator(), 4297);
        assert!(radius < previous);
        assert_eq!(
            reading.budget().release_spatial_bits(),
            (3.0 / (8.0 * n as f64)).to_bits()
        );
        assert!(abs(decode(reading.value_bits()) - q(1, 4)) <= radius);
        previous = radius;
    }
}

#[test]
fn wrong_volume_normalization_and_wrong_source_are_falsified_by_the_same_cut_oracle() {
    let owner = episode(16, 1.0 / 64.0, 0.0, 0.0, 0.5);
    let reading = owner.seam_tent(threshold(0.2)).unwrap();
    let radius = scaled(reading.radius_numerator(), 4297);
    let value = decode(reading.value_bits());
    assert!(abs(value.clone() - q(1, 8)) <= radius);
    assert!(abs(value.clone() - q(2, 1)) > radius); // Erroneous extra cell-volume division.
    assert!(abs(value - q(1, 4)) > radius); // A different initial population.
}

// Alternating Taylor bounds after dyadic range reduction, then exact squaring.
fn exp_minus(x: &Q) -> (Q, Q) {
    let mut reduced = x.clone();
    let mut squarings = 0;
    while reduced > q(1, 2) {
        reduced /= q(2, 1);
        squarings += 1;
    }
    let mut term = q(1, 1);
    let mut sum = term.clone();
    let mut upper = sum.clone();
    for order in 1..=21 {
        term = -term * &reduced / q(order, 1);
        sum += &term;
        if order == 20 {
            upper = sum.clone();
        }
    }
    let mut lower = sum;
    for _ in 0..squarings {
        lower = &lower * &lower;
        upper = &upper * &upper;
    }
    (lower, upper)
}

// An independent continuum heat-kernel pairing for an atom at the tent peak.
// The admitted decimal bounds on pi and a positive Fourier tail are explicit.
fn continuum_heat(age: Q, diffusion: Q) -> (Q, Q) {
    let pi_lower = q(314159, 100000);
    let pi_upper = q(314160, 100000);
    let mut lower = q(1, 4);
    let mut upper = lower.clone();
    const MODES: i64 = 16;
    for mode in 1..=MODES {
        let coefficient = if mode % 4 == 0 {
            0
        } else if mode % 2 == 0 {
            4
        } else {
            2
        };
        if coefficient == 0 {
            continue;
        }
        let m2 = q(mode * mode, 1);
        let exponent_lo = q(4, 1) * &diffusion * &age * &pi_lower * &pi_lower * &m2;
        let exponent_hi = q(4, 1) * &diffusion * &age * &pi_upper * &pi_upper * &m2;
        let (decay_lo, _) = exp_minus(&exponent_hi);
        let (_, decay_hi) = exp_minus(&exponent_lo);
        lower += q(2 * coefficient, 1) * decay_lo / (&pi_upper * &pi_upper * &m2);
        upper += q(2 * coefficient, 1) * decay_hi / (&pi_lower * &pi_lower * &m2);
    }
    // Sum_{m>M} 2*c_m <= 8/(9*M), using pi>3. The exponential factor
    // is at most (1+x/16)^-16, since log(1+x/16)<=x/16.
    let x = q(36 * (MODES + 1) * (MODES + 1), 1) * diffusion * age;
    let base = q(1, 1) + x / q(16, 1);
    let mut tail_denominator = q(1, 1);
    for _ in 0..16 {
        tail_denominator *= &base;
    }
    upper += q(8, 9 * MODES) / tail_denominator;
    (lower, upper)
}

#[test]
fn evolved_reading_contains_an_independent_continuum_heat_observation() {
    let mut owner = episode(32, 1.0 / 64.0, 0.0, 0.0, 0.5);
    release(&mut owner);
    advance(&mut owner, 1.0 / 32.0);
    let reading = owner.seam_tent(threshold(0.3)).unwrap();
    assert_eq!(scaled(reading.elapsed().numerator(), 1074), q(1, 32));
    let EpisodePacketStatus::Released { elapsed, .. } = owner.packet_status() else {
        panic!("the continuum oracle requires the retained release");
    };
    assert_eq!(scaled(elapsed.numerator(), 1074), q(0, 1));
    let (atom_lower, atom_upper) = continuum_heat(q(1, 32), q(1, 64));
    let physical_lower = q(1, 8) + q(1, 8) * atom_lower;
    let physical_upper = q(1, 8) + q(1, 8) * atom_upper;
    assert!(physical_upper.clone() - &physical_lower < q(1, 1000));
    let radius = scaled(reading.radius_numerator(), 4297);
    let value = decode(reading.value_bits());
    assert!(value.clone() - &radius <= physical_lower);
    assert!(physical_upper <= value + radius);
}
