use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;

use navier::flow::{Ends, EnergyLedger};

use super::*;

// The velocity is constant and exactly divergence-free. Its square
// can be out of range before multiplication by the cell volume.
fn uniform_energy(speed_exp: i32, width_exp: i32, energy_exp: i32) {
    let speed = 2.0_f64.powi(speed_exp);
    let domain = Domain::periodic([2.0_f64.powi(width_exp); 2]).unwrap();
    let flow = Flow::new(domain, [4; 2], Viscosity::ZERO, |axis, _| {
        if axis == 0 { speed } else { 0.0 }
    })
    .unwrap();
    assert_eq!(flow.kinetic_energy(), 2.0_f64.powi(energy_exp));
}

#[test]
fn kinetic_volume_rescues_an_overflowing_square() {
    uniform_energy(560, -100, 919);
}

#[test]
fn kinetic_volume_rescues_an_underflowing_square() {
    uniform_energy(-560, 100, -921);
}

/// From 0.2 m/s to 0.5 m/s over an area of 6 m², while the flow stays uniform.
#[test]
fn ledger_books_the_work_of_a_force_along_the_last_axis() {
    let domain = Domain::<2>::periodic([2.0, 3.0]).unwrap();
    let stream = |axis: usize, _: [f64; 2]| if axis == 1 { 0.2 } else { 0.0 };
    let flow = Flow::new(domain, [4, 5], Viscosity::ZERO, stream).unwrap();
    let mut flow = flow.with_force([0.0, 3.0]).unwrap();
    let energy = flow.step(TimeStep::Fixed(0.1)).unwrap().energy;
    let off = largest(errors(&flow, |axis, _| if axis == 1 { 0.5 } else { 0.0 }));
    assert!(off < 4.0 * f64::EPSILON, "{off:e}");
    for (booked, expected) in [
        (energy.before, 0.12),
        (energy.after, 0.75),
        (energy.force_work, 0.63),
        (energy.residual(), 0.0),
    ] {
        assert!((booked - expected).abs() < 8.0 * f64::EPSILON, "{energy:?}");
    }
    assert_eq!([energy.dissipated, energy.wall_work], [0.0; 2]);
}

#[test]
fn ledger_books_negative_work_for_a_wall_that_brakes() {
    let domain = Domain::couette([1.0; 2], speed(0.5)).unwrap();
    let stream = |axis: usize, _: [f64; 2]| if axis == 0 { 1.0 } else { 0.0 };
    let mut flow = Flow::new(domain, [4, 8], viscosity(0.1), stream).unwrap();
    // The wall meets a drag of `nu (w - u) / (h / 2)` over a length of 1 m.
    let dt = 1e-3 * flow.step_limit();
    let energy = flow.step(TimeStep::Fixed(dt)).unwrap().energy;
    let expected = 0.5 * 0.1 * (0.5 - 1.0) * 16.0 * dt;
    assert!(
        (energy.wall_work / expected - 1.0).abs() < 1e-2,
        "{energy:?}"
    );
    assert!(
        energy.residual().abs() < 1e-8 * energy.dissipated,
        "{energy:?}"
    );
}

/// A lid that slides along axis 0 above axis 1, and the same one the other way
/// round. The faces of the side walls that touch it stand still in both.
#[test]
fn ledger_does_not_depend_on_the_names_of_the_axes() {
    let walls = |upper| Ends::Walls {
        lower: [0.0; 2],
        upper,
    };
    let still = walls([0.0; 2]);
    let upright = Domain::new([1.0, 1.5], [still, walls([1.0, 0.0])]).unwrap();
    let turned = Domain::new([1.5, 1.0], [walls([0.0, 1.0]), still]).unwrap();
    let mut upright = Flow::at_rest(upright, [6, 7], viscosity(0.1)).unwrap();
    let mut turned = Flow::at_rest(turned, [7, 6], viscosity(0.1)).unwrap();
    for _ in 0..20 {
        let size = TimeStep::Fixed(5e-3);
        let [one, other] = [&mut upright, &mut turned].map(|f| f.step(size).unwrap().energy);
        for (a, b) in [
            (one.after, other.after),
            (one.dissipated, other.dissipated),
            (one.wall_work, other.wall_work),
        ] {
            assert!((a / b - 1.0).abs() < 1e-13, "{one:?} {other:?}");
        }
    }
}

#[test]
fn ledger_of_a_fluid_at_rest_is_empty() {
    let domain = Domain::<3>::channel([1.0; 3]).unwrap();
    let mut flow = Flow::at_rest(domain, [4; 3], viscosity(0.1)).unwrap();
    let energy = flow.step(TimeStep::Fixed(1e-3)).unwrap().energy;
    assert_eq!(energy, EnergyLedger::ZERO);
}

/// Scale lengths and velocities by h, so all five entries scale by h⁴.
/// With h = 2²⁵⁵ the gain and loss together exceed the binary64 range.
#[test]
fn wall_and_drive_can_pay_for_more_than_the_largest_finite_energy() {
    fn step(h: f64) -> EnergyLedger {
        let wall = [2.5 * h, 0.0];
        let ends = Ends::Walls {
            lower: wall,
            upper: wall,
        };
        let domain = Domain::new([4.0 * h; 2], [Ends::Periodic, ends]).unwrap();
        let mut flow = Flow::at_rest(domain, [4; 2], viscosity(4.0 * h * h))
            .unwrap()
            .with_force([32.0 * h, 0.0])
            .unwrap();
        let mut pool = flow.clone();
        pool.set_threads(std::num::NonZeroUsize::new(2).unwrap())
            .unwrap();
        let dt = TimeStep::Fixed(1.0 / 32.0);
        let report = flow.step(dt).unwrap();
        assert_eq!(pool.step(dt).unwrap(), report);
        report.energy
    }

    let unit = step(1.0);
    let large = step(2.0_f64.powi(255));
    assert!((large.after + large.dissipated).is_infinite());
    assert!(large.residual().is_finite());
    assert_eq!(large.residual(), unit.residual() * 2.0_f64.powi(1020));
}

fn reported([before, after, dissipated, driven_work, wall_work]: [f64; 5]) -> EnergyLedger {
    let mut ledger = EnergyLedger::ZERO;
    ledger.before = before;
    ledger.after = after;
    ledger.dissipated = dissipated;
    ledger.driven_work = driven_work;
    ledger.wall_work = wall_work;
    ledger
}

#[test]
fn a_cancelled_overflow_keeps_the_last_subnormal() {
    let (max, tiny) = (f64::MAX, f64::from_bits(1));
    let mut ledger = reported([tiny, max, max, max, max]);
    assert_eq!(ledger.residual(), -tiny);
    ledger.before = -0.0;
    assert_eq!(ledger.residual().to_bits(), 0);
    ledger.wall_work = 0.0;
    assert_eq!(ledger.residual(), max);
    ledger.driven_work = 0.0;
    assert_eq!(ledger.residual(), f64::INFINITY);
}

#[test]
fn the_last_term_can_break_a_halfway_tie_in_either_direction() {
    let half = f64::EPSILON / 2.0;
    let tiny = f64::from_bits(1);
    for lo in [1.0_f64, 1.0_f64.next_up()] {
        let mut ledger = reported([0.0, lo, half, 0.0, tiny]);
        assert_eq!(ledger.residual(), lo);
        ledger.wall_work = 0.0;
        let even = if lo == 1.0 { lo } else { lo.next_up() };
        assert_eq!(ledger.residual(), even);
        ledger.wall_work = -tiny;
        assert_eq!(ledger.residual(), lo.next_up());
    }
}

#[test]
fn a_nonfinite_ledger_entry_cannot_cancel_away() {
    for bad in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        let mut fields = [bad, 1.0, 1.0, 1.0, 1.0];
        for _ in 0..fields.len() {
            assert!(!reported(fields).residual().is_finite());
            fields.rotate_left(1);
        }
        assert!(!reported([0.0, 0.0, bad, bad, 0.0]).residual().is_finite());
    }
}

proptest! {
    #[test]
    fn residual_is_nearest_even_to_the_exact_signed_balance(
        words in prop::array::uniform5((0..=f64::MAX.to_bits(), any::<bool>())),
    ) {
        let fields = words.map(|(bits, sign)| f64::from_bits(bits | (u64::from(sign) << 63)));
        let result = reported(fields).residual();
        let exact = |x| BigRational::from_float(x).unwrap();
        let [before, after, loss, push, wall] = fields.map(exact);
        let x = after - before + loss - push - wall;
        let negative = x < BigRational::from_integer(0.into());
        prop_assert_eq!(result.is_sign_negative(), negative);
        let x = if negative { -x } else { x };
        let last = (BigInt::from(1) << 1024usize) - (BigInt::from(1) << 970usize);
        if x >= BigRational::from_integer(last) {
            prop_assert!(result.is_infinite());
        } else {
            prop_assert!(result.is_finite());
            let y = result.abs();
            let even = y.to_bits() & 1 == 0;
            let twice = x * BigInt::from(2);
            let lower = exact(y.next_down()) + exact(y);
            prop_assert!(twice > lower || (twice == lower && even));
            if y < f64::MAX {
                let upper = exact(y) + exact(y.next_up());
                prop_assert!(twice < upper || (twice == upper && even));
            }
        }
    }
}

#[test]
fn an_overflowing_lid_square_does_not_reject_a_finite_step() {
    let walls = Ends::Walls {
        lower: [0.0; 2],
        upper: [2.0_f64.powi(560), 0.0],
    };
    let domain = Domain::new([4.0; 2], [Ends::Periodic, walls]).unwrap();
    let mut serial = Flow::at_rest(domain, [4; 2], viscosity(2.0_f64.powi(-200))).unwrap();
    let mut pool = serial.clone();
    pool.set_threads(std::num::NonZeroUsize::new(4).unwrap())
        .unwrap();
    let dt = 2.0_f64.powi(-570);
    assert!(dt < serial.step_limit());
    let report = serial.step(TimeStep::Fixed(dt)).unwrap();
    assert_eq!(pool.step(TimeStep::Fixed(dt)).unwrap(), report);
    let energy = report.energy;
    assert_eq!(
        [energy.dissipated, energy.wall_work],
        [2.0_f64.powi(353); 2]
    );
    assert!(energy.after > 0.0 && energy.after.is_finite());
    assert_eq!(energy.residual(), energy.after);
}

#[test]
fn inviscid_layers_book_positive_zero_for_both_wall_rates() {
    let lid = 2.0_f64.powi(560);
    let walls = Ends::Walls {
        lower: [-lid, 0.0],
        upper: [lid, 0.0],
    };
    let domain = Domain::new([4.0; 2], [Ends::Periodic, walls]).unwrap();
    let stream = |axis: usize, _: [f64; 2]| if axis == 0 { 1.0 } else { 0.0 };
    for nu in [0.0, -0.0] {
        let serial = Flow::new(domain, [7, 4], viscosity(nu), stream).unwrap();
        let mut pool = serial.clone();
        pool.set_threads(std::num::NonZeroUsize::new(3).unwrap())
            .unwrap();
        for mut flow in [serial, pool] {
            let dt = 2.0_f64.powi(-570);
            assert!(dt < flow.step_limit());
            let energy = flow.step(TimeStep::Fixed(dt)).unwrap().energy;
            assert_eq!(energy.dissipated.to_bits(), 0);
            assert_eq!(energy.wall_work.to_bits(), 0);
            assert!(energy.before > 0.0);
            assert_eq!(energy.after, energy.before);
            assert_eq!(energy.residual(), 0.0);
        }
    }
}
