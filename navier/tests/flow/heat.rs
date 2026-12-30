//! Wall measurements on exact binary64 inputs, including unrepresentable intermediates.

use super::*;
use navier::flow::Wall;
use num_rational::BigRational;
use proptest::prelude::*;

fn plate([lower, upper]: [f64; 2], k: f64, low: [f64; 4], high: [f64; 4]) -> Flow<2> {
    Flow::at_rest(Domain::channel([1.0; 2]).unwrap(), [4; 2], Viscosity::ZERO)
        .unwrap()
        .with_scalar(
            k,
            |_, wall| Side::Held(if wall == Wall::Lower { lower } else { upper }),
            |[x, y]| {
                let i = (4.0 * x) as usize;
                if y < 0.25 {
                    low[i]
                } else if y > 0.75 {
                    high[i]
                } else {
                    0.0
                }
            },
        )
        .unwrap()
}

#[test]
fn subnormal_plate_gaps_survive_spatial_averaging() {
    let t = f64::from_bits(1);
    for sign in [1.0, -1.0] {
        let gap = sign * t;
        let first = [gap, 0.0, 0.0, 0.0];
        let weak = plate([gap, 0.0], 1.0, first, [0.0; 4]);
        assert_eq!(weak.nusselt(1), Some(3.0));
        assert_eq!(weak.scalar_flux(1, Wall::Lower), Some(6.0 * gap));
        let opposed = plate([gap, -gap], 2.0_f64.powi(100), first, [0.0; 4]);
        assert_eq!(opposed.nusselt(1), Some(3.5));
        assert_eq!(
            opposed.scalar_flux(1, Wall::Lower),
            Some(6.0 * gap * 2.0_f64.powi(100))
        );
    }
}

#[test]
fn the_gradient_and_plate_difference_need_not_fit() {
    let m = f64::MAX;
    let hot = plate([m, -m], 0.125, [0.0; 4], [0.0; 4]);
    assert_eq!(hot.nusselt(1), Some(4.0));
    assert_eq!(hot.scalar_flux(1, Wall::Lower), Some(m));
    assert_eq!(hot.scalar_flux(1, Wall::Upper), Some(-m));
    let reversed = plate([-m, m], 0.0625, [m; 4], [-m; 4]);
    assert_eq!(reversed.nusselt(1), Some(8.0));
    assert_eq!(reversed.scalar_flux(1, Wall::Lower), Some(-m));
    assert_eq!(reversed.scalar_flux(1, Wall::Upper), Some(m));
}

#[test]
fn nusselt_rounds_exact_ties_at_both_ends_of_binary64() {
    for sign in [1.0, -1.0] {
        let above = |tail| {
            plate(
                [sign, 0.0],
                1.0,
                [0.0; 4],
                [f64::MAX, 2.0_f64.powi(970), -4.0 * sign, tail],
            )
            .nusselt(1)
            .unwrap()
        };
        assert_eq!(above(-1.0), sign * f64::MAX);
        assert_eq!(above(0.0), sign * f64::INFINITY);
        let tiny = f64::from_bits(1);
        let below = |tail| {
            plate(
                [2.0 * sign, 0.0],
                1.0,
                [0.0; 4],
                [-8.0 * sign, tail, 0.0, 0.0],
            )
            .nusselt(1)
            .unwrap()
        };
        assert_eq!(below(tiny).to_bits(), (sign * 0.0).to_bits());
        assert_eq!(below(3.0 * tiny), sign * 2.0 * tiny);
    }
}

#[test]
fn odd_wall_counts_are_independent_of_layer_count() {
    let plates = |_, wall| Side::Held(if wall == Wall::Lower { 0.5 } else { -0.5 });
    let initial = |[x, y]: [f64; 2]| {
        if y < 1.0 && x < 1.0 {
            0.5
        } else if y > 6.0 && x > 4.0 {
            -0.25
        } else {
            0.0
        }
    };
    let flow = Flow::at_rest(
        Domain::channel([5.0, 7.0]).unwrap(),
        [5, 7],
        Viscosity::ZERO,
    )
    .unwrap()
    .with_scalar(0.25, plates, initial)
    .unwrap();
    // Unit spacing, five faces. Inward sums of the temperature jumps are 2 and -9/4.
    let lower = rational(1.0) / rational(5.0);
    let upper = -rational(9.0) / rational(40.0);
    let conduction = rational(0.25) / rational(7.0);
    let nu = (&lower - &upper) / (rational(2.0) * conduction);
    assert!(rounds_to(lower, flow.scalar_flux(1, Wall::Lower).unwrap()));
    assert!(rounds_to(upper, flow.scalar_flux(1, Wall::Upper).unwrap()));
    assert!(rounds_to(nu, flow.nusselt(1).unwrap()));
}

proptest! {
    #[test]
    fn both_wall_fluxes_and_signed_transfer_round_once(
        walls in proptest::array::uniform2(finite_word()),
        low in proptest::array::uniform4(finite_word()),
        high in proptest::array::uniform4(finite_word()),
        k in 1..=f64::MAX.to_bits(),
    ) {
        prop_assume!(walls[0] != walls[1]);
        let k = f64::from_bits(k);
        let flow = plate(walls, k, low, high);
        let inward = |w, cells: [f64;4]| cells.into_iter()
            .map(|c| rational(w) - rational(c)).sum::<BigRational>() * rational(2.0) * rational(k);
        let lower = inward(walls[0], low);
        let upper = inward(walls[1], high);
        let conduction = (rational(walls[0]) - rational(walls[1])) * rational(k);
        let nu = (&lower - &upper) / (rational(2.0) * conduction);
        prop_assert!(rounds_to(nu, flow.nusselt(1).unwrap()));
        prop_assert!(rounds_to(lower, flow.scalar_flux(1, Wall::Lower).unwrap()));
        prop_assert!(rounds_to(upper, flow.scalar_flux(1, Wall::Upper).unwrap()));
    }
}
