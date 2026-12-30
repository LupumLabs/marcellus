//! Vorticity, enstrophy, Q and the shear at walls.

use navier_core::staggered::{
    Wall, enstrophy, q_criterion, vorticity, vorticity3, wall_shear_rate,
};

use super::*;

/// The vorticity around the axis that completes `[a, b]`, at a cell centre.
fn turn<const D: usize>(u: &Faces<D>, [a, b]: [usize; 2], cell: [usize; D]) -> Sum {
    reference::around(|[up_a, up_b]| {
        let mut sum = reference::slope(u, [b, a], cell, [up_b, up_a]);
        sum.absorb(reference::slope(u, [a, b], cell, [up_a, up_b]).times(-1.0));
        sum
    })
}

fn q(u: &Faces<3>, cell: [usize; 3]) -> Sum {
    let mut sum = Sum::default();
    for a in 0..3 {
        let stretch = reference::stretch(u, a, cell);
        sum.absorb(stretch.by(stretch).times(-0.5));
        for b in 0..a {
            let product = reference::around(|[up_a, up_b]| {
                let one = reference::slope(u, [a, b], cell, [up_a, up_b]);
                one.by(reference::slope(u, [b, a], cell, [up_b, up_a]))
            });
            sum.absorb(product.times(-1.0));
        }
    }
    sum
}

#[track_caller]
fn matches<const D: usize>(field: &Cells<D>, plain: impl Fn([usize; D]) -> Sum) {
    for (cell, value) in indices(field.layout()).zip(field.values()) {
        let sum = plain(cell);
        assert!(sum.agrees(*value), "{value} at {cell:?} is not {sum:?}");
    }
}

/// The sum of `V d²` over the cells, with `d` the divergence.
fn squared_divergence<const D: usize>(u: &Faces<D>) -> Sum {
    let mut sum = Sum::default();
    for cell in indices(u.layout()) {
        let d = reference::divergence(u, cell);
        sum.absorb(d.by(d).times(u.layout().cell_volume()));
    }
    sum
}

/// `dissipation = nu (2 enstrophy + sum V d²)`, for any velocity.
fn dissipation_is_enstrophy<const D: usize>(velocity: &Velocity<D>, solenoidal: bool) {
    let u = velocity.faces();
    let dissipation = friction(u, 1.0).dissipation;
    let squares = squared_divergence(u);
    let mut expected = dissipation;
    if solenoidal {
        expected = expected.through(squares);
    } else {
        expected.absorb(squares.times(-1.0));
    }
    let twice = 2.0 * enstrophy(velocity);
    assert!(expected.agrees(twice), "{twice} is not {expected:?}");
}

fn wall_shear_accounts_for_the_wall_power<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let velocity = rough(&layout, &mut noise(seed));
    let u = velocity.faces();
    let mut power = 0.0;
    for (b, ends) in layout.ends().into_iter().enumerate() {
        let rates = [Wall::Lower, Wall::Upper].map(|wall| wall_shear_rate(&velocity, b, wall));
        let Ends::Walls { lower, upper } = ends else {
            assert_eq!(rates, [None; 2]);
            continue;
        };
        let others = (0..D).filter(|&c| c != b);
        let sides = others.map(|c| layout.cells()[c] as f64 * layout.spacing()[c]);
        let area: f64 = sides.product();
        for ((rate, slide), up) in rates.into_iter().zip([lower, upper]).zip([false, true]) {
            let rate = rate.unwrap();
            assert_eq!(rate[b], 0.0);
            for a in (0..D).filter(|&a| a != b) {
                let plain = reference::wall_shear(u, a, b, up);
                assert!(plain.agrees(rate[a]), "{} is not {plain:?}", rate[a]);
                power += area * NU * rate[a] * slide[a];
            }
        }
    }
    assert_eq!(wall_shear_rate(&velocity, D, Wall::Lower), None);
    let expected = friction(u, NU).wall_power;
    assert!(expected.agrees(power), "{power} is not {expected:?}");
}

proptest! {
    #[test]
    fn vorticity_and_q_match_plain_loops(
        (plane, seed) in case([3..7, 3..20]),
        (space, other) in case([3..7, 3..7, 3..20]),
    ) {
        let velocity = rough(&plane, &mut noise(seed));
        let field = vorticity(&velocity).unwrap();
        matches(&field, |cell| turn(velocity.faces(), [0, 1], cell));

        let velocity = rough(&space, &mut noise(other));
        let fields = vorticity3(&velocity).unwrap();
        for (field, pair) in fields.iter().zip([[1, 2], [2, 0], [0, 1]]) {
            matches(field, |cell| turn(velocity.faces(), pair, cell));
        }
        matches(&q_criterion(&velocity).unwrap(), |cell| q(velocity.faces(), cell));
    }

    /// Between walls too, and whether they move or not.
    #[test]
    fn enstrophy_accounts_for_the_dissipation(
        (plane, seed) in case([3..7, 3..20]),
        (space, other) in case([3..7, 3..7, 3..20]),
    ) {
        dissipation_is_enstrophy(&rough(&plane, &mut noise(seed)), false);
        dissipation_is_enstrophy(&rough(&space, &mut noise(other)), false);
        dissipation_is_enstrophy(&solenoidal(&plane, &mut noise(seed)), true);
        dissipation_is_enstrophy(&solenoidal(&space, &mut noise(other)), true);
    }

    #[test]
    fn q_sums_to_minus_half_the_squared_divergence(
        (layout, seed) in case([3..7, 3..7, 3..20]),
    ) {
        for (velocity, conserves) in [
            (rough(&layout, &mut noise(seed)), false),
            (solenoidal(&layout, &mut noise(seed)), true),
        ] {
            let u = velocity.faces();
            let sum: f64 = q_criterion(&velocity).unwrap().values().iter().sum();
            let sum = sum * layout.cell_volume();
            let mut terms = Sum::default();
            for cell in indices(&layout) {
                terms.absorb(q(u, cell).times(layout.cell_volume()));
            }
            if conserves {
                prop_assert!(sum.abs() <= terms.rounding(), "{sum}, {terms:?}");
            }
            let expected = squared_divergence(u).times(-0.5).through(terms);
            prop_assert!(expected.agrees(sum), "{sum} is not {expected:?}");
        }
    }

    #[test]
    fn shear_at_walls_accounts_for_their_power(
        plane in case([3..7, 3..20]),
        space in case([3..7, 3..7, 3..20]),
    ) {
        wall_shear_accounts_for_the_wall_power(plane);
        wall_shear_accounts_for_the_wall_power(space);
    }
}

/// Every number here is a short binary fraction, so nothing rounds.
#[test]
fn a_shear_between_walls_is_exact() {
    fn check<const D: usize>(a: usize, b: usize) -> Velocity<D> {
        let along = |speed| from_fn(|c| if c == a { speed } else { 0.0 });
        let mut ends = [Ends::Periodic; D];
        ends[b] = walls(along(-1.0), along(3.0));
        let layout = Layout::new([4; D], [2.0; D], ends).unwrap();
        let profile = |c, x: [f64; D]| if c == a { 2.0 * x[b] - 1.0 } else { 0.0 };
        let velocity = Faces::sample(&layout, profile).unwrap().close();
        // Half of two squared, over the whole box.
        assert_eq!(enstrophy(&velocity), 2.0 * 2.0_f64.powi(D as i32));
        let rate = |wall| wall_shear_rate(&velocity, b, wall);
        assert_eq!(rate(Wall::Lower), Some(along(-2.0)));
        assert_eq!(rate(Wall::Upper), Some(along(2.0)));
        velocity
    }
    for (a, b) in [(0, 1), (1, 0)] {
        let field = vorticity(&check::<2>(a, b)).unwrap();
        let turn = if a == 0 { -2.0 } else { 2.0 };
        assert!(field.values().iter().all(|w| *w == turn));
    }
    for (a, b) in [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)] {
        let velocity = check::<3>(a, b);
        let fields = vorticity3(&velocity).unwrap();
        for (c, field) in fields.iter().enumerate() {
            // `curl` of a flow along `a` that grows along `b` is minus `a x b`.
            let turn = if c == a || c == b {
                0.0
            } else if (a + 1) % 3 == b {
                -2.0
            } else {
                2.0
            };
            assert!(field.values().iter().all(|w| *w == turn));
        }
        // It turns as fast as it strains.
        let q = q_criterion(&velocity).unwrap();
        assert!(q.values().iter().all(|q| *q == 0.0));
    }
}

/// The faces of the side walls touch the lid at the corners, but do not move.
#[test]
fn a_lid_over_fluid_at_rest_leaves_the_corners_out() {
    for lid in 0..2 {
        let mut ends = [walls([0.0; 2], [0.0; 2]); 2];
        ends[lid] = walls([0.0; 2], from_fn(|a| if a == lid { 0.0 } else { 1.0 }));
        let layout = Layout::new([4; 2], [4.0; 2], ends).unwrap();
        let velocity = zeros(&layout).close();
        // Three edges under the lid with a shear of two, half of each inside.
        assert_eq!(enstrophy(&velocity), 3.0);
        let mean = wall_shear_rate(&velocity, lid, Wall::Upper).unwrap();
        assert_eq!(mean[1 - lid], 1.5);
        let turn = if lid == 0 { 0.5 } else { -0.5 };
        for (cell, w) in indices(&layout).zip(vorticity(&velocity).unwrap().values()) {
            let edges = match (cell[lid], cell[1 - lid]) {
                (3, 0 | 3) => 1.0,
                (3, _) => 2.0,
                _ => 0.0,
            };
            assert_eq!(*w, edges * turn, "lid across axis {lid}, {cell:?}");
        }
    }
}

/// The square of the vorticity, or viscosity times it, over- or underflows in these
/// flows. The powers of two scale every number without rounding.
#[test]
fn integrals_of_squared_gradients_survive_grids_of_any_size() {
    let scaled = |size: i32, speed: i32, nu: i32| {
        let [size, speed, nu] = [size, speed, nu].map(|power| 2.0_f64.powi(power));
        let lid = walls([0.0; 3], [0.1 * speed, 0.1 * speed, 0.0]);
        let lengths = [1.0, 2.5, 1.7].map(|length| length * size);
        let ends = [Ends::Periodic, Ends::Periodic, lid];
        let layout = Layout::new([4, 3, 5], lengths, ends).unwrap();
        let mut noise = noise(3);
        let velocity = rough(&layout, &mut || noise() * speed);
        let rates = energy_rates(&velocity, 0.3 * nu);
        [enstrophy(&velocity), rates.dissipation, rates.wall_power]
    };
    let plain = scaled(0, 0, 0);
    // The wall brakes: a negative sum has to come through as well.
    assert!(plain[2] < 0.0, "{plain:?}");
    for (size, speed, nu) in [
        (-300, 300, -1000),
        (300, -300, 900),
        (336, -163, -301),
        (-330, 0, -600),
        (300, -100, -900),
        // The volume times the sum does, too.
        (300, 300, -1000),
        (-300, -400, 1000),
    ] {
        let turn = size + 2 * speed;
        let expected = [turn, turn + nu, turn + nu].map(|power| 2.0_f64.powi(power));
        let expected: [f64; 3] = from_fn(|i| plain[i] * expected[i]);
        assert_eq!(scaled(size, speed, nu), expected, "{size} {speed} {nu}");
    }
}

/// A flow along axis 1 whose sixteen links along axis 0 each jump by `2^jump`. The
/// second derivative is minus twice the jump at half the faces.
#[test]
fn integrals_keep_a_jump_along_an_axis_of_any_spacing() {
    let two = |power: i32| 2.0_f64.powi(power);
    for (spacing, jump, nu, viscous) in [
        // The square of the ratio of the spacings underflows.
        ([300, -300], 300, 0, true),
        ([300, -300], 0, 0, true),
        // So does that of the vorticity here, and it overflows in the next. The
        // acceleration does the same.
        ([505, -300], -60, 0, false),
        ([-505, 300], 60, 0, false),
        // The sum of the squared jumps overflows.
        ([0, 0], 510, -10, true),
        // The weight of the squares over- and underflows, and that of the jumps.
        ([-400, 500], -300, 400, false),
        ([400, -500], 300, -400, false),
    ] {
        let lengths = spacing.map(|power| 4.0 * two(power));
        let layout = Layout::new([4; 2], lengths, [Ends::Periodic; 2]).unwrap();
        let comb = |a, index: [usize; 2]| if a == 1 { (index[0] % 2) as f64 } else { 0.0 };
        let velocity = reference::faces(&layout, |a, index| comb(a, index) * two(jump)).close();
        let squares = 4 + 2 * jump - spacing[0] + spacing[1];
        let case = format!("{spacing:?} {jump} {nu}");
        assert_eq!(enstrophy(&velocity), two(squares - 1), "{case}");
        let lost = two(squares + nu);
        assert_eq!(energy_rates(&velocity, two(nu)).dissipation, lost, "{case}");
        if viscous {
            let mut force = zeros(&layout);
            add_viscosity(&velocity, two(nu), &mut force).unwrap();
            assert_eq!(work(&force, &velocity, 1.0).unwrap(), -lost, "{case}");
        }
    }
}

/// The square of the speed overflows, but the squared jumps and the power do not.
#[test]
fn a_fast_pair_of_walls_has_a_finite_power() {
    let two = |power: i32| 2.0_f64.powi(power);
    let slide = [two(540), 0.0];
    let ends = [Ends::Periodic, walls(slide, slide)];
    let layout = Layout::new([4; 2], [4.0; 2], ends).unwrap();
    let speed = [two(540) - two(490), 0.0];
    let velocity = reference::faces(&layout, |a, _| speed[a]).close();
    // Eight faces, each with a jump of `2^490` over half a cell.
    let rates = energy_rates(&velocity, two(-100));
    assert_eq!(rates.wall_power, two(3 + 540 - 100 + 491));
    assert_eq!(rates.dissipation, two(3 - 1 - 100 + 2 * 491));
}

/// Half the largest power of two that a sum of the squares could give, by either
/// axis of the lid.
#[test]
fn a_viscous_lid_spends_all_that_an_f64_can_hold() {
    let two = |power: i32| 2.0_f64.powi(power);
    for lid in 0..2 {
        let mut ends = [Ends::Periodic; 2];
        ends[lid] = walls([0.0; 2], from_fn(|a| if a == lid { 0.0 } else { 1.0 }));
        let layout = Layout::new([4; 2], [4.0; 2], ends).unwrap();
        // Four faces, each with a jump of one over half a cell.
        let rates = energy_rates(&zeros(&layout).close(), two(1020));
        assert_eq!(
            (rates.dissipation, rates.wall_power),
            (two(1023), two(1023)),
            "lid across axis {lid}"
        );
    }
}

/// Each row gains `2^1026` from one wall and loses it to the other.
#[test]
fn opposite_powers_of_two_walls_cancel() {
    let two = |power: i32| 2.0_f64.powi(power);
    let belt = walls([two(20), 0.0, 0.0], [two(20), 0.0, 0.0]);
    let ends = [Ends::Periodic, Ends::Periodic, belt];
    let layout = Layout::new([4; 3], [two(12); 3], ends).unwrap();
    let velocity = reference::faces(&layout, |a, [_, y, z]| match (a, z) {
        (0, 0) => two(20) + [32.0, -32.0][y % 2],
        (0, 3) => two(20) - [32.0, -32.0][y % 2],
        (0, _) => two(20),
        _ => 0.0,
    });
    // Per row, in units of 32²: 6 for the links along it and 8 for those to the next.
    let rates = energy_rates(&velocity.close(), two(990));
    assert_eq!(
        (rates.dissipation, rates.wall_power),
        (16.0 * 14.0 * two(10 + 990 + 10), 0.0)
    );
}

/// Two layers gain and lose `2^1024`, the first from one wall and the last from the
/// other.
#[test]
fn powers_of_walls_in_different_layers_cancel() {
    let two = |power: i32| 2.0_f64.powi(power);
    let belt = walls([0.0, 1.0], [0.0, 1.0]);
    let layout = Layout::new([3, 4], [3.0, 4.0], [belt, Ends::Periodic]).unwrap();
    let velocity = reference::faces(&layout, |a, [x, _]| [0.0, [0.75, 1.0, 1.25][x]][a]);
    // Four faces in each layer, each with a jump of a quarter over half a cell.
    let rates = energy_rates(&velocity.close(), two(1023));
    assert_eq!(
        (rates.dissipation, rates.wall_power),
        (1.5 * two(1023), 0.0)
    );
}

/// Bits recorded from the kernel. Another order of the components rounds
/// differently here.
#[test]
fn the_enstrophy_adds_whole_rows_in_order() {
    let ends = [
        Ends::Periodic,
        walls([0.3, 0.0, -0.7], [1.1, 0.0, 0.2]),
        walls([-0.4, 0.9, 0.0], [0.0; 3]),
    ];
    let layout = Layout::new([4, 5, 6], [1.0, 0.7, 1.9], ends).unwrap();
    let enstrophy = enstrophy(&rough(&layout, &mut noise(3)));
    assert_eq!(enstrophy.to_bits(), 0x4057_6360_bb61_9c7b);
}

/// The volume over the square of the shortest spacing overflows in this grid.
#[test]
fn fluid_at_rest_turns_nowhere_in_a_grid_of_any_shape() {
    let lengths = [4e130, 5e-147, 4e98];
    let layout = Layout::new([4, 5, 4], lengths, [Ends::Periodic; 3]).unwrap();
    let still = zeros(&layout).close();
    assert_eq!(enstrophy(&still), 0.0);
    assert_eq!(energy_rates(&still, 1.0).dissipation, 0.0);
}

#[test]
fn wall_shear_uses_the_prescribed_speed_even_when_a_ghost_overflows() {
    use navier_core::staggered::{Boundary, scaled_wall_shear_rate};
    let mixed = Ends::Mixed {
        lower: Boundary::FreeSlip,
        upper: Boundary::NoSlip([f64::MAX, 0.0]),
    };
    let layout = Layout::new([4; 2], [4.0, 16.0], [Ends::Periodic, mixed]).unwrap();
    let velocity = Faces::zeros(&layout).unwrap().close();
    assert_eq!(
        wall_shear_rate(&velocity, 1, Wall::Upper),
        Some([0.5 * f64::MAX, 0.0])
    );
    assert_eq!(
        scaled_wall_shear_rate(&velocity, 1, Wall::Upper, 2.0),
        Some([f64::MAX, 0.0])
    );
    assert_eq!(
        scaled_wall_shear_rate(&velocity, 1, Wall::Lower, f64::MAX),
        Some([0.0; 2])
    );
    assert_eq!(scaled_wall_shear_rate(&velocity, 0, Wall::Upper, 1.0), None);
    assert_eq!(scaled_wall_shear_rate(&velocity, 2, Wall::Upper, 1.0), None);
}

#[test]
fn wall_shear_cancels_before_taking_the_mean() {
    let still = Ends::Walls {
        lower: [0.0; 2],
        upper: [0.0; 2],
    };
    let layout = Layout::new([4; 2], [4.0; 2], [Ends::Periodic, still]).unwrap();
    let velocity = Faces::sample(&layout, |axis, [x, _]| {
        if axis == 0 {
            [f64::MAX, 1.0, -f64::MAX, 0.0][x as usize]
        } else {
            0.0
        }
    })
    .unwrap()
    .close();
    assert_eq!(
        wall_shear_rate(&velocity, 1, Wall::Lower),
        Some([-0.5, 0.0])
    );
}

#[test]
fn wall_shear_rounds_once_after_applying_the_viscosity() {
    use navier_core::staggered::scaled_wall_shear_rate;
    let still = Ends::Walls {
        lower: [0.0; 2],
        upper: [0.0; 2],
    };
    let layout = Layout::new([3; 2], [3.0; 2], [Ends::Periodic, still]).unwrap();
    let velocity = Faces::sample(
        &layout,
        |axis, [x, _]| {
            if axis == 0 && x == 1.0 { -1.0 } else { 0.0 }
        },
    )
    .unwrap()
    .close();
    let rate = wall_shear_rate(&velocity, 1, Wall::Lower).unwrap()[0];
    let stress = scaled_wall_shear_rate(&velocity, 1, Wall::Lower, 5.0).unwrap()[0];
    assert_eq!(rate, 2.0 / 3.0);
    assert_eq!(stress, 10.0 / 3.0);
    assert_ne!(stress, rate * 5.0);
}
