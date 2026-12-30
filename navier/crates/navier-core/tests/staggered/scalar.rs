use navier_core::staggered::{
    Scalar, ScalarError, Side, Wall, add_buoyancy, add_transport, sourced_transport, wall_flux,
    wall_gradient,
};

use super::*;

const KAPPA: f64 = 0.23;

/// A scalar with walls of either kind, and the cells that it was set from.
fn random<const D: usize>(
    layout: &Layout<D>,
    noise: &mut impl FnMut() -> f64,
) -> (Scalar<D>, Cells<D>) {
    let mut scalar = Scalar::zeros(layout, |_, _| {
        let (kind, value) = (noise(), noise());
        if kind < 0.4 {
            Side::Held(value)
        } else {
            Side::Insulated
        }
    })
    .unwrap();
    let cells = cells(layout, noise);
    scalar.set(&cells).unwrap();
    (scalar, cells)
}

/// What passes into a cell through its lower or upper face, per area: by the flow
/// and by diffusion.
fn passes<const D: usize>(
    velocity: &Velocity<D>,
    (scalar, cells): &(Scalar<D>, Cells<D>),
    (axis, cell, up): (usize, [usize; D], bool),
) -> [Sum; 2] {
    let layout = scalar.layout();
    let (h, c) = (layout.spacing()[axis], cells.get(cell).unwrap());
    let mut sums = [Sum::default(); 2];
    if let Some(next) = step(layout, cell, axis, up) {
        let next = cells.get(next).unwrap();
        let u = reference::through(velocity.faces(), axis, cell, up);
        let into = if up { -u } else { u };
        sums[0].add(into * 0.5 * (c + next), u.abs() * (c.abs() + next.abs()));
        sums[1].add(KAPPA * (next - c) / h, KAPPA * (next.abs() + c.abs()) / h);
    } else {
        let wall = if up { Wall::Upper } else { Wall::Lower };
        if let Side::Held(held) = scalar.side(axis, wall).unwrap() {
            let size = 2.0 * KAPPA * (held.abs() + c.abs()) / h;
            sums[1].add(2.0 * KAPPA * (held - c) / h, 2.0 * size);
        }
    }
    sums
}

pub fn matches_plain_loops<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let mut noise = noise(seed);
    let velocity = rough(&layout, &mut noise);
    let both = random(&layout, &mut noise);
    let (scalar, values) = &both;

    let before = cells(&layout, &mut noise);
    let mut after = before.clone();
    add_transport(&velocity, scalar, KAPPA, &mut after).unwrap();
    for cell in indices(&layout) {
        let mut sum = Sum::default();
        let old = before.get(cell).unwrap();
        sum.add(old, old.abs());
        for axis in 0..D {
            for up in [false, true] {
                for part in passes(&velocity, &both, (axis, cell, up)) {
                    sum.absorb(part.times(1.0 / layout.spacing()[axis]));
                }
            }
        }
        assert!(sum.agrees(after.get(cell).unwrap()), "{cell:?}");
    }

    let per_unit = from_fn(|a| if a == 0 { 0.0 } else { noise() });
    let mut before = zeros(&layout);
    scribble(&mut before, &mut noise);
    let mut after = before.clone();
    let neutral = noise();
    add_buoyancy(scalar, per_unit, neutral, &mut after).unwrap();
    for (a, index) in (0..D).flat_map(|a| indices(&layout).map(move |index| (a, index))) {
        let [old, new] = [&before, &after].map(|faces| faces.get(a, index).unwrap());
        let Some(below) = step(&layout, index, a, false) else {
            // A face in a wall.
            assert_eq!(new, old);
            continue;
        };
        let mut sum = Sum::default();
        sum.add(old, old.abs());
        for cell in [below, index] {
            for part in [values.get(cell).unwrap(), -neutral] {
                let part = 0.5 * per_unit[a] * part;
                sum.add(part, part.abs());
            }
        }
        assert!(sum.agrees(new), "{a} at {index:?}");
    }

    let n = layout.cells();
    for axis in 0..D {
        for (wall, beside) in [(Wall::Lower, 0), (Wall::Upper, n[axis] - 1)] {
            let found = wall_gradient(scalar, axis, wall);
            if !walled(&layout, axis) {
                assert_eq!((found, scalar.side(axis, wall)), (None, None));
                continue;
            }
            let mut sum = Sum::default();
            let up = wall == Wall::Upper;
            for cell in indices(&layout).filter(|cell| cell[axis] == beside) {
                sum.absorb(passes(&velocity, &both, (axis, cell, up))[1]);
            }
            let area = (0..D)
                .filter(|&b| b != axis)
                .map(|b| n[b])
                .product::<usize>();
            let mean = sum.times(1.0 / (KAPPA * area as f64));
            assert!(mean.agrees(found.unwrap()), "{axis} {wall:?}");
        }
    }
    assert_eq!(wall_gradient(scalar, D, Wall::Lower), None);
}

/// All that changes the sum over the cells is what the walls pass in, and all that a
/// flow changes the sum of the squares by comes from its divergence.
pub fn keeps_its_sums<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let mut noise = noise(seed);
    let velocity = rough(&layout, &mut noise);
    let (scalar, values) = random(&layout, &mut noise);
    let sum = |values: &[f64], sizes: &[f64]| {
        let mut sum = Sum::default();
        for (value, size) in values.iter().zip(sizes) {
            sum.add(*value, *size);
        }
        sum
    };
    // More than any one flux over the spacing, for the rounding.
    let inverse = layout.spacing().map(|h| 1.0 / h);
    let flow = inverse.iter().sum::<f64>() * 4.0;
    let spread = KAPPA * inverse.iter().map(|g| 8.0 * g * g).sum::<f64>();
    let sizes = vec![4.0 * D as f64 * (flow + spread); values.values().len()];

    let mut rate = cells(&layout, || 0.0);
    add_transport(&velocity, &scalar, KAPPA, &mut rate).unwrap();
    let mut passed = 0.0;
    for (axis, g) in inverse.into_iter().enumerate() {
        for wall in [Wall::Lower, Wall::Upper] {
            let faces = values.values().len() / layout.cells()[axis];
            let gradient = wall_gradient(&scalar, axis, wall).unwrap_or(0.0);
            passed += KAPPA * g * faces as f64 * gradient;
        }
    }
    assert!(sum(rate.values(), &sizes).agrees(passed));

    let mut rate = cells(&layout, || 0.0);
    add_transport(&velocity, &scalar, 0.0, &mut rate).unwrap();
    let mut spreads = cells(&layout, || 0.0);
    divergence(&velocity, &mut spreads).unwrap();
    let work = rate
        .values()
        .iter()
        .zip(values.values())
        .map(|(r, c)| r * c);
    let made = spreads.values().iter().zip(values.values());
    let made: f64 = made.map(|(div, c)| -0.5 * div * c * c).sum();
    assert!(sum(&work.collect::<Vec<_>>(), &sizes).agrees(made));
}

/// Conduction between two held walls has a straight profile, which the walls meet half
/// a cell from the first centre.
#[test]
fn a_straight_profile_between_held_walls_stays() {
    let ends = [Ends::Periodic, walls([0.0; 2], [0.0; 2])];
    let layout = Layout::new([4, 8], [1.0, 2.0], ends).unwrap();
    let held = |_, wall| Side::Held(if wall == Wall::Lower { 3.0 } else { -1.0 });
    let mut scalar = Scalar::zeros(&layout, held).unwrap();
    let mut profile = Cells::zeros(&layout).unwrap();
    for (cell, value) in indices(&layout).zip(profile.values_mut()) {
        *value = 3.0 - 2.0 * layout.cell_position(cell)[1];
    }
    scalar.set(&profile).unwrap();
    let still = zeros(&layout).close();
    let mut rate = Cells::zeros(&layout).unwrap();
    add_transport(&still, &scalar, 1.0, &mut rate).unwrap();
    assert!(rate.values().iter().all(|rate| *rate == 0.0));
    assert_eq!(wall_gradient(&scalar, 1, Wall::Lower), Some(2.0));
    assert_eq!(wall_gradient(&scalar, 1, Wall::Upper), Some(-2.0));
}

#[test]
fn a_scalar_asks_each_wall_once_and_refuses_bad_values_and_other_layouts() {
    let wall = walls([0.0; 3], [0.0; 3]);
    let ends = [wall, Ends::Periodic, wall];
    let layout = Layout::new([3, 4, 5], [1.0; 3], ends).unwrap();
    let mut asked = Vec::new();
    let mut scalar = Scalar::zeros(&layout, |axis, wall| {
        asked.push((axis, wall));
        Side::Insulated
    })
    .unwrap();
    let all = [0, 2].map(|axis| [Wall::Lower, Wall::Upper].map(|wall| (axis, wall)));
    assert_eq!(asked, all.as_flattened());
    assert_eq!(scalar.side(0, Wall::Upper), Some(Side::Insulated));
    assert_eq!(
        (scalar.side(1, Wall::Lower), scalar.side(3, Wall::Lower)),
        (None, None)
    );

    for value in [f64::NAN, f64::INFINITY] {
        let refused = Scalar::zeros(&layout, |axis, _| {
            if axis == 2 {
                Side::Held(value)
            } else {
                Side::Insulated
            }
        });
        assert!(matches!(refused, Err(ScalarError::Held { axis: 2, .. })));
    }

    let other = Layout::new([3, 4, 5], [1.0, 1.0, 2.0], ends).unwrap();
    let foreign = Scalar::zeros(&other, |_, _| Side::Insulated).unwrap();
    let (own, mut out) = (zeros(&layout).close(), Cells::zeros(&layout).unwrap());
    let mismatch = Err(LayoutMismatch);
    assert_eq!(scalar.set(&Cells::zeros(&other).unwrap()), mismatch);
    assert_eq!(add_transport(&own, &foreign, 1.0, &mut out), mismatch);
    let mut elsewhere = Cells::zeros(&other).unwrap();
    assert_eq!(add_transport(&own, &scalar, 1.0, &mut elsewhere), mismatch);
    assert_eq!(
        add_buoyancy(&foreign, [1.0; 3], 0.0, &mut zeros(&layout)),
        mismatch
    );

    for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        let refused = Scalar::zeros(&layout, |axis, _| {
            if axis == 0 {
                Side::Flux(bad)
            } else {
                Side::Insulated
            }
        });
        assert!(matches!(refused, Err(ScalarError::Flux { axis: 0, .. })));
    }
}

/// Steady 1D conduction between a prescribed-flux lower wall and a held upper wall
/// has exact linear profile `T(y) = T_top + (q / kappa) * (H - y)`, which stays
/// stationary to rounding and reports `wall_flux == q` on the lower wall and `-q` on the upper.
#[test]
fn side_flux_steady_conduction_conservation_and_multi_slab_equivalence() {
    let kappa = 0.25;
    let q = 1.5;
    let height = 2.0;
    let t_top = -1.0;
    let ends = [Ends::Periodic, walls([0.0; 2], [0.0; 2])];
    let layout = Layout::new([5, 8], [1.0, height], ends).unwrap();
    let sides = |_, wall| match wall {
        Wall::Lower => Side::Flux(q),
        Wall::Upper => Side::Held(t_top),
    };
    let mut scalar = Scalar::zeros(&layout, sides).unwrap();
    let mut profile = Cells::zeros(&layout).unwrap();
    for (cell, value) in indices(&layout).zip(profile.values_mut()) {
        let y = layout.cell_position(cell)[1];
        *value = t_top + (q / kappa) * (height - y);
    }
    scalar.set(&profile).unwrap();

    let still = zeros(&layout).close();
    let mut rate = Cells::zeros(&layout).unwrap();
    add_transport(&still, &scalar, kappa, &mut rate).unwrap();
    for &r in rate.values() {
        assert!(r.abs() < 1e-13, "expected stationary profile, got rate {r}");
    }
    assert_eq!(wall_gradient(&scalar, 1, Wall::Lower), None);
    assert_eq!(wall_flux(&scalar, kappa, 1, Wall::Lower), Some(q));
    assert_eq!(wall_flux(&scalar, 0.0, 1, Wall::Lower), Some(q));
    assert!((wall_flux(&scalar, kappa, 1, Wall::Upper).unwrap() + q).abs() < 1e-13);

    // 3D mixed Held / Insulated / Flux walls: integral conservation holds for kappa > 0
    // and kappa == 0 (even with a 1e12 scalar offset), and multi-slab `Cells::parts_mut`
    // matches single-call `add_transport` bit-for-bit.
    let w3 = walls([0.0; 3], [0.0; 3]);
    let layout3 = Layout::new([5, 4, 6], [1.5, 2.0, 1.2], [w3, w3, w3]).unwrap();
    let sides3 = |axis, wall| match (axis, wall) {
        (0, Wall::Lower) => Side::Flux(2.5),
        (0, Wall::Upper) => Side::Flux(-1.25),
        (1, Wall::Lower) => Side::Held(1.0),
        (1, Wall::Upper) => Side::Insulated,
        (2, Wall::Lower) => Side::Flux(0.75),
        (2, Wall::Upper) => Side::Flux(-0.5),
        _ => unreachable!(),
    };
    let mut rng = noise(77);
    let velocity = rough(&layout3, &mut rng);
    let mut c_field = cells(&layout3, &mut rng);
    for v in c_field.values_mut() {
        *v += 1e12;
    }
    let mut scalar3 = Scalar::zeros(&layout3, sides3).unwrap();
    scalar3.set(&c_field).unwrap();

    for diff in [0.0, 0.3] {
        let mut whole = Cells::zeros(&layout3).unwrap();
        add_transport(&velocity, &scalar3, diff, &mut whole).unwrap();

        let mut expected_integral = 0.0;
        let volume = layout3.cell_volume();
        for axis in 0..3 {
            let faces = c_field.values().len() / layout3.cells()[axis];
            let area = faces as f64 * (volume / layout3.spacing()[axis]);
            for wall in [Wall::Lower, Wall::Upper] {
                expected_integral += area * wall_flux(&scalar3, diff, axis, wall).unwrap();
            }
        }
        let actual_integral: f64 = whole.values().iter().sum::<f64>() * volume;
        let flow_scale = velocity
            .faces()
            .rows()
            .flat_map(|(_, row)| row.iter().copied())
            .fold(0.0_f64, |m, u| m.max(u.abs()));
        let c_scale = c_field
            .values()
            .iter()
            .copied()
            .fold(0.0_f64, |m, c| m.max(c.abs()));
        let rough_tol = 1e-10 * (flow_scale * c_scale + expected_integral.abs() + 1.0);
        assert!(
            (actual_integral - expected_integral).abs() <= rough_tol,
            "rough velocity diff={diff}: got {actual_integral}, expected {expected_integral}"
        );

        // Exact conservation with zero velocity (and at 1e12 offset with kappa == 0).
        let still3 = zeros(&layout3).close();
        let mut still_rate = Cells::zeros(&layout3).unwrap();
        add_transport(&still3, &scalar3, diff, &mut still_rate).unwrap();
        let still_integral: f64 = still_rate.values().iter().sum::<f64>() * volume;
        let tol = if diff == 0.0 {
            1e-12
        } else {
            1e-6 * still_integral.abs().max(1.0)
        };
        assert!(
            (still_integral - expected_integral).abs() <= tol,
            "diff={diff}: got {still_integral}, expected {expected_integral}"
        );

        // Multi-slab `parts_mut(2)` must match `whole` bit-for-bit.
        let mut split = Cells::zeros(&layout3).unwrap();
        for part in split.parts_mut(2) {
            add_transport(&velocity, &scalar3, diff, part).unwrap();
        }
        assert!(
            whole
                .values()
                .iter()
                .map(|x| x.to_bits())
                .eq(split.values().iter().map(|x| x.to_bits()))
        );
    }
}

#[test]
fn sourced_transport_refuses_other_layouts_before_clearing_output() {
    let grid = Layout::new([4; 2], [4.0; 2], [Ends::Periodic; 2]).unwrap();
    let other = Layout::new([4; 2], [4.0, 2.0], [Ends::Periodic; 2]).unwrap();
    let u = zeros(&grid).close();
    let scalar = Scalar::zeros(&grid, |_, _| Side::Insulated).unwrap();
    let source = Cells::zeros(&other).unwrap();
    let mut out = Cells::sample(&grid, |_| 41.0).unwrap();
    assert_eq!(
        sourced_transport(&u, &scalar, 0.0, &source, &mut out),
        Err(LayoutMismatch)
    );
    assert!(out.values().iter().all(|&x| x == 41.0));
}

#[test]
fn three_incident_fluxes_cancel_a_source_before_overflow() {
    let wall = walls([0.0; 3], [0.0; 3]);
    let grid = Layout::new([4; 3], [4.0; 3], [wall; 3]).unwrap();
    let u = zeros(&grid).close();
    let scalar = Scalar::zeros(&grid, |a, _| {
        Side::Flux(if a == 2 { -f64::MAX } else { f64::MAX })
    })
    .unwrap();
    let source = Cells::sample(&grid, |_| -f64::MAX).unwrap();
    let mut rate = Cells::zeros(&grid).unwrap();
    sourced_transport(&u, &scalar, 0.0, &source, &mut rate).unwrap();
    for i in [0, 3] {
        for j in [0, 3] {
            for k in [0, 3] {
                assert_eq!(rate.get([i, j, k]), Some(0.0));
            }
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]
    #[test]
    fn sourced_slabs_count_each_cell_and_each_incident_wall_once(
        dims in [3usize..8, 3usize..6, 3usize..8],
        q in prop::array::uniform6(-4096_i32..4096),
        thickness in 1usize..6,
    ) {
        let wall = walls([0.0; 3], [0.0; 3]);
        let widths = [0.5, 1.0, 4.0];
        let lengths = from_fn(|a| dims[a] as f64 * widths[a]);
        let grid = Layout::new(dims, lengths, [wall; 3]).unwrap();
        let u = zeros(&grid).close();
        let scalar = Scalar::zeros(&grid, |a, wall| {
            Side::Flux(f64::from(q[2 * a + usize::from(wall == Wall::Upper)]))
        }).unwrap();
        let mut source = Cells::zeros(&grid).unwrap();
        let mut calls = 0;
        source.resample(|[x, y, z]| {
            calls += 1;
            x + y + z + f64::from(calls)
        });
        prop_assert_eq!(calls as usize, source.values().len());
        let mut rate = Cells::sample(&grid, |_| f64::NAN).unwrap();
        for slab in rate.parts_mut(thickness) {
            sourced_transport(&u, &scalar, 0.0, &source, slab).unwrap();
        }
        for (i, p) in indices(&grid).enumerate() {
            let [x, y, z] = grid.cell_position(p);
            let mut expected = x + y + z + (i+1) as f64;
            for a in 0..3 {
                if p[a] == 0 {
                    expected += f64::from(q[2*a]) / widths[a];
                } else if p[a] + 1 == dims[a] {
                    expected += f64::from(q[2*a+1]) / widths[a];
                }
            }
            prop_assert_eq!(rate.get(p), Some(expected));
        }
    }
}

#[test]
fn opposing_directional_transport_leaves_a_weak_source_intact() {
    let grid = Layout::new([4; 2], [4.0; 2], [Ends::Periodic; 2]).unwrap();
    let u = Faces::sample(&grid, |_, _| 1.0).unwrap().close();
    let mut scalar = Scalar::zeros(&grid, |_, _| Side::Insulated).unwrap();
    let wave = Cells::sample(&grid, |[x, y]| {
        if (x - y).rem_euclid(4.0) == 1.0 {
            2.0_f64.powi(60)
        } else {
            0.0
        }
    })
    .unwrap();
    scalar.set(&wave).unwrap();
    let source = Cells::sample(&grid, |_| 1.0).unwrap();
    let mut out = Cells::zeros(&grid).unwrap();
    sourced_transport(&u, &scalar, 0.0, &source, &mut out).unwrap();
    assert!(out.values().iter().all(|&x| x == 1.0));
}

#[test]
fn a_zero_source_changes_where_three_wall_rates_round() {
    let wall = walls([0.0; 3], [0.0; 3]);
    let grid = Layout::new([3; 3], [3.0; 3], [wall; 3]).unwrap();
    let u = zeros(&grid).close();
    let zero = Cells::zeros(&grid).unwrap();
    let big = 2.0_f64.powi(54);
    for (q, sequential) in [([big, 1.0, -big], 0.0), ([big, -big, 1.0], 1.0)] {
        let scalar = Scalar::zeros(&grid, |a, _| Side::Flux(q[a])).unwrap();
        let mut rate = zero.clone();
        add_transport(&u, &scalar, 0.0, &mut rate).unwrap();
        assert_eq!(rate.get([0; 3]), Some(sequential));
        sourced_transport(&u, &scalar, 0.0, &zero, &mut rate).unwrap();
        assert_eq!(rate.get([0; 3]), Some(1.0));
    }
}

#[test]
fn an_overflowing_wall_product_cannot_cancel_against_the_source() {
    let wall = walls([0.0; 2], [0.0; 2]);
    let grid = Layout::new([3; 2], [3.0, 1.5], [wall; 2]).unwrap();
    let u = zeros(&grid).close();
    let scalar = Scalar::zeros(&grid, |a, w| match (a, w) {
        (1, Wall::Upper) => Side::Flux(f64::MAX),
        _ => Side::Flux(-0.0),
    })
    .unwrap();
    let source = Cells::sample(&grid, |_| -f64::MAX).unwrap();
    let mut rate = Cells::zeros(&grid).unwrap();
    sourced_transport(&u, &scalar, 0.0, &source, &mut rate).unwrap();
    for x in 0..3 {
        assert_eq!(rate.get([x, 0]), Some(-f64::MAX));
        assert_eq!(rate.get([x, 1]), Some(-f64::MAX));
        assert_eq!(rate.get([x, 2]), Some(f64::INFINITY));
    }
}

// Leave room for all four terms and both neighboring rounding candidates.
fn signed_rate() -> impl Strategy<Value = f64> {
    (0..=2.0_f64.powi(1018).to_bits(), any::<bool>())
        .prop_map(|(bits, neg)| f64::from_bits(bits | (u64::from(neg) << 63)))
}

proptest! {
    #[test]
    fn a_sourced_cell_rounds_once_after_selecting_its_incident_fluxes(
        q in prop::array::uniform6(signed_rate()), heat in signed_rate(),
        i in [0_usize..3, 0..4, 0..5], layers in 1usize..5,
    ) {
        use num_rational::BigRational;

        let shape = [3, 4, 5];
        let wall = walls([0.0; 3], [0.0; 3]);
        let grid = Layout::new(shape, [2.1, 6.0, 4.5], [wall; 3]).unwrap();
        let u = zeros(&grid).close();
        let scalar = Scalar::zeros(&grid, |a, w| Side::Flux(q[2*a + usize::from(w == Wall::Upper)]))
            .unwrap();
        let source = Cells::sample(&grid, |_| heat).unwrap();
        let mut rate = Cells::sample(&grid, |_| f64::NAN).unwrap();
        for part in rate.parts_mut(layers) {
            sourced_transport(&u, &scalar, 0.0, &source, part).unwrap();
        }
        let exact = |x| BigRational::from_float(x).unwrap();
        let mut target = exact(heat);
        for (a, h) in grid.spacing().into_iter().enumerate() {
            if i[a] == 0 || i[a] == shape[a] - 1 {
                let flux = q[2*a + usize::from(i[a] != 0)];
                target += exact(flux * (1.0 / h));
            }
        }
        let result = rate.get(i).unwrap();
        let error = |x| (exact(x) - &target).pow(2);
        for other in [result.next_down(), result.next_up()] {
            prop_assert!(error(result) < error(other)
                || (error(result) == error(other) && result.to_bits() & 1 == 0));
        }
    }
}

#[test]
fn held_gradients_round_each_row_before_the_plane() {
    let wall = walls([0.0; 3], [0.0; 3]);
    let layout = Layout::new([3; 3], [3.0; 3], [wall; 3]).unwrap();
    let mut c = Cells::zeros(&layout).unwrap();
    let huge = 2.0_f64.powi(54);
    for (i, value) in indices(&layout).zip(c.values_mut()) {
        *value = match i {
            [0, 0, 0] => -huge,
            [0, 1, 0] => huge,
            [0, 1, 1] | [1, 0, 0] => -1.0,
            _ => -0.0,
        };
    }
    let mut scalar = Scalar::zeros(&layout, |_, _| Side::Held(-0.0)).unwrap();
    scalar.set(&c).unwrap();
    // At x = 0 the unit gap rounds away beside -huge. At z = 0
    // each row contributes one cell, after the large terms cancel.
    let gradient = |a| wall_gradient(&scalar, a, Wall::Lower).unwrap();
    assert_eq!(gradient(0).to_bits(), 0.0_f64.to_bits());
    assert_eq!(gradient(2), 2.0 / 9.0);
}

proptest! {
    #[test]
    fn held_gradient_visits_each_selected_face_in_row_order(
        words in vec(signed_rate(), 60), held in signed_rate(),
        axis in 0usize..3, upper in any::<bool>(),
    ) {
        let shape = [3, 4, 5];
        let wall = walls([0.0; 3], [0.0; 3]);
        let grid = Layout::new(shape, [1.9, 3.2, 2.7], [wall; 3]).unwrap();
        let mut cells = Cells::zeros(&grid).unwrap();
        cells.values_mut().copy_from_slice(&words);
        let side = if upper { Wall::Upper } else { Wall::Lower };
        let mut scalar = Scalar::zeros(&grid, |a, w| {
            if a == axis && w == side { Side::Held(held) } else { Side::Insulated }
        }).unwrap();
        scalar.set(&cells).unwrap();

        let plane = if upper { shape[axis] - 1 } else { 0 };
        let gaps: Vec<_> = indices(&grid)
            .filter(|i| i[axis] == plane)
            .map(|i| held - cells.get(i).unwrap())
            .collect();
        let width = if axis == 2 { 1 } else { shape[2] };
        let sum = gaps.chunks_exact(width).fold(0.0, |s, row| s + row.iter().sum::<f64>());
        let expected = 2.0 * (1.0 / grid.spacing()[axis]) * (sum / gaps.len() as f64);
        let actual = wall_gradient(&scalar, axis, side).unwrap();
        prop_assert_eq!(actual.to_bits(), expected.to_bits());
    }
}
