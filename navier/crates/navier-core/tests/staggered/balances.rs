//! Finite-grid identities use exactly representable dyadics. Grouped
//! work also exercises the entire finite exponent range.

use super::*;
use navier_core::staggered::{
    ExactSum, Scalar, Side, add_buoyancy, add_buoyancy_work_in, add_transport,
};

fn layout(n: [usize; 3], walls: [u8; 3]) -> Layout<3> {
    let ends = from_fn(|b| {
        let moving = Boundary::NoSlip(from_fn(|a| if a == b { 0.0 } else { 3.0 }));
        let free = Boundary::FreeSlip;
        match walls[b] {
            0 => Ends::Periodic,
            code => Ends::Mixed {
                lower: if code & 1 == 0 { moving } else { free },
                upper: if code & 2 == 0 { moving } else { free },
            },
        }
    });
    let lengths = from_fn(|a| n[a] as f64 * [0.5, 2.0, 1.0][a]);
    Layout::new(n, lengths, ends).unwrap()
}

fn sample(seed: u64) -> impl FnMut() -> f64 {
    let mut generate = noise(seed);
    move || (generate() * 16.0).trunc()
}

fn advection(grid: &Layout<3>, seed: u64) {
    let mut draw = sample(seed);
    let velocity = rough(grid, &mut draw);
    let [x, y] = from_fn(|_| cells(grid, &mut draw));
    let mut div = Cells::zeros(grid).unwrap();
    divergence(&velocity, &mut div).unwrap();
    let transport = |input| {
        let mut scalar = Scalar::zeros(grid, |_, _| Side::Held(27.0)).unwrap();
        scalar.set(input).unwrap();
        let mut out = Cells::zeros(grid).unwrap();
        add_transport(&velocity, &scalar, 0.0, &mut out).unwrap();
        out
    };
    let [cx, cy] = [transport(&x), transport(&y)];
    assert_eq!(cx.values().iter().sum::<f64>(), 0.0);
    let mut defect = 0.0;
    let mut pressure = 0.0;
    for i in 0..x.values().len() {
        let (p, q, d) = (x.values()[i], y.values()[i], div.values()[i]);
        defect += p * cy.values()[i] + q * cx.values()[i] + p * q * d;
        pressure += p * d;
    }
    assert_eq!(defect, 0.0);

    let mut force = zeros(grid);
    subtract_gradient(&x, &mut force).unwrap();
    assert_eq!(work(&force, &velocity, 1.0).unwrap(), pressure);
    add_convection(&velocity, &mut force).unwrap();
    let mut expected = pressure;
    for (axis, index) in places(grid) {
        let u = velocity.faces().get(axis, index).unwrap();
        let below = step(grid, index, axis, false).unwrap();
        let around = div.get(index).unwrap() + div.get(below).unwrap();
        expected -= 0.25 * u * u * around;
    }
    assert_eq!(work(&force, &velocity, 1.0).unwrap(), expected);
}

#[test]
fn moving_and_free_slip_seams_preserve_the_skew_defect() {
    advection(&layout([3, 4, 5], [0, 1, 3]), 987654);
}

proptest! {
    #[test]
    fn scalar_and_momentum_work_account_for_every_divergence(
        n in [3_usize..8, 3..8, 3..8], walls in [0_u8..5, 0..5, 0..5], seed: u64
    ) {
        advection(&layout(n, walls), seed);
    }
}

#[test]
fn divergence_uses_axis_order_and_starts_at_positive_zero() {
    let grid = Layout::new([3; 3], [3.0; 3], [Ends::Periodic; 3]).unwrap();
    let mut out = cells(&grid, || f64::NAN);
    let large = 2.0_f64.powi(53);
    for (jumps, want) in [
        ([large, 1.0, -large], 0.0_f64),
        ([large, -large, 1.0], 1.0),
        ([-0.0; 3], 0.0),
        // All three products and the real sum are finite, the partial sum overflows.
        ([f64::MAX, f64::MAX, -f64::MAX], f64::INFINITY),
    ] {
        let u = reference::faces(&grid, |a, i| if i[a] == 1 { jumps[a] } else { 0.0 }).close();
        divergence(&u, &mut out).unwrap();
        assert_eq!(out.get([0; 3]).unwrap().to_bits(), want.to_bits());
    }
}

#[test]
fn divergence_rounds_the_jump_then_the_product_before_adding() {
    let h = 1.0 + 2.0_f64.powi(-27);
    let grid = Layout::new([4, 4], [16.0, 4.0 * h], [Ends::Periodic; 2]).unwrap();
    let u = reference::faces(&grid, |a, i| match a {
        0 => [4.0, 0.0, -f64::MAX, f64::MAX][i[0]],
        _ => [0.0, h, 0.0, 0.0][i[1]],
    })
    .close();
    let mut out = cells(&grid, || f64::NAN);
    divergence(&u, &mut out).unwrap();
    assert_ne!((1.0 / h).mul_add(h, -1.0), 0.0);
    assert_eq!(out.get([0, 0]).unwrap().to_bits(), 0);
    assert_eq!(out.get([2, 0]).unwrap(), f64::INFINITY);
}

fn divergence_words<const D: usize>((grid, seed): (Layout<D>, u64), scale: f64, layers: usize) {
    let mut draw = noise(seed);
    let u = rough(&grid, &mut || scale * draw());
    let mut out = cells(&grid, || f64::NAN);
    for part in out.parts_mut(layers) {
        divergence(&u, part).unwrap();
    }
    for i in indices(&grid) {
        let mut want = 0.0;
        for (a, h) in grid.spacing().into_iter().enumerate() {
            let lo = reference::through(u.faces(), a, i, false);
            let hi = reference::through(u.faces(), a, i, true);
            want += (1.0 / h) * (hi - lo);
        }
        let value = out.get(i).unwrap();
        if want.is_nan() {
            assert!(value.is_nan(), "at {i:?}");
        } else {
            assert_eq!(value.to_bits(), want.to_bits(), "at {i:?}");
        }
    }
}

proptest! {
    #[test]
    fn divergence_parts_use_each_incident_face_once(
        plane in case([3..8, 3..18]),
        space in case([3..8, 3..7, 3..12]),
        power in 0_u64..=2046,
        layers in 1_usize..9,
    ) {
        let scale = f64::from_bits(power << 52 | 1);
        divergence_words(plane, scale, layers);
        divergence_words(space, scale, layers);
    }
}

#[test]
fn pressure_wrap_rounds_before_subtraction_and_leaves_the_wall_for_closure() {
    let h = 1.0 + 2.0_f64.powi(-27);
    let wall = Ends::Mixed {
        lower: Boundary::FreeSlip,
        upper: Boundary::FreeSlip,
    };
    let grid = Layout::new([4, 3], [2.0, 3.0 * h], [wall, Ends::Periodic]).unwrap();
    let mut p = cells(&grid, || 0.0);
    p.values_mut()[..3].copy_from_slice(&[h, -h, 0.0]);
    let mut out = zeros(&grid);
    let stale = f64::from_bits(0x7ff8_0000_0000_002a);
    scribble(&mut out, &mut || 1.0);
    out.rows_mut().next().unwrap().1.fill(stale);
    subtract_gradient(&p, &mut out).unwrap();

    assert_ne!((-1.0 / h).mul_add(h, 1.0), 0.0);
    for (j, value) in [0.0_f64, 3.0, 0.0].into_iter().enumerate() {
        assert_eq!(out.get(1, [0, j]).unwrap().to_bits(), value.to_bits());
        assert_eq!(out.get(0, [0, j]).unwrap().to_bits(), stale.to_bits());
    }
    let closed = out.close();
    assert_eq!(closed.faces().get(0, [0, 0]).unwrap().to_bits(), 0);
}

#[test]
fn pressure_jump_overflows_before_scaling_and_zero_signs_follow_subtraction() {
    let grid = Layout::new([3, 4], [3.0, 16.0], [Ends::Periodic; 2]).unwrap();
    let mut p = cells(&grid, || 0.0);
    p.values_mut()[..4].copy_from_slice(&[f64::MAX, -f64::MAX, 0.0, -0.0]);
    let mut out = zeros(&grid);
    scribble(&mut out, &mut || -0.0);
    subtract_gradient(&p, &mut out).unwrap();

    // Scaling either term first would make the second answer finite.
    let expected = [-0.25 * f64::MAX, f64::INFINITY, -0.25 * f64::MAX, 0.0];
    for (j, value) in expected.into_iter().enumerate() {
        assert_eq!(out.get(1, [0, j]).unwrap().to_bits(), value.to_bits());
    }
    assert_eq!(out.get(1, [1, 0]).unwrap().to_bits(), (-0.0_f64).to_bits());
}

fn pressure_words<const D: usize>((grid, seed): (Layout<D>, u64), scale: f64) {
    let mut draw = noise(seed);
    let p = cells(&grid, || scale * draw());
    let mut before = zeros(&grid);
    scribble(&mut before, &mut || scale * draw());
    let mut out = before.clone();
    for part in out.parts_mut(2) {
        subtract_gradient(&p, part).unwrap();
    }
    for (a, h) in grid.spacing().into_iter().enumerate() {
        for i in indices(&grid) {
            let u = before.get(a, i).unwrap();
            let want = match step(&grid, i, a, false) {
                None => u,
                Some(j) => u - (1.0 / h) * (p.get(i).unwrap() - p.get(j).unwrap()),
            };
            assert_eq!(
                out.get(a, i).unwrap().to_bits(),
                want.to_bits(),
                "{a} at {i:?}"
            );
        }
    }
}

proptest! {
    #[test]
    fn pressure_parts_match_every_stored_face(
        plane in case([3..8, 3..18]),
        space in case([3..8, 3..7, 3..12]),
        power in 0_u64..=2046,
    ) {
        let scale = f64::from_bits(power << 52 | 1);
        pressure_words(plane, scale);
        pressure_words(space, scale);
    }
}

fn diffusion(grid: &Layout<3>, seed: u64, k: f64, sides: impl FnMut(usize, Wall) -> Side) {
    let mut draw = sample(seed);
    let velocity = rough(grid, &mut draw);
    let mut force = zeros(grid);
    add_viscosity(&velocity, k, &mut force).unwrap();
    let rates = energy_rates(&velocity, k);
    let direct = friction(velocity.faces(), k);
    assert_eq!(rates.wall_power, direct.wall_power.value);
    assert_eq!(rates.dissipation, direct.dissipation.value);
    assert_eq!(
        work(&force, &velocity, 1.0).unwrap(),
        rates.wall_power - rates.dissipation
    );

    let c = cells(grid, &mut draw);
    let mut scalar = Scalar::zeros(grid, sides).unwrap();
    scalar.set(&c).unwrap();
    let mut rate = Cells::zeros(grid).unwrap();
    add_transport(&velocity, &scalar, k, &mut rate).unwrap();
    let mut div = Cells::zeros(grid).unwrap();
    divergence(&velocity, &mut div).unwrap();

    let (mut inward, mut power, mut loss, mut defect) = (0.0, 0.0, 0.0, 0.0);
    for i in indices(grid) {
        let x = c.get(i).unwrap();
        defect -= 0.5 * x * x * div.get(i).unwrap();
        for (b, h) in grid.spacing().into_iter().enumerate() {
            for up in [false, true] {
                if let Some(j) = step(grid, i, b, up) {
                    // Charge each interior jump only once.
                    if up {
                        let jump = (c.get(j).unwrap() - x) / h;
                        loss += k * jump * jump;
                    }
                    continue;
                }
                let wall = if up { Wall::Upper } else { Wall::Lower };
                match scalar.side(b, wall).unwrap() {
                    Side::Insulated => {}
                    Side::Flux(q) => {
                        inward += q / h;
                        power += x * q / h;
                    }
                    Side::Held(w) => {
                        let q = 2.0 * k * (w - x) / h;
                        inward += q / h;
                        power += w * q / h;
                        loss += (w - x) * q / h;
                    }
                }
            }
        }
    }
    let dot: f64 = c
        .values()
        .iter()
        .zip(rate.values())
        .map(|(x, r)| x * r)
        .sum();
    assert_eq!(rate.values().iter().sum::<f64>(), inward);
    assert!(loss >= 0.0);
    assert_eq!(dot, power - loss + defect);
}

#[test]
fn corners_charge_each_wall_once_even_without_diffusion() {
    let grid = layout([4, 3, 5], [1, 2, 4]);
    for k in [0.0, 0.125] {
        diffusion(&grid, 12, k, |axis, wall| match (axis, wall) {
            (0, Wall::Lower) => Side::Flux(5.0),
            (1, Wall::Lower) => Side::Flux(-3.0),
            (2, Wall::Upper) => Side::Flux(2.0),
            (_, Wall::Upper) => Side::Held(-1.0),
            _ => Side::Insulated,
        });
    }
}

proptest! {
    #[test]
    fn free_slip_and_flux_separate_wall_power_from_dissipation(
        n in [3_usize..7, 3..7, 3..7], walls in [0_u8..5, 0..5, 0..5], seed: u64, k in 0..10_u32
    ) {
        let mut draw = sample(!seed);
        diffusion(&layout(n, walls), seed, f64::from(k) / 8.0, |_, _| {
            let q = draw();
            match (draw() as i32).rem_euclid(3) {
                0 => Side::Insulated,
                1 => Side::Held(q),
                _ => Side::Flux(q),
            }
        });
    }
}

fn exchange(grid: &Layout<3>, seed: u64) {
    let mut draw = sample(seed);
    let velocity = solenoidal(grid, &mut draw);
    let mut div = Cells::zeros(grid).unwrap();
    divergence(&velocity, &mut div).unwrap();
    assert!(div.values().iter().all(|d| *d == 0.0));
    let c = cells(grid, &mut draw);
    let mut scalar = Scalar::zeros(grid, |_, _| Side::Insulated).unwrap();
    scalar.set(&c).unwrap();
    let neutral = draw();
    let coefficients = [1.0, -2.0, 0.5];
    let vertical = from_fn(|a| {
        if walled(grid, a) {
            coefficients[a]
        } else {
            0.0
        }
    });
    let mut buoyancy = zeros(grid);
    add_buoyancy(&scalar, vertical, neutral, &mut buoyancy).unwrap();
    let mut rate = Cells::zeros(grid).unwrap();
    add_transport(&velocity, &scalar, 0.0, &mut rate).unwrap();
    let moment: f64 = indices(grid)
        .map(|i| {
            let z: f64 = (0..3)
                .map(|a| i[a] as f64 * grid.spacing()[a] * vertical[a])
                .sum();
            z * rate.get(i).unwrap()
        })
        .sum();
    assert_eq!(work(&buoyancy, &velocity, 1.0).unwrap(), moment);

    // A periodic acceleration can do work even when it is uniform.
    let mut applied = zeros(grid);
    add_buoyancy(&scalar, coefficients, neutral, &mut applied).unwrap();
    for (a, row) in applied.rows_mut() {
        if !walled(grid, a) {
            for u in row {
                *u += coefficients[a] * neutral;
            }
        }
    }
    let mut ledger = ExactSum::ZERO;
    for i in (0..grid.cells()[0]).rev() {
        let mut slab = ExactSum::ZERO;
        add_buoyancy_work_in(
            &scalar,
            &velocity,
            coefficients,
            neutral,
            4.0,
            i..i + 1,
            &mut slab,
        )
        .unwrap();
        let local: f64 = applied
            .rows_in(i..i + 1)
            .zip(velocity.faces().rows_in(i..i + 1))
            .flat_map(|((_, f), (_, u))| f.iter().zip(u))
            .map(|(f, u)| 4.0 * f * u)
            .sum();
        assert_eq!(slab.total(), local);
        ledger.merge(&slab);
    }
    assert_eq!(work(&applied, &velocity, 4.0).unwrap(), ledger.total());

    let mut expected = ledger.total();
    for rate in [0.25, 1.5] {
        let drag = Drag::sample(grid, |_, _| rate, |_, _| 0.0).unwrap();
        add_drag(&velocity, &drag, &mut applied).unwrap();
        let power = drag_work(&velocity, &drag, 4.0).unwrap();
        assert!(power <= 0.0);
        expected += power;
    }
    assert_eq!(work(&applied, &velocity, 4.0).unwrap(), expected);
}

#[test]
fn a_periodic_drive_survives_the_hydrostatic_split() {
    exchange(&layout([3, 5, 4], [1, 0, 3]), 1701);
}

proptest! {
    #[test]
    fn buoyancy_exchanges_the_scalar_moment_and_passive_drags_dissipate(
        n in [3_usize..7, 3..7, 3..7], walls in [0_u8..5, 0..5, 0..5], seed: u64,
    ) {
        exchange(&layout(n, walls), seed);
    }
}

/// Compare the grouped reduction to one exact lift per moving face. Subtract
/// the accumulators to expose differences smaller than the least subnormal.
fn grouped_work(grid: &Layout<3>, values: &[f64]) {
    let mut draw = values.iter().copied().cycle();
    let mut sample = || draw.next().unwrap();
    let mut pooled = ExactSum::ZERO;
    let mut direct = ExactSum::ZERO;
    for weight in [1.0, 1.0, 4.0] {
        let b: [f64; 3] = from_fn(|_| sample());
        let neutral = sample();
        let velocity = rough(grid, &mut sample);
        let field = cells(grid, &mut sample);
        let mut scalar = Scalar::zeros(grid, |_, _| Side::Insulated).unwrap();
        scalar.set(&field).unwrap();
        for layer in (0..grid.cells()[0]).rev() {
            let mut slab = ExactSum::ZERO;
            add_buoyancy_work_in(
                &scalar,
                &velocity,
                b,
                neutral,
                weight,
                layer..layer + 1,
                &mut slab,
            )
            .unwrap();
            pooled.merge(&slab);
        }
        for (a, i) in places(grid) {
            let below = step(grid, i, a, false).unwrap();
            let mut lift = ExactSum::ZERO;
            for at in [below, i] {
                lift.add_scaled_product(0.5, b[a], field.get(at).unwrap());
            }
            if walled(grid, a) {
                lift.add_scaled_product(-1.0, b[a], neutral);
            }
            direct.add_scaled_exact(weight, &lift, velocity.faces().get(a, i).unwrap());
        }
    }
    pooled.merge_negated(&direct);
    assert!(pooled.is_finite());
    assert_eq!(pooled.sign(), 0);
}

#[test]
fn grouped_lift_preserves_both_ends_of_the_dyadic_range() {
    let tiny = f64::from_bits(1);
    let grid = layout([3, 3, 4], [0, 3, 1]);
    grouped_work(&grid, &[tiny, -tiny, tiny, tiny, 0.0]);
    grouped_work(
        &grid,
        &[f64::MAX, -f64::MAX, tiny, 1.0, -tiny, 0.0, f64::MIN],
    );
}

fn operands() -> impl Strategy<Value = Vec<f64>> {
    vec((0..=f64::MAX.to_bits(), any::<bool>()), 4..50).prop_map(|words| {
        words
            .into_iter()
            .map(|(bits, neg)| f64::from_bits(bits | (u64::from(neg) << 63)))
            .collect()
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]
    #[test]
    fn grouped_buoyancy_matches_facewise_work_before_rounding(
        walls in [0_u8..5, 0..5, 0..5],
        values in operands(),
    ) {
        grouped_work(&layout([3, 4, 3], walls), &values);
    }
}

fn spatial_peaks(grid: &Layout<3>, values: &[f64], skip: [bool; 3]) -> bool {
    use navier_core::staggered::{
        MergedDrags, WalledBounds, applied_push_peaks, push_exact, walled_push_bounds,
    };
    let mut words = values.iter().copied().cycle();
    let mut draw = || words.next().unwrap();
    let velocity = rough(grid, &mut draw);
    let drive = from_fn(|a| if walled(grid, a) { 0.0 } else { draw() });
    let skip: [_; 3] = from_fn(|a| walled(grid, a) && skip[a]);
    let constant: [_; 3] = from_fn(|a| if skip[a] { draw() } else { 0.0 });
    let mut low = [f64::INFINITY; 3];
    let mut high = [f64::NEG_INFINITY; 3];
    let field = reference::faces(grid, |a, _| {
        let value = if skip[a] { constant[a] } else { draw() };
        low[a] = low[a].min(value);
        high[a] = high[a].max(value);
        value
    });
    let skip = from_fn(|a| walled(grid, a) && low[a] == high[a]);
    let uniform = from_fn(|a| {
        if walled(grid, a) {
            0.0_f64.clamp(low[a], high[a])
        } else {
            0.0
        }
    });
    let mut scalar = Scalar::zeros(grid, |_, _| Side::Insulated).unwrap();
    scalar.set(&cells(grid, &mut draw)).unwrap();
    let lift = Some((&scalar, from_fn(|_| draw()), draw()));
    let drags: [Drag<3>; 2] = from_fn(|_| {
        let rate = draw().abs().max(f64::from_bits(1));
        Drag::sample(grid, |_, _| rate, |_, _| draw()).unwrap()
    });
    let merged = MergedDrags::new(grid, &drags).unwrap();
    let drags = Some(&merged);
    let peaks = applied_push_peaks(&velocity, drive, &field, skip, lift, drags).unwrap();

    let mut bounds = [WalledBounds::EMPTY; 3];
    for i in (0..grid.cells()[0]).rev() {
        let slab = walled_push_bounds(&velocity, &field, skip, lift, drags, i..i + 1).unwrap();
        for (axis, part) in bounds.iter_mut().zip(slab) {
            axis.merge(part);
        }
    }
    let mut out = zeros(grid);
    let mut seen = Vec::new();
    push_exact(
        &velocity,
        drive,
        &field,
        uniform,
        skip,
        &bounds.map(WalledBounds::common_offset),
        lift,
        drags,
        &mut out,
        |terms| seen.push(terms.applied().to_bits()),
    )
    .unwrap();

    let mut actual = [0.0_f64; 3];
    let mut overflow = false;
    let mut observed = seen.into_iter();
    for (a, i) in places(grid) {
        let written = out.get(a, i).unwrap();
        assert_eq!(observed.next(), Some(written.to_bits()));
        assert!(!written.is_nan());
        overflow |= written.is_infinite();
        actual[a] = actual[a].max(written.abs().min(f64::MAX));
    }
    assert_eq!(observed.next(), None);
    assert_eq!(actual.map(f64::to_bits), peaks.map(f64::to_bits));
    overflow
}

#[test]
fn the_peak_clamps_overflow_but_the_push_preserves_it() {
    let grid = layout([3, 4, 3], [0, 1, 3]);
    assert!(spatial_peaks(
        &grid,
        &[f64::MAX, f64::MIN, 1.0, f64::from_bits(1)],
        [false, true, false],
    ));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(40))]
    #[test]
    fn spatial_peaks_are_the_saturated_magnitudes_of_written_faces(
        walls in [0_u8..5, 0..5, 0..5],
        skip in prop::array::uniform3(any::<bool>()),
        values in operands(),
    ) {
        spatial_peaks(&layout([3, 3, 4], walls), &values, skip);
    }
}

// Four stationary faces at one moving lid, h = 1. Each tangential
// ghost jump is 2U and its link has half a cell of volume.
#[test]
fn dissipation_scales_the_lid_jump_before_losing_its_range() {
    for lid in 0..2 {
        for (speed, nu, power) in [(560, -200, 923), (-560, 200, -917)] {
            let mut ends = [Ends::Periodic; 2];
            ends[lid] = Ends::Walls {
                lower: [0.0; 2],
                upper: from_fn(|a| if a == lid { 0.0 } else { 2.0_f64.powi(speed) }),
            };
            let grid = Layout::new([4; 2], [4.0; 2], ends).unwrap();
            let still = zeros(&grid).close();
            for (viscosity, expected) in [(2.0_f64.powi(nu), 2.0_f64.powi(power)), (0.0, 0.0)] {
                let rates = energy_rates(&still, viscosity);
                assert_eq!([rates.dissipation, rates.wall_power], [expected; 2]);
            }
        }
    }
}

#[test]
fn periodic_jumps_can_exceed_binary64() {
    let grid = Layout::new([4; 2], [4.0; 2], [Ends::Periodic; 2]).unwrap();
    let field = reference::faces(&grid, |axis, i| match axis {
        0 if i[1] < 2 => 2.0_f64.powi(1023),
        0 => -2.0_f64.powi(1023),
        _ => 0.0,
    });
    // Eight links with a jump of 2^1024, times the least subnormal.
    let rates = energy_rates(&field.close(), f64::from_bits(1));
    assert_eq!(rates.dissipation, 2.0_f64.powi(977));
    assert_eq!(rates.wall_power, 0.0);
}

#[test]
fn wall_power_keeps_the_small_jumps_between_opposite_overflows() {
    let moving = Ends::Walls {
        lower: [0.0; 2],
        upper: [0.0, 2.0_f64.powi(512)],
    };
    let grid = Layout::new([4, 6], [4.0, 6.0], [moving, Ends::Periodic]).unwrap();
    let u = 2.0_f64.powi(1022);
    let field = reference::faces(&grid, |axis, [i, j]| {
        if axis == 1 && i == 3 {
            [-u, -u, 0.0, u, u, 0.0][j]
        } else {
            0.0
        }
    });
    // The four huge stored ghost jumps cancel exactly. The other
    // two leave 2^514, multiplied by the lid speed and viscosity.
    let rates = energy_rates(&field.close(), f64::from_bits(1));
    assert_eq!(rates.wall_power, 2.0_f64.powi(-48));
    assert!(rates.dissipation.is_finite());
}

#[test]
fn row_rise_can_exceed_binary64_before_viscous_braking() {
    let moving = Ends::Walls {
        lower: [0.0; 2],
        upper: [0.0, 1.0],
    };
    let grid = Layout::new([4; 2], [4.0; 2], [moving, Ends::Periodic]).unwrap();
    let field = reference::faces(
        &grid,
        |axis, _| {
            if axis == 1 { 2.0_f64.powi(1022) } else { 0.0 }
        },
    );
    let rates = energy_rates(&field.close(), f64::from_bits(1));
    assert_eq!(rates.wall_power, -2.0_f64.powi(-49));
    assert!(rates.dissipation.is_finite());
}
