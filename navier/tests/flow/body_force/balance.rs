//! Signed work at widely separated scales, across faces and RK stages.
use super::*;

const H: f64 = (1_u64 << 60) as f64;
const M: f64 = (1_u64 << 27) as f64;

fn periodic(h: f64) -> Domain<2> {
    Domain::periodic([8.0 * h, 4.0 * h]).unwrap()
}

fn channel(h: f64) -> Domain<2> {
    Domain::channel([8.0 * h, 4.0 * h]).unwrap()
}

fn sign(x: f64, h: f64) -> f64 {
    if ((x / h).floor() as usize).is_multiple_of(2) {
        1.0
    } else {
        -1.0
    }
}

fn horizontal(axis: usize, _: [f64; 2]) -> f64 {
    [1.0, 0.0][axis]
}

fn vertical(axis: usize, _: [f64; 2]) -> f64 {
    [0.0, 1.0][axis]
}

#[test]
fn a_weak_drive_survives_four_balancing_terms_and_overlapping_damping() {
    let scalar = |[_, y]: [f64; 2]| if sign(y, H) > 0.0 { 1.0 } else { 2.0 };
    let mut flow = Flow::new(periodic(H), [8, 4], Viscosity::ZERO, horizontal)
        .unwrap()
        .with_force([H, 0.0])
        .unwrap()
        .with_body_force(|a, p| [-H * scalar(p), 0.0][a])
        .unwrap()
        .with_scalar(0.0, INSULATED, scalar)
        .unwrap()
        .with_buoyancy([H, 0.0])
        .unwrap()
        .with_drag(horizontal, |_, _| -H)
        .unwrap()
        .with_drag(horizontal, |_, _| 5.0)
        .unwrap();

    // H - H*c + H*c + (-H - u) + (5 - u) = 5 - 2u on every row.
    // At dt = 1/16 the three stage inputs are 1, 19/16 and 557/512.
    let report = together(&mut flow, 1.0 / 16.0);
    for i in 0..8 {
        for j in 0..4 {
            assert_eq!(
                flow.velocity().faces().get(0, [i, j]),
                Some(2409.0 / 2048.0)
            );
            assert_eq!(flow.velocity().faces().get(1, [i, j]), Some(0.0));
        }
    }
    // RK integrals of u and u*(5-2u) over the domain. The mean scalar is 3/2.
    let volume = 32.0 * H * H;
    let motion = volume * (279.0 / 4096.0);
    let driven = volume * (201053.0 / 1048576.0);
    assert_eq!(report.energy.force_work, -0.5 * H * motion);
    assert_eq!(report.energy.buoyancy_work, 1.5 * H * motion);
    assert_eq!(report.energy.drag_work, driven - H * motion);
    assert_eq!(report.energy.driven_work, driven);
}

#[test]
fn cancelling_the_horizontal_push_preserves_vertical_work() {
    let domain = Domain::periodic([4e20; 2]).unwrap();
    let mut flow = Flow::new(domain, [4; 2], Viscosity::ZERO, |_, _| 1.0)
        .unwrap()
        .with_force([-1e20, 1.0])
        .unwrap()
        .with_body_force(|a, _| [1e20, 0.0][a])
        .unwrap();
    let e = together(&mut flow, 0.125).energy;
    assert_eq!(e.force_work, e.driven_work);
    assert!((e.force_work - 2.125e40).abs() < 1e28);
    assert!(e.residual().abs() < 1e-12 * e.force_work);
}

#[test]
fn cancelling_constant_and_spatial_forces_preserves_weak_buoyancy() {
    let domain = Domain::periodic([4e20; 2]).unwrap();
    let mut reference = Flow::at_rest(domain, [4; 2], Viscosity::ZERO)
        .unwrap()
        .with_scalar(0.0, INSULATED, |_| 1.0)
        .unwrap()
        .with_buoyancy([1.0, 0.0])
        .unwrap();
    let mut flow = reference
        .clone()
        .with_force([1e20, 0.0])
        .unwrap()
        .with_body_force(|a, _| [-1e20, 0.0][a])
        .unwrap();
    let expected = reference.step(TimeStep::Fixed(0.125)).unwrap().energy;
    let e = together(&mut flow, 0.125).energy;
    assert_eq!(bits(&flow), bits(&reference));
    assert_eq!(e.driven_work, 1.25e39);
    assert!((e.driven_work - expected.driven_work).abs() <= 2.0 * f64::EPSILON * 1.25e39);
    assert_eq!(e.force_work, 0.0);
}

#[test]
fn opposing_bands_keep_the_work_of_the_quiet_row() {
    let band = |y: f64| (y / 1e20).floor() as usize;
    let mut flow = Flow::new(
        Domain::periodic([4e20; 2]).unwrap(),
        [4; 2],
        Viscosity::ZERO,
        horizontal,
    )
    .unwrap()
    .with_body_force(|a, [_, y]| [[1e20, 1.0, -1e20, 0.0][band(y)], 0.0][a])
    .unwrap()
    .with_scalar(0.0, INSULATED, |[_, y]| [-1.0, 0.0, 1.0, 0.0][band(y)])
    .unwrap()
    .with_buoyancy([1e20, 0.0])
    .unwrap();
    let e = together(&mut flow, 0.125).energy;
    assert_eq!(e.buoyancy_work, 0.0);
    assert!((e.force_work - 5.3125e39).abs() < 1e28);
    assert!((e.force_work - e.driven_work).abs() < 1e28);
}

#[test]
fn a_passive_or_zero_scalar_preserves_the_work_of_a_uniform_force() {
    let domain = Domain::periodic([4e20; 2]).unwrap();
    let sheets = |a: usize, [x, _]: [f64; 2]| [1.0, sign(x, 1e20) * 1e20][a];
    let mut uniform = Flow::new(domain, [4; 2], Viscosity::ZERO, sheets)
        .unwrap()
        .with_force([1.0; 2])
        .unwrap();
    let zero = uniform.clone().with_body_force(|_, _| 0.0).unwrap();
    let passive = Flow::new(domain, [4; 2], Viscosity::ZERO, sheets)
        .unwrap()
        .with_body_force(|_, _| 1.0)
        .unwrap()
        .with_scalar(0.0, INSULATED, |_| 0.0)
        .unwrap();
    let active = passive.clone().with_buoyancy([0.0, 1.0]).unwrap();
    let expected = uniform.step(TimeStep::Fixed(0.125)).unwrap().energy;
    for mut flow in [zero, passive, active] {
        let e = together(&mut flow, 0.125).energy;
        assert_eq!(e.force_work, expected.force_work);
        assert_eq!(e.driven_work, expected.driven_work);
        assert!((e.driven_work - 2.125e40).abs() < 1e28);
    }
}

#[test]
fn an_attached_zero_field_preserves_a_far_from_neutral_balance() {
    for (low, high) in [(0.5 * M + 1.0, 1.5 * M - 1.0), (1.0, 2.0 * M - 1.0)] {
        let mut reference = Flow::at_rest(periodic(H), [8, 4], Viscosity::ZERO)
            .unwrap()
            .with_scalar(
                0.0,
                INSULATED,
                |[x, _]| if sign(x, H) > 0.0 { low } else { high },
            )
            .unwrap()
            .with_buoyancy([M + 1.0, 0.0])
            .unwrap()
            .with_force([-(M + 1.0) * M, 0.0])
            .unwrap();
        let mut flow = reference.clone().with_body_force(|_, _| 0.0).unwrap();
        reference.step(TimeStep::Fixed(1.0)).unwrap();
        together(&mut flow, 1.0);
        assert_eq!(largest(values(&flow)), 0.0);
        assert_eq!(bits(&flow), bits(&reference));
    }
}

#[test]
fn opposite_force_and_buoyancy_bands_keep_a_unit_drive() {
    let mut flow = Flow::new(periodic(1e20), [8, 4], Viscosity::ZERO, horizontal)
        .unwrap()
        .with_force([1.0, 0.0])
        .unwrap()
        .with_body_force(|a, [_, y]| [sign(y, 1e20) * 1e20, 0.0][a])
        .unwrap()
        .with_scalar(0.0, INSULATED, |[_, y]| -sign(y, 1e20))
        .unwrap()
        .with_buoyancy([1e20, 0.0])
        .unwrap();
    let e = together(&mut flow, 0.125).energy;
    assert!((e.force_work - 4.25e40).abs() < 1e28);
    assert!((e.driven_work - 4.25e40).abs() < 1e28);
}

#[test]
fn unequal_velocity_sheets_cancel_or_leave_one_exact_low_product() {
    for (sheets, work) in [
        ([1.0, 2.0, -3.0, 0.0], 0.0),
        ([1.0, 1.0 / H, -1.0, 0.0], H * H),
    ] {
        let mut reference = Flow::new(periodic(H), [8, 4], Viscosity::ZERO, |a, [_, y]| {
            [sheets[(y / H).floor() as usize], 0.0][a]
        })
        .unwrap()
        .with_force([H, 0.0])
        .unwrap()
        .with_scalar(0.0, INSULATED, |_| 1.0)
        .unwrap()
        .with_buoyancy([-H, 0.0])
        .unwrap();
        let mut flow = reference.clone().with_body_force(|_, _| 0.0).unwrap();
        let expected = reference.step(TimeStep::Fixed(0.125)).unwrap().energy;
        let e = together(&mut flow, 0.125).energy;
        assert_eq!(e.force_work, work);
        assert_eq!(e.buoyancy_work, -work);
        assert_eq!(e.driven_work, 0.0);
        assert_eq!(expected.force_work, work);
        assert_eq!(bits(&flow), bits(&reference));
    }
}

#[test]
fn a_balanced_wall_normal_force_preserves_circulation() {
    let vortex = |axis: usize, [x, y]: [f64; 2]| {
        let kx = TAU * x / (8.0 * H);
        let ky = PI * y / (4.0 * H);
        [ky.cos() * kx.sin(), -0.5 * ky.sin() * kx.cos()][axis]
    };
    let mut reference = Flow::new(channel(H), [8, 4], Viscosity::ZERO, vortex).unwrap();
    let mut flow = reference
        .clone()
        .with_force([0.0, H])
        .unwrap()
        .with_body_force(|a, _| [0.0, -H][a])
        .unwrap();
    let report = together(&mut flow, 0.125);
    assert_eq!(report, reference.step(TimeStep::Fixed(0.125)).unwrap());
    assert_eq!(bits(&flow), bits(&reference));
    assert_eq!(report.energy.force_work, 0.0);
}

#[test]
fn a_drive_lost_in_the_face_rounding_still_contributes_to_force_work() {
    let flow = Flow::new(periodic(H), [8, 4], Viscosity::ZERO, horizontal)
        .unwrap()
        .with_force([1.0, 0.0])
        .unwrap()
        .with_body_force(|a, [_, y]| [sign(y, H) * H, 0.0][a])
        .unwrap();
    let active = flow
        .clone()
        .with_scalar(0.0, INSULATED, |_| 0.0)
        .unwrap()
        .with_buoyancy([0.0, 1.0])
        .unwrap();
    for mut candidate in [flow, active] {
        let e = together(&mut candidate, 2.0_f64.powi(-120)).energy;
        assert_eq!(e.force_work, 32.0);
        assert_eq!(e.driven_work, 0.0);
        assert_eq!(e.residual(), 0.0);
    }
}

#[test]
fn the_low_bit_of_a_face_average_balances_the_spatial_force() {
    let mut flow = Flow::at_rest(periodic(H), [8, 4], Viscosity::ZERO)
        .unwrap()
        .with_scalar(0.0, INSULATED, |[x, _]| {
            if sign(x, H) > 0.0 { 1.0 } else { 2.0 * M + 1.0 }
        })
        .unwrap()
        .with_buoyancy([M + 1.0, 0.0])
        .unwrap()
        .with_force([-(M * M + 2.0 * M), 0.0])
        .unwrap()
        .with_body_force(|a, _| [-1.0, 0.0][a])
        .unwrap();
    together(&mut flow, 0.125);
    assert_eq!(largest(values(&flow)), 0.0);
}

#[test]
fn spatial_force_balances_the_low_bit_of_drag() {
    let mut flow = Flow::new(periodic(H), [8, 4], Viscosity::ZERO, horizontal)
        .unwrap()
        .with_force([H, 0.0])
        .unwrap()
        .with_body_force(horizontal)
        .unwrap()
        .with_drag(horizontal, |a, _| [-H, 0.0][a])
        .unwrap();
    let e = together(&mut flow, 0.125).energy;
    assert_eq!(e.driven_work, 0.0);
    assert_eq!(e.residual(), 0.0);
    assert_eq!(e.force_work + e.drag_work, 0.0);
}

#[test]
fn nonuniform_scalar_sheets_cancel_without_losing_the_middle_row() {
    let sheet = |y: f64| [H, 1.0, -H, 0.0][(y / H).floor() as usize];
    let mut flow = Flow::new(periodic(H), [8, 4], Viscosity::ZERO, horizontal)
        .unwrap()
        .with_scalar(0.0, INSULATED, |[_, y]| sheet(y))
        .unwrap()
        .with_buoyancy([1.0, 0.0])
        .unwrap()
        .with_body_force(|a, [_, y]| [-sheet(y), 0.0][a])
        .unwrap();
    let e = together(&mut flow, 0.125).energy;
    assert_eq!(e.driven_work, 0.0);
    assert_eq!(e.force_work, -(H * H));
    assert_eq!(e.buoyancy_work, H * H);
}

#[test]
fn remove_the_hydrostatic_part_after_combining_spatial_force_and_drag() {
    let base = Flow::at_rest(channel(H), [8, 4], Viscosity::ZERO).unwrap();
    let weak = |a: usize, [x, _]: [f64; 2]| [0.0, sign(x, H)][a];
    let large = |a: usize, [x, _]: [f64; 2]| [0.0, if sign(x, H) > 0.0 { H } else { 2.0 * H }][a];
    let mut reference = base.clone().with_body_force(weak).unwrap();
    let mut flow = base
        .with_body_force(large)
        .unwrap()
        .with_drag(vertical, |a, p| -large(a, p))
        .unwrap()
        .with_drag(vertical, weak)
        .unwrap();
    // The second drag also adds damping once the velocity starts to change.
    reference.step(TimeStep::Fixed(1e-6)).unwrap();
    together(&mut flow, 1e-6);
    let scale = largest(values(&reference));
    let error = largest(
        values(&flow)
            .into_iter()
            .zip(values(&reference))
            .map(|(a, b)| a - b),
    );
    assert!(scale > 1e-7);
    assert!(error < 1e-4 * scale, "error={error} scale={scale}");
}

#[test]
fn reversing_the_strong_sheets_keeps_the_work_of_the_weak_sheets() {
    let sheet = |a: usize, y: f64, large| [if sign(y, H) > 0.0 { large } else { 1.0 }, 0.0][a];
    let mut flow = Flow::new(periodic(H), [8, 4], Viscosity::ZERO, |a, [_, y]| {
        sheet(a, y, -2.0_f64.powi(40))
    })
    .unwrap()
    .with_body_force(|a, [_, y]| sheet(a, y, 2.0_f64.powi(41)))
    .unwrap();
    let e = together(&mut flow, 1.0).energy;
    let expected = 16.0 * 1.5 * H * H;
    assert_eq!(e.force_work, expected);
    assert_eq!(e.driven_work, expected);
}

#[test]
fn separate_drags_on_thirty_two_faces_match_one_drag() {
    let mut flow = Flow::new(
        Domain::periodic([1.0; 2]).unwrap(),
        [8, 4],
        viscosity(0.05),
        noise(7),
    )
    .unwrap()
    .with_body_force(|a, [x, y]| [(x + y).sin(), 0.0][a])
    .unwrap();
    let mut reference = flow
        .clone()
        .with_drag(|a, _| [2.0, 0.0][a], |_, _| 0.5)
        .unwrap();
    let layout = *flow.velocity().layout();
    for i in 0..8 {
        for j in 0..4 {
            let target = layout.face_position(0, [i, j]);
            flow = flow
                .with_drag(
                    |a, at| if a == 0 && at == target { 2.0 } else { 0.0 },
                    |_, _| 0.5,
                )
                .unwrap();
        }
    }
    assert_eq!(flow.drags().len(), 32);
    assert_eq!(
        together(&mut flow, 0.01),
        reference.step(TimeStep::Fixed(0.01)).unwrap()
    );
    assert_eq!(bits(&flow), bits(&reference));
}

#[test]
fn two_large_wall_normal_forces_do_not_bury_the_alternating_drag() {
    let base = Flow::at_rest(channel(H), [8, 4], Viscosity::ZERO).unwrap();
    let target = |a: usize, [x, _]: [f64; 2]| [0.0, sign(x, H)][a];
    let mut reference = base
        .clone()
        .with_body_force(|_, _| 0.0)
        .unwrap()
        .with_drag(vertical, target)
        .unwrap();
    let mut flow = base
        .with_force([0.0, 2.0_f64.powi(120)])
        .unwrap()
        .with_body_force(|a, _| [0.0, H][a])
        .unwrap()
        .with_drag(vertical, target)
        .unwrap();
    assert_eq!(flow.step_limit(), reference.step_limit());
    assert_eq!(
        together(&mut flow, 0.125),
        reference.step(TimeStep::Fixed(0.125)).unwrap()
    );
    assert_eq!(bits(&flow), bits(&reference));
    assert!(largest(values(&flow)) > 0.0);
}

#[test]
fn eight_balancing_drags_preserve_zero_motion_and_hydrostatic_pressure() {
    let high = 2.0_f64.powi(130);
    let [a, b, c, w] = [75, 20, -35, -90].map(|e| 2.0_f64.powi(e));
    let make = |constant, spatial| {
        let mut flow = Flow::at_rest(channel(H), [8, 4], Viscosity::ZERO)
            .unwrap()
            .with_force([0.0, constant])
            .unwrap()
            .with_body_force(|axis, _| [0.0, spatial][axis])
            .unwrap();
        for (i, target) in [a, b, c, w, -c, -w, -b, -a].into_iter().enumerate() {
            flow = flow
                .with_drag(vertical, |_, [x, _]| {
                    if matches!(i, 3 | 5) {
                        sign(x, H) * target
                    } else {
                        target
                    }
                })
                .unwrap();
        }
        flow
    };
    let mut reference = make(0.0, 0.0);
    let mut balanced = make(-high, high);
    assert_eq!(balanced.step_limit(), reference.step_limit());
    assert_eq!(
        together(&mut balanced, 0.001),
        reference.step(TimeStep::Fixed(0.001)).unwrap()
    );
    assert_eq!(bits(&balanced), bits(&reference));
    assert_eq!(largest(values(&balanced)), 0.0);
    assert_eq!(
        largest(balanced.pressure().unwrap().values().iter().copied()),
        0.0
    );
    let mut hydro = make(0.0, high);
    together(&mut hydro, 0.001);
    assert_eq!(largest(values(&hydro)), 0.0);
    let p = hydro.pressure().unwrap();
    let expected = high * 3.0 * H;
    assert!((p.get([0, 3]).unwrap() - p.get([0, 0]).unwrap() - expected).abs() <= 1e-12 * expected);
}

fn balanced_drags(mut flow: Flow<2>, powers: &[i32]) -> Flow<2> {
    let targets = powers.iter().map(|&e| 2.0_f64.powi(e));
    for target in targets.clone().chain(targets.rev().map(|x| -x)) {
        flow = flow.with_drag(vertical, |_, _| target).unwrap();
    }
    flow
}

#[test]
fn six_drags_and_uniform_lift_preserve_the_smallest_spatial_band() {
    let h = 2.0_f64.powi(128);
    let high = 2.0_f64.powi(130);
    let base = Flow::at_rest(channel(h), [8, 4], Viscosity::ZERO)
        .unwrap()
        .with_body_force(|a, [x, _]| [0.0, sign(x, h) * 2.0_f64.powi(-90)][a])
        .unwrap();
    let mut reference = balanced_drags(base.clone(), &[75, 20, -35]);
    let mut flow = balanced_drags(
        base.with_force([0.0, -high])
            .unwrap()
            .with_scalar(0.0, INSULATED, |_| 1.0)
            .unwrap()
            .with_buoyancy([0.0, high])
            .unwrap(),
        &[75, 20, -35],
    );
    let dt = 0.25 * reference.step_limit().min(flow.step_limit());
    let expected = reference.step(TimeStep::Fixed(dt)).unwrap();
    assert_eq!(together(&mut flow, dt).energy, expected.energy);
    assert!(
        values(&flow)
            .into_iter()
            .map(f64::to_bits)
            .eq(values(&reference).into_iter().map(f64::to_bits))
    );
    assert!(largest(values(&flow)) > 0.0);
}

#[test]
fn six_scales_of_nonuniform_forcing_reproduce_pure_drag_damping() {
    let h = 2.0_f64.powi(128);
    let base = Flow::at_rest(channel(h), [8, 4], Viscosity::ZERO)
        .unwrap()
        .with_scalar(0.0, INSULATED, |[x, _]| sign(x, h))
        .unwrap()
        .with_buoyancy([0.0, 2.0_f64.powi(-60)])
        .unwrap()
        .with_body_force(|a, [x, _]| [0.0, sign(x, h) * 2.0_f64.powi(-90)][a])
        .unwrap();
    let mut reference = base
        .clone()
        .with_drag(|a, _| [0.0, 8.0][a], |_, _| 0.0)
        .unwrap();
    let mut flow = balanced_drags(base, &[130, 75, 20, -35]);
    let dt = 0.25 * flow.step_limit();
    assert_eq!(
        together(&mut flow, dt),
        reference.step(TimeStep::Fixed(dt)).unwrap()
    );
    assert_eq!(bits(&flow), bits(&reference));
    assert!(largest(values(&flow)) > 0.0);
}

#[test]
fn overlapping_drags_keep_the_low_bit_of_work_with_or_without_a_spatial_force() {
    let mut individual = Flow::new(periodic(1.0), [8, 4], Viscosity::ZERO, horizontal)
        .unwrap()
        .with_drag(horizontal, |_, _| H)
        .unwrap()
        .with_drag(horizontal, |_, _| -H)
        .unwrap();
    let mut merged = individual.clone().with_body_force(|_, _| 0.0).unwrap();
    // The stage speeds stay at one. The exact power per held face is
    // (H - 1) + (-H - 1) = -2, even though both unit differences round away.
    let dt = 1.0 / H;
    for flow in [&mut individual, &mut merged] {
        let report = together(flow, dt);
        assert_eq!(report.energy.drag_work.to_bits(), (-64.0 * dt).to_bits());
    }
}
