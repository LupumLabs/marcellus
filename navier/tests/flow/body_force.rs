//! Spatial acceleration at moving faces and the pressure that balances it.
use std::{
    f64::consts::{PI, TAU},
    num::NonZeroUsize,
};

use navier::flow::{StepReport, Wall};
use num_rational::BigRational;
use proptest::prelude::*;

use super::*;

#[path = "body_force/balance.rs"]
mod balance;
#[path = "body_force/extremes.rs"]
mod extremes;

const INSULATED: fn(usize, Wall) -> Side = |_, _| Side::Insulated;

fn together(flow: &mut Flow<2>, dt: f64) -> StepReport {
    let mut pool = flow.clone();
    pool.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    assert_eq!(
        pool.threads().get(),
        4.min(flow.velocity().layout().cells()[0].div_ceil(2))
    );
    assert_eq!(pool.step_limit(), flow.step_limit());
    let report = flow.step(TimeStep::Fixed(dt)).unwrap();
    let pooled = pool.step(TimeStep::Fixed(dt)).unwrap();
    assert_eq!(pooled, report);
    assert_eq!(
        pooled.energy.drag_work.to_bits(),
        report.energy.drag_work.to_bits()
    );
    assert_eq!(bits(&pool), bits(flow));
    report
}

#[test]
fn kolmogorov_shear_reaches_the_discrete_steady_state() {
    let l = TAU;
    let (nx, ny) = (8, 16);
    let nu = 0.25;
    let amp = 0.4;
    let k = 1.0;
    let domain = Domain::periodic([l, l]).unwrap();
    let kolmogorov = move |axis: usize, [_, y]: [f64; 2]| {
        if axis == 0 { amp * (k * y).sin() } else { 0.0 }
    };
    let mut single = Flow::at_rest(domain, [nx, ny], viscosity(nu))
        .unwrap()
        .with_body_force(kolmogorov)
        .unwrap();
    let mut pooled = single.clone();
    pooled.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();

    // Advance until exponential decay exp(-nu k_eff^2 t) reaches rounding.
    let hy = l / ny as f64;
    let k_eff = 2.0 * (0.5 * k * hy).sin() / hy;
    let rate = nu * k_eff * k_eff;
    let end = 36.0 / rate;
    single
        .run_until(end, TimeStep::Cfl(0.8), |_, _| {})
        .unwrap();
    pooled
        .run_until(end, TimeStep::Cfl(0.8), |_, _| {})
        .unwrap();
    assert_eq!(bits(&single), bits(&pooled));

    let expected_amp = amp / rate;
    let layout = *single.velocity().layout();
    let mut max_err = 0.0_f64;
    for i in 0..nx {
        for j in 0..ny {
            let y = layout.face_position(0, [i, j])[1];
            let got = single.velocity().faces().get(0, [i, j]).unwrap();
            max_err = max_err.max((got - expected_amp * (k * y).sin()).abs());
            let got_y = single.velocity().faces().get(1, [i, j]).unwrap();
            max_err = max_err.max(got_y.abs());
        }
    }
    assert!(max_err < 1e-12, "Kolmogorov steady error {max_err:e}");

    let rep1 = single
        .step(TimeStep::Fixed(1e-3 * single.step_limit()))
        .unwrap();
    let rep4 = pooled
        .step(TimeStep::Fixed(1e-3 * pooled.step_limit()))
        .unwrap();
    assert_eq!(rep1, rep4);
    assert!(rep1.energy.force_work > 0.0);
    assert!(
        rep1.energy.residual().abs() < 1e-10 * rep1.energy.dissipated,
        "energy ledger {:?}",
        rep1.energy
    );
}

#[test]
fn pressure_cancels_a_discrete_potential_gradient() {
    let l = TAU;
    let domain = Domain::periodic([l, l]).unwrap();
    let phi = |[x, y]: [f64; 2]| x.cos() * y.cos();
    let h = l / 8.0;
    let grad_phi = move |axis: usize, at: [f64; 2]| {
        let mut plus = at;
        let mut minus = at;
        plus[axis] += 0.5 * h;
        minus[axis] -= 0.5 * h;
        (phi(plus) - phi(minus)) / h
    };
    let mut conservative = Flow::at_rest(domain, [8, 8], viscosity(0.1))
        .unwrap()
        .with_body_force(grad_phi)
        .unwrap();
    let pressure = conservative.pressure().unwrap();
    let p_layout = *pressure.layout();
    for i in 0..8 {
        for j in 0..8 {
            let expected = phi(p_layout.cell_position([i, j]));
            let got = pressure.get([i, j]).unwrap();
            assert!(
                (got - expected).abs() < 1e-13,
                "pressure[{i},{j}]={got} expected={expected}"
            );
        }
    }
    conservative.step(TimeStep::Cfl(0.5)).unwrap();
    let max_u = conservative
        .velocity()
        .faces()
        .rows()
        .flat_map(|(_, row)| row.iter().copied())
        .fold(0.0_f64, |m, u| m.max(u.abs()));
    assert!(max_u < 1e-13, "conservative force moved fluid: {max_u:e}");
}

#[test]
fn inviscid_body_force_shear_charges_exactly_the_kinetic_energy_gained() {
    let acceleration = |a, [_, y]: [f64; 2]| [y - 2.0, 0.0][a];
    let base = Flow::at_rest(
        Domain::periodic([8.0, 4.0]).unwrap(),
        [8, 4],
        Viscosity::ZERO,
    )
    .unwrap()
    .with_body_force(acceleration)
    .unwrap();
    for threads in [1, 4] {
        let mut flow = base.clone();
        flow.set_threads(NonZeroUsize::new(threads).unwrap())
            .unwrap();
        let dt = 0.25;
        let energy = flow.step(TimeStep::Fixed(dt)).unwrap().energy;
        let faces = flow.velocity().faces();
        for i in 0..8 {
            for j in 0..4 {
                assert_eq!(faces.get(0, [i, j]), Some(dt * (j as f64 - 1.5)));
                assert_eq!(faces.get(1, [i, j]), Some(0.0));
            }
        }
        let expected = 0.5 * 8.0 * dt * dt * (2.25 + 0.25 + 0.25 + 2.25);
        assert_eq!(energy.after, expected);
        assert_eq!(energy.force_work, expected);
        assert_eq!(energy.driven_work, expected);
        assert_eq!(energy.residual(), 0.0);
    }
}

#[test]
fn only_a_valid_replacement_changes_the_field_and_limit() {
    let mut flow =
        Flow::at_rest(Domain::periodic([4.0; 2]).unwrap(), [4; 2], Viscosity::ZERO).unwrap();
    assert!(flow.step_limit().is_infinite());
    flow.set_body_force(|a, _| [1.0, 0.0][a]).unwrap();
    let first = flow.step_limit();
    let mut control = flow.clone();
    let mut calls = 0;
    let error = flow
        .set_body_force(|_, _| {
            calls += 1;
            if calls == 21 { f64::INFINITY } else { 4.0 }
        })
        .unwrap_err();
    assert_eq!(calls, 21);
    assert_eq!(
        error,
        FlowError::Force {
            axis: 1,
            value: f64::INFINITY
        }
    );
    assert_eq!(flow.body_force().unwrap().get(0, [1, 2]), Some(1.0));
    assert_eq!(flow.step_limit(), first);
    assert!(first.is_finite() && first > 0.0);

    flow.set_body_force(|a, _| [4.0, 0.0][a]).unwrap();
    assert_eq!(2.0 * flow.step_limit(), first);
    flow.clear_body_force();
    assert!(flow.body_force().is_none());
    assert!(flow.step_limit().is_infinite());
    control.clear_body_force();
    assert_eq!(
        flow.step(TimeStep::Fixed(0.25)),
        control.step(TimeStep::Fixed(0.25))
    );
    assert_eq!(bits(&flow), bits(&control));
}

#[test]
fn wall_updates_keep_the_field_and_drag_table_on_the_same_layout() {
    let mut couette = Flow::at_rest(
        Domain::couette([2.0, 1.0], speed(0.3)).unwrap(),
        [8, 6],
        viscosity(0.05),
    )
    .unwrap()
    .with_drag(|_, _| 0.1, |_, _| 0.0)
    .unwrap()
    .with_body_force(|axis, [x, y]| {
        if axis == 1 {
            0.2 * (PI * x).sin() * (PI * y).sin()
        } else {
            0.0
        }
    })
    .unwrap();
    couette
        .set_wall_velocity(1, Wall::Upper, [0.6, 0.0])
        .unwrap();
    let rep = couette.step(TimeStep::Cfl(0.7)).unwrap();
    assert!(rep.energy.residual().is_finite());
}

#[test]
fn spatial_force_and_overlapping_fields_share_the_mixed_wall_offset() {
    let half_3d = Domain::half_channel([2.0, 1.0, 1.0]).unwrap();
    let mut single = Flow::at_rest(half_3d, [8, 4, 4], viscosity(0.05))
        .unwrap()
        .with_body_force(|axis, [x, y, z]| {
            if axis == 1 {
                10.0 + (PI * x).sin() * (TAU * z).cos() * y
            } else if axis == 0 {
                0.3 * (PI * y).sin()
            } else {
                0.0
            }
        })
        .unwrap()
        .with_scalar(0.04, |_, _| Side::Insulated, |[_, y, _]| 0.5 - y)
        .unwrap()
        .with_buoyancy([0.0, 0.5, 0.0])
        .unwrap()
        .with_drag(
            |axis, [x, _, _]| if axis == 0 && x < 0.5 { 1.0 } else { 0.0 },
            |_, _| 0.0,
        )
        .unwrap();
    let mut pooled = single.clone();
    pooled.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    assert_eq!(pooled.threads().get(), 4);
    for _ in 0..3 {
        let serial = single.step(TimeStep::Cfl(0.7)).unwrap();
        let parallel = pooled.step(TimeStep::Cfl(0.7)).unwrap();
        assert_eq!(serial, parallel);
        assert!(serial.energy.residual().is_finite());
    }
    assert_eq!(bits(&single), bits(&pooled));
    assert!(single.max_divergence().unwrap() < 1e-12);
    assert!(
        single
            .pressure()
            .unwrap()
            .values()
            .iter()
            .all(|p| p.is_finite())
    );
}

#[test]
fn a_uniform_walled_force_only_changes_the_pressure() {
    let mut flow =
        Flow::at_rest(Domain::channel([4.0; 2]).unwrap(), [4; 2], Viscosity::ZERO).unwrap();
    flow.set_body_force(|axis, _| [0.0, 5.0][axis]).unwrap();
    assert!(flow.step_limit().is_infinite());
    let pressure = flow.pressure().unwrap();
    for j in 0..4 {
        assert!((pressure.get([0, j]).unwrap() - 5.0 * (j as f64 - 1.5)).abs() < 1e-14);
    }
    let report = flow.step(TimeStep::Fixed(0.1)).unwrap();
    assert_eq!(report.energy.force_work, 0.0);
    assert_eq!(flow.kinetic_energy(), 0.0);
    flow.set_body_force(|axis, [x, _]| [0.0, if x < 2.0 { 8.0 } else { 12.0 }][axis])
        .unwrap();
    assert!((flow.step_limit() - (3.0 / 40.0_f64).sqrt()).abs() < 1e-14);
}

fn finite() -> impl Strategy<Value = f64> {
    (0..=f64::MAX.to_bits(), any::<bool>())
        .prop_map(|(bits, negative)| f64::from_bits(bits | (u64::from(negative) << 63)))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn the_walled_limit_includes_the_unrounded_distance_to_the_offset(x in finite(), y in finite()) {
        let flow = Flow::at_rest(Domain::channel([4.0; 2]).unwrap(), [4; 2], Viscosity::ZERO).unwrap()
            .with_body_force(|a, [s, _]| [0.0, if s < 2.0 { x } else { y }][a]).unwrap();
        let [lo, hi, offset] = [x.min(y), x.max(y), 0.0_f64.clamp(x.min(y), x.max(y))]
            .map(|x| BigRational::from_float(x).unwrap());
        let peak = (hi - &offset).max(offset - lo);
        if x == y {
            prop_assert!(flow.step_limit().is_infinite());
        } else {
            let dt = BigRational::from_float(flow.step_limit()).unwrap();
            prop_assert!(dt > BigRational::from_integer(0.into()));
            prop_assert!(dt.pow(2) * peak * BigRational::from_integer(10.into()) <= BigRational::from_integer(3.into()));
        }
    }
}
