//! Scale the accumulated work before the final rounding.
use super::*;

fn pow(exponent: i32) -> f64 {
    2.0_f64.powi(exponent)
}

fn still(h: f64) -> Flow<2> {
    Flow::at_rest(
        Domain::periodic([8.0 * h, 4.0 * h]).unwrap(),
        [8, 4],
        Viscosity::ZERO,
    )
    .unwrap()
}

#[test]
fn cell_volume_rescues_an_overflowing_intermediate_power() {
    let mut reference = Flow::at_rest(
        Domain::periodic([20.0, 2.0]).unwrap(),
        [40, 4],
        Viscosity::ZERO,
    )
    .unwrap()
    .with_force([pow(1021), 0.0])
    .unwrap();
    let mut flow = reference.clone().with_body_force(|_, _| 0.0).unwrap();
    let dt = pow(-512);
    let report = together(&mut flow, dt);
    assert_eq!(report, reference.step(TimeStep::Fixed(dt)).unwrap());
    assert_eq!(bits(&flow), bits(&reference));
    assert!(report.energy.force_work.is_finite() && report.energy.force_work > 5e307);
}

#[test]
fn tiny_drag_work_rounds_to_zero_only_at_conversion() {
    let (h, u, dt) = (pow(-450), pow(-900), pow(-900));
    let mut reference = Flow::new(
        Domain::periodic([8.0 * h, 4.0 * h]).unwrap(),
        [8, 4],
        Viscosity::ZERO,
        |a, _| [0.0, u][a],
    )
    .unwrap()
    .with_force([pow(900), 0.0])
    .unwrap()
    .with_drag(|a, _| [0.0, u][a], |_, _| 0.0)
    .unwrap();
    let mut flow = reference.clone().with_body_force(|_, _| 0.0).unwrap();
    let expected = reference.step(TimeStep::Fixed(dt)).unwrap().energy;
    let e = together(&mut flow, dt).energy;
    assert_eq!(bits(&flow), bits(&reference));
    // The exact negative work is -32 h² dt u³. Dropping the product
    // anywhere in the ledger would instead return positive zero.
    assert_eq!(e.drag_work.to_bits(), (-0.0_f64).to_bits());
    assert!(e.force_work > 0.0);
    assert!((e.force_work - expected.force_work).abs() <= 4.0 * f64::EPSILON * expected.force_work);
    assert!(
        (e.driven_work - expected.driven_work).abs() <= 4.0 * f64::EPSILON * expected.driven_work
    );
}

#[test]
fn subnormal_time_step_keeps_all_three_stage_weights() {
    let mut flow = still(1.0)
        .with_body_force(|a, [_, y]| {
            let sign = if (y.floor() as usize).is_multiple_of(2) {
                1.0
            } else {
                -1.0
            };
            [sign * pow(1023), 0.0][a]
        })
        .unwrap();
    let e = together(&mut flow, f64::from_bits(2)).energy;
    let expected = pow(-96);
    assert_eq!(e.after, expected);
    assert_eq!(e.force_work, e.driven_work);
    assert!((e.force_work - expected).abs() <= f64::EPSILON * expected);
    assert!(e.residual().abs() <= f64::EPSILON * expected);
}

fn exact(x: f64) -> BigRational {
    BigRational::from_float(x).unwrap()
}

// No advection, diffusion or wall flux. Keep both terms of R² even
// when the acceleration or the reciprocal cannot fit a normal word.
#[track_caller]
fn conservative(limit: f64, drag: f64, acceleration: BigRational) {
    let reach = BigRational::new(25127.into(), 10000.into());
    let rate_squared = (exact(drag) / reach).pow(2) + exact(10.0) * acceleration / exact(3.0);
    assert!(exact(limit).pow(2) * rate_squared <= exact(1.0));
}

#[test]
fn spatial_body_force_step_limit_keeps_underflowing_overlapping_drags() {
    let mut flow = still(1.0)
        .with_body_force(|a, _| [f64::from_bits(1), 0.0][a])
        .unwrap();
    for _ in 0..2 {
        flow = flow
            .with_drag(|a, _| [pow(-600), 0.0][a], |_, _| pow(-475))
            .unwrap();
    }
    // G includes one spatial bit and two half-bit pulls.
    let expected = (3.0_f64 / 20.0).sqrt() * pow(537);
    for threads in [1, 4] {
        flow.set_threads(NonZeroUsize::new(threads).unwrap())
            .unwrap();
        let limit = flow.step_limit();
        conservative(limit, pow(-599), exact(f64::from_bits(2)));
        assert!((limit / expected - 1.0).abs() < 1e-12);
        let before = bits(&flow);
        assert!(matches!(
            flow.step(TimeStep::Fixed(pow(536))),
            Err(StepError::Unstable { .. })
        ));
        assert_eq!(bits(&flow), before);
    }
    flow.set_threads(NonZeroUsize::MIN).unwrap();
    let dt = 0.5 * flow.step_limit();
    together(&mut flow, dt);
}

#[test]
fn an_overflowing_drag_product_has_a_finite_acceleration_root() {
    let flow = still(1.0)
        .with_drag(|a, _| [1e200, 0.0][a], |_, _| 1e200)
        .unwrap();
    conservative(flow.step_limit(), 1e200, exact(1e200).pow(2));
    let expected = 1.0 / (1e200_f64 / 2.5127).hypot((10.0_f64 / 3.0).sqrt() * 1e200);
    assert!((flow.step_limit() / expected - 1.0).abs() < 1e-12);
}

#[test]
fn spatial_body_force_step_limit_keeps_subnormal_limit_for_opposing_extreme_drags() {
    for h in [1.0, 1.0 / 16.0] {
        let mut flow = still(h).with_body_force(|_, _| 0.0).unwrap();
        for target in [pow(1023), -pow(1023)] {
            flow = flow
                .with_drag(|a, _| [pow(1021), 0.0][a], |_, _| target)
                .unwrap();
        }
        let limit = flow.step_limit();
        conservative(
            limit,
            pow(1022),
            exact(pow(1022)) * exact(pow(1023)) / exact(h),
        );
        let scaled = (1.0_f64 / 2.5127).hypot((20.0_f64 / (3.0 * h)).sqrt());
        let expected = f64::MIN_POSITIVE / scaled;
        assert!(limit.is_subnormal() && limit > 0.0);
        assert!((limit / expected - 1.0).abs() < 1e-12);
        let mut pooled = flow.clone();
        pooled.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
        assert_eq!(pooled.step_limit(), limit);
        for size in [TimeStep::Cfl(1.0), TimeStep::Fixed(limit)] {
            let report = flow.step(size).unwrap();
            assert_eq!(pooled.step(size).unwrap(), report);
            assert_eq!(bits(&flow), bits(&pooled));
            assert_eq!(report.dt, limit);
            assert_eq!(report.energy.after, 0.0);
        }
    }
}
