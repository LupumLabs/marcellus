//! The stability bound is one-sided, even at the ends of binary64.
use std::num::NonZeroUsize;

use navier::flow::{StepReport, Wall};
use num_rational::BigRational;

use super::*;

const M: f64 = f64::from_bits(1);
const INSULATED: fn(usize, Wall) -> Side = |_, _| Side::Insulated;

fn pow(e: i32) -> f64 {
    2.0_f64.powi(e)
}

fn still(domain: Domain<2>, cells: [usize; 2]) -> Flow<2> {
    Flow::at_rest(domain, cells, Viscosity::ZERO).unwrap()
}

fn periodic() -> Flow<2> {
    still(Domain::periodic([8.0, 4.0]).unwrap(), [8, 4])
}

fn channel() -> Flow<2> {
    still(Domain::channel([8.0, 4.0]).unwrap(), [8, 4])
}

fn pull(flow: Flow<2>, rate: f64, target: f64) -> Flow<2> {
    flow.with_drag(|a, _| if a == 0 { rate } else { 0.0 }, |_, _| target)
        .unwrap()
}

#[track_caller]
fn near(actual: f64, expected: f64) {
    assert!(
        (actual / expected - 1.0).abs() < 1e-12,
        "{actual:e} vs {expected:e}"
    );
}

/// Both implementations must make the same decision and commit exactly the same state.
#[track_caller]
fn attempt(mut flow: Flow<2>, step: TimeStep) -> Result<StepReport, StepError> {
    let before = bits(&flow);
    let mut pooled = flow.clone();
    pooled.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
    assert_eq!(
        pooled.threads().get(),
        (flow.velocity().layout().cells()[0] / 2).min(4)
    );
    assert_eq!(pooled.step_limit().to_bits(), flow.step_limit().to_bits());
    let result = flow.step(step);
    assert_eq!(pooled.step(step), result);
    if result.is_err() {
        assert_eq!(bits(&flow), before);
    }
    assert_eq!(bits(&pooled), bits(&flow));
    result
}

#[track_caller]
fn refused(flow: Flow<2>, dt: f64) {
    let limit = flow.step_limit();
    assert!(limit < dt, "limit {limit:e}, tried {dt:e}");
    assert_eq!(
        attempt(flow, TimeStep::Fixed(dt)),
        Err(StepError::Unstable { dt, limit })
    );
}

#[test]
fn step_limit_hardening_covers_extreme_finite_rates_and_subnormal_bounds() {
    // Two products of 2^-1075 contribute as much as the uniform force.
    let flow = periodic().with_force([M, 0.0]).unwrap();
    let flow = pull(pull(flow, pow(-600), pow(-475)), pow(-600), pow(-475));
    near(flow.step_limit(), (3.0_f64 / 20.0).sqrt() * pow(537));
    refused(flow, pow(536));

    // The rate and its reciprocal are meaningful even when add_drag overflows.
    for (r, h) in [(pow(1021), 1.0), (pow(1021), 1.0 / 16.0), (pow(1023), 1.0)] {
        let grid = Domain::periodic([8.0 * h, 4.0 * h]).unwrap();
        let flow = pull(pull(still(grid, [8, 4]), r, pow(1023)), r, -pow(1023));
        let scale = r / pow(1021);
        let dt = flow.step_limit();
        near(
            dt,
            pow(-1022) / (scale / 2.5127).hypot((20.0 * scale / (3.0 * h)).sqrt()),
        );
        assert_eq!(
            attempt(flow, TimeStep::Cfl(1.0)),
            Err(StepError::Nonfinite { time: 0.0, dt })
        );
    }

    let grid = Domain::periodic([8.0 * pow(-103), 4.0 * pow(-103)]).unwrap();
    let flow = pull(still(grid, [8, 4]), pow(1021), pow(1023));
    let flow = pull(flow, pow(1021), -pow(1023));
    assert_eq!(flow.step_limit(), 0.0); // 1/R is only 0.548 units.
    refused(flow, M);
}

#[test]
fn overlapping_drag_keeps_large_and_small_contributions() {
    let grid = Domain::periodic([8.0, 4.0]).unwrap();
    let mut flow = Flow::new(grid, [8, 4], Viscosity::ZERO, |a, _| [pow(-100), 0.0][a]).unwrap();
    for _ in 0..4 {
        flow = pull(flow, pow(1023), 0.0);
    }
    let limit = flow.step_limit();
    assert!(limit.is_subnormal());
    assert_eq!(attempt(flow, TimeStep::Cfl(1.0)).unwrap().dt, limit);

    // The base alone admits MIN_POSITIVE. Each extra rate is below half an ulp.
    let mut flow = pull(periodic(), 2.5127_f64.next_down() * pow(1022), 0.0);
    assert_eq!(flow.step_limit(), f64::MIN_POSITIVE);
    for _ in 0..4 {
        flow = pull(flow, pow(969), 0.0);
    }
    refused(flow, f64::MIN_POSITIVE);

    let mut sparse = still(Domain::periodic([8.0; 2]).unwrap(), [8, 8]);
    for i in 0..32 {
        let at = [(i % 8) as f64, (i / 8) as f64 + 0.5];
        sparse = sparse
            .with_drag(
                |a, x| {
                    if a == 0 && x == at {
                        f64::from(i + 1)
                    } else {
                        0.0
                    }
                },
                |_, _| 0.0,
            )
            .unwrap();
    }
    near(sparse.step_limit(), 2.5127 / 32.0);
}

#[test]
fn one_drag_can_have_both_a_normal_peak_and_a_subnormal_peak() {
    let flow = periodic()
        .with_drag(|_, _| pow(-600), |a, _| [pow(-422), pow(-423)][a])
        .unwrap();
    // Axis 0 reaches MIN_POSITIVE. Axis 1 needs a rescan at half that
    // value. Omitting either component would admit the fixed step.
    near(flow.step_limit(), 0.2_f64.sqrt() * pow(511));
    refused(flow, 0.5 * pow(511));
}

#[test]
fn drag_difference_carries_past_max_before_scaling() {
    let grid = Domain::periodic([8.0, 4.0]).unwrap();
    let flow = Flow::new(grid, [8, 4], Viscosity::ZERO, |a, _| [-1.0, 0.0][a]).unwrap();
    let flow = pull(flow, f64::MIN_POSITIVE, f64::MAX);
    assert!((0.2..0.3).contains(&flow.step_limit()));
    attempt(flow, TimeStep::Fixed(0.1)).unwrap();
}

fn assert_conservative(limit: f64, rate_squared: BigRational) {
    let dt = BigRational::from_float(limit).unwrap();
    assert!(dt.pow(2) * rate_squared <= BigRational::from_integer(1.into()));
}

#[test]
fn a_zero_body_force_still_rounds_buoyancy_only_once() {
    let flow = still(Domain::periodic([8.0, 16.0]).unwrap(), [8, 4])
        .with_scalar(0.0, INSULATED, |[_, y]| {
            if ((y / 4.0) as usize).is_multiple_of(2) {
                0.0
            } else {
                0.625
            }
        })
        .unwrap()
        .with_buoyancy([M, 0.0])
        .unwrap()
        .with_body_force(|_, _| 0.0)
        .unwrap();
    // The axis-0 push rounds up to M even though its half coefficient vanishes.
    assert_conservative(
        flow.step_limit(),
        BigRational::from_float(M).unwrap() * BigRational::new(10.into(), 3.into()),
    );
    refused(flow, 0.6 * pow(537));
}

#[test]
fn spatial_push_counts_held_endpoints_before_diffusion_reaches_the_cells() {
    let flow = still(Domain::channel([8.0, 16.0]).unwrap(), [8, 4])
        .with_scalar(M, |_, _| Side::Held(0.625), |_| 0.0)
        .unwrap()
        .with_buoyancy([M, 0.0])
        .unwrap()
        .with_body_force(|_, _| 0.0)
        .unwrap();
    refused(flow, 0.6 * pow(537));
}

#[test]
fn walled_body_force_buoyancy_counts_the_rounded_push_along_every_axis() {
    for held in [false, true] {
        let flow = channel()
            .with_scalar(
                if held { M } else { 0.0 },
                |_, _| {
                    if held {
                        Side::Held(0.625)
                    } else {
                        Side::Insulated
                    }
                },
                |[x, _]| {
                    if held || (x as usize).is_multiple_of(2) {
                        0.0
                    } else {
                        0.625
                    }
                },
            )
            .unwrap()
            .with_buoyancy([0.0, M])
            .unwrap()
            .with_body_force(|_, _| 0.0)
            .unwrap();
        // Pressure can turn this push along either unit-spaced axis.
        refused(flow, 0.42 * pow(537));
    }
}

#[test]
fn the_combined_wall_offset_can_increase_the_peak_relative_to_individual_terms() {
    let flow = channel()
        .with_body_force(|a, [x, _]| [0.0, if x < 4.0 { 4.0 } else { 4.125 }][a])
        .unwrap()
        .with_drag(
            |a, _| [0.0, 1.0][a],
            |_, [x, _]| if x < 4.0 { -1.0 } else { 1.0 },
        )
        .unwrap();
    // The combined range is [3, 5.125]. Removing 3 leaves a peak of
    // 2.125, larger than the separate spatial and drag peaks of 0.125 and 1.
    refused(flow, 0.45);
}

#[test]
fn buoyancy_and_force_share_a_bound_before_overlapping_drags() {
    let grid = Domain::periodic([4.0, 16.0]).unwrap();
    let mut flow = still(grid, [4; 2])
        .with_force([3.0, -4.0])
        .unwrap()
        .with_scalar(0.0, INSULATED, |_| 2.0)
        .unwrap()
        .with_buoyancy([3.0, 4.0])
        .unwrap();
    for rate in [2.0, 3.0] {
        flow = flow
            .with_drag(|_, _| rate, |axis, _| [1.0, -4.0][axis])
            .unwrap();
    }
    // Spacings [1, 4] give 4 for force and 10 + 2.5 for buoyancy.
    // The applied sum is 9 + 4/4. Both drags add 2 * (2 + 3) to G.
    let rate_squared = (5.0_f64 / 2.5127).powi(2) + 10.0 * 26.5 / 3.0;
    near(flow.step_limit(), rate_squared.sqrt().recip());
    let damping = BigRational::new(50_000.into(), 25_127.into());
    assert_conservative(
        flow.step_limit(),
        damping.pow(2) + BigRational::new(265.into(), 3.into()),
    );
    refused(flow, 0.11);
}

#[test]
fn prescribed_flux_in_a_corner_counts_each_unequal_spacing() {
    let grid = Domain::cavity([4.0, 32.0], speed(0.0)).unwrap();
    let flow = still(grid, [4; 2])
        .with_scalar(
            0.0,
            |axis, wall| {
                let peak = [1.0, 64.0][axis];
                Side::Flux(if wall == Wall::Lower {
                    peak
                } else {
                    -peak / 8.0
                })
            },
            |_| 0.0,
        )
        .unwrap()
        .with_buoyancy([8.0, 0.0])
        .unwrap();
    // Spacings 1 and 8 give peak injections 1 and 8. The corner bound
    // uses 2 * (1 + 2) = 6, so F² = 6² + 3² = 45 and R² = 150.
    near(flow.step_limit(), 1.0 / 150.0_f64.sqrt());
    assert_conservative(flow.step_limit(), BigRational::from_integer(150.into()));
    refused(flow, 0.09);
}

#[test]
fn an_overflowing_directional_coefficient_refuses_every_positive_step() {
    let grid = Domain::periodic([4.0, 4.0]).unwrap();
    let k = pow(1022);
    let viscous = Flow::at_rest(grid, [8, 4], viscosity(k)).unwrap();
    let diffusive = still(grid, [8, 4])
        .with_scalar(k, INSULATED, |_| 0.0)
        .unwrap();

    // For spacing [0.5, 1], V = 20 k. The reciprocal is representable
    // but the first coefficient is 4 k and the stencil cannot use it.
    let mathematical_limit = (2.5127 / 20.0) / k;
    assert!(mathematical_limit.is_subnormal());
    for flow in [viscous, diffusive] {
        assert_eq!(flow.step_limit(), 0.0);
        refused(flow, M);
    }
}

#[test]
fn aggregate_diffusion_can_overflow_without_losing_the_step() {
    let grid = Domain::periodic([8.0, 4.0]).unwrap();
    let viscous = Flow::at_rest(grid, [8, 4], viscosity(pow(1022))).unwrap();
    let diffusive = periodic()
        .with_scalar(pow(1022), INSULATED, |_| 0.0)
        .unwrap();
    let limit = viscous.step_limit();
    near(limit, 2.5127 * pow(-512) * pow(-513));
    for flow in [viscous, diffusive] {
        assert_eq!(flow.step_limit(), limit);
        assert_eq!(attempt(flow, TimeStep::Cfl(1.0)).unwrap().dt, limit);
    }
    // The nearest binary64 to 2.5127 is slightly above the decimal reach.
    let flow = Flow::at_rest(grid, [8, 4], viscosity(2.5127 * pow(1020))).unwrap();
    assert!(flow.step_limit() > 0.0);
    refused(flow, pow(-1023));
}

fn couette(nx: usize, h: f64, w: f64) -> Flow<2> {
    still(
        Domain::couette([nx as f64 * h, 4.0 * h], speed(w)).unwrap(),
        [nx, 4],
    )
}

#[test]
fn moving_walls_and_stencil_reciprocals_round_conservatively() {
    let flow = couette(4, pow(-30), pow(1000));
    let limit = flow.step_limit();
    near(limit, 3.0_f64.sqrt() * pow(-512) * pow(-518));
    assert_eq!(attempt(flow, TimeStep::Cfl(1.0)).unwrap().dt, limit);

    for nx in [4, 8] {
        // sqrt(3) * h / w is just below three subnormal units.
        let flow = couette(
            nx,
            1.004_089_355_468_75 * pow(-74),
            0.579_711_259_670_320_7 * pow(1000),
        );
        assert_eq!(flow.step_limit().to_bits(), 2);
        refused(flow, 3.0 * M);

        let flow = couette(nx, pow(-74), 1.5 * pow(999))
            .with_scalar(
                0.0,
                |a, wall| {
                    if a == 1 && wall == Wall::Lower {
                        Side::Flux(pow(940))
                    } else {
                        Side::Insulated
                    }
                },
                |_| 0.0,
            )
            .unwrap();
        assert_eq!(flow.step_limit().to_bits(), 2);
        let sc = attempt(flow, TimeStep::Cfl(1.0)).unwrap().scalar.unwrap();
        assert!(sc.inflow > 0.0 && sc.residual().abs() <= 2.0 * f64::EPSILON * sc.inflow);
    }
    // The rounded 1/h makes the squared stencil Courant number exceed 3.
    let grid = Domain::periodic([5.48, 4.0]).unwrap();
    let flow = Flow::new(grid, [4, 4], Viscosity::ZERO, |a, _| [1.3185, 0.0][a]).unwrap();
    refused(flow, 1.799_703_910_784_499);
}

#[test]
fn acceleration_bounds_cover_rounded_drag_buoyancy_and_flux() {
    let h = pow(-200);
    let flow = still(Domain::periodic([4.0 * h; 2]).unwrap(), [4; 2])
        .with_scalar(0.0, INSULATED, |_| M)
        .unwrap()
        .with_buoyancy([2.0 * M, 0.0])
        .unwrap();
    near(flow.step_limit(), 0.3_f64.sqrt() * pow(973));
    refused(flow, 5.0e292);

    // A mathematical 0.75m push rounds to m in each kernel.
    let unit = || still(Domain::periodic([4.0; 2]).unwrap(), [4; 2]);
    let target = 3.0 * pow(-476);
    let flow = pull(unit(), pow(-600), target);
    near(flow.step_limit(), 0.3_f64.sqrt() * pow(537));
    refused(flow, 0.6 * pow(537));
    let flow = unit()
        .with_scalar(0.0, INSULATED, |_| target)
        .unwrap()
        .with_buoyancy([pow(-600), 0.0])
        .unwrap();
    near(flow.step_limit(), 0.15_f64.sqrt() * pow(537));
    refused(flow, 0.4 * pow(537));

    // A half-coefficient of 1.5m rounds to 2m.
    let flow = periodic()
        .with_scalar(0.0, INSULATED, |[_, y]| if y < 2.0 { 0.0 } else { 1.0 })
        .unwrap()
        .with_buoyancy([3.0 * M, 0.0])
        .unwrap();
    near(flow.step_limit(), 0.15_f64.sqrt() * pow(536));
    refused(flow, 0.42 * pow(536));

    let flow = still(Domain::channel([12.0, 6.0]).unwrap(), [8, 4])
        .with_scalar(
            0.0,
            |a, wall| {
                if a == 1 && wall == Wall::Lower {
                    Side::Flux(M)
                } else {
                    Side::Insulated
                }
            },
            |_| 0.0,
        )
        .unwrap()
        .with_buoyancy([0.0, 1.0])
        .unwrap();
    near(
        flow.step_limit(),
        0.15_f64.sqrt() * 1.5_f64.cbrt() * pow(358),
    );
    refused(flow, 0.47 * pow(358));
}

#[test]
fn periodic_lift_accounts_for_fused_force_and_signed_cancellation() {
    let rows = |b| {
        periodic()
            .with_scalar(0.0, INSULATED, |[_, y]| {
                if (y.floor() as usize).is_multiple_of(2) {
                    M
                } else {
                    2.0 * M
                }
            })
            .unwrap()
            .with_buoyancy([b, 0.0])
            .unwrap()
    };
    let flow = rows(0.625);
    near(flow.step_limit(), 0.075_f64.sqrt() * pow(537));
    refused(flow, 0.3 * pow(537));

    // Neither of the two 0.375m terms rounds up.
    let flow = rows(0.375);
    near(flow.step_limit(), 0.2_f64.sqrt() * pow(537));
    attempt(flow, TimeStep::Fixed(0.42 * pow(537))).unwrap();

    let flow = still(Domain::periodic([8.0, 16.0]).unwrap(), [8, 4])
        .with_force([M, 0.0])
        .unwrap()
        .with_scalar(0.0, INSULATED, |_| 0.5)
        .unwrap()
        .with_buoyancy([M, 0.0])
        .unwrap();
    near(flow.step_limit(), 0.15_f64.sqrt() * pow(537));
    refused(flow, 0.41 * pow(537));

    let flow = channel()
        .with_scalar(1e-6, |_, _| Side::Held(-1.0), |_| 1.0)
        .unwrap()
        .with_buoyancy([1.0, 0.0])
        .unwrap();
    assert!((flow.step_limit() / 0.15_f64.sqrt() - 1.0).abs() < 1e-4);
    attempt(flow, TimeStep::Fixed(0.35)).unwrap();
}

#[test]
fn discarded_wall_lift_does_not_create_a_rounded_push() {
    for flow in [
        channel()
            .with_scalar(0.0, INSULATED, |_| M)
            .unwrap()
            .with_buoyancy([0.0, 0.75])
            .unwrap(),
        channel()
            .with_scalar(pow(-600), |_, _| Side::Held(-0.5), |_| 0.75)
            .unwrap()
            .with_buoyancy([0.0, M])
            .unwrap(),
    ] {
        near(flow.step_limit(), 0.2_f64.sqrt() * pow(537));
        attempt(flow, TimeStep::Fixed(0.42 * pow(537))).unwrap();
    }
}

#[test]
fn held_wall_bounds_are_independent_of_signed_zero_and_hydrostatic_reference() {
    let held = |v| {
        channel()
            .with_scalar(pow(-600), |_, _| Side::Held(v), |_| 1.0)
            .unwrap()
            .with_buoyancy([0.0, 3.0 * M])
            .unwrap()
    };
    assert_eq!(
        held(0.0).step_limit().to_bits(),
        held(-0.0).step_limit().to_bits()
    );
    for c in [0.0, -0.0] {
        refused(held(c), 0.21 * pow(537));
    }

    let cavity = || still(Domain::cavity([4.0, 32.0], speed(0.0)).unwrap(), [4; 2]);
    let walls = |a, w| match (a, w) {
        (0, Wall::Lower) => Side::Held(0.0),
        (0, Wall::Upper) => Side::Held(-M),
        _ => Side::Insulated,
    };
    let flow = cavity()
        .with_scalar(3.0 * pow(-537), walls, |_| 1.0)
        .unwrap()
        .with_buoyancy([0.0, 3.0 * M])
        .unwrap();
    refused(flow, 0.164 * pow(537));

    let lower = |a, w| {
        if a == 0 && w == Wall::Lower {
            Side::Held(-1.0)
        } else {
            Side::Insulated
        }
    };
    let flow = cavity()
        .with_scalar(
            3.0 * pow(-537),
            lower,
            |[x, _]| if x < 2.0 { 0.5 } else { 1.5 },
        )
        .unwrap()
        .with_buoyancy([0.0, 3.0 * M])
        .unwrap();
    refused(flow, 0.156 * pow(537));
}

#[test]
fn asymmetric_walled_buoyancy_counts_the_rounded_peak() {
    // The vertical push rounds to m in one column and zero everywhere else.
    let flow = still(Domain::channel([16.0, 32.0]).unwrap(), [4, 32])
        .with_scalar(0.0, INSULATED, |[x, _]| {
            if x < 4.0 { 9.0 / 32.0 } else { -3.0 / 32.0 }
        })
        .unwrap()
        .with_buoyancy([0.0, 2.0 * M])
        .unwrap();
    near(flow.step_limit(), 0.24_f64.sqrt() * pow(537));
    refused(flow, 0.64 * pow(537));
}

#[test]
fn a_tiny_neutral_value_cannot_hide_a_rounded_held_wall_peak() {
    let peak = |sign: f64, neutral: f64| {
        still(Domain::cavity([8.0, 32.0], speed(0.0)).unwrap(), [8, 4])
            .with_scalar(
                1.25 * pow(-537),
                |a, w| match (a, w) {
                    (0, Wall::Lower) => Side::Held(-sign * 9.0 / 32.0),
                    _ => Side::Insulated,
                },
                |_| neutral,
            )
            .unwrap()
            .with_buoyancy([0.0, 2.0 * M])
            .unwrap()
    };
    for sign in [-1.0, 1.0] {
        let flow = peak(sign, sign * M);
        // Both reference values give the same rounded push of one subnormal unit.
        assert_eq!(flow.step_limit(), peak(sign, 0.0).step_limit());
        refused(flow, 0.375 * pow(537));
    }
}

#[test]
fn an_overflowing_wall_stencil_cannot_hide_a_finite_push() {
    let s = pow(1019);
    for sign in [-1.0, 1.0] {
        let walls = |lower| {
            still(Domain::channel([4.0; 2]).unwrap(), [4; 2])
                .with_scalar(
                    pow(-60),
                    |_, wall| {
                        let value = if wall == Wall::Lower { lower } else { 14.875 };
                        Side::Held(-sign * value * s)
                    },
                    |_| sign * s,
                )
                .unwrap()
                .with_buoyancy([3.0 * M, 0.0])
                .unwrap()
        };
        // The lower wall overflows d + d. At the upper wall the signed push is
        // (3 - 4 * 15.875) * M * s, including the uniform part.
        let both = walls(15.0);
        let finite = walls(14.875);
        near(finite.step_limit(), (0.15 / (60.5 * (M * s))).sqrt());
        assert!(both.step_limit() <= finite.step_limit());
        refused(both, 9_470_000.0);
    }
}
