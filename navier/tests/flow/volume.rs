use super::*;

use navier::flow::{Case, ScalarStatistics};
use proptest::prelude::*;

fn survey(row: &[f64]) -> ScalarStatistics {
    let domain = Domain::periodic([0.5, 0.5]).unwrap();
    let mut values = row.iter().copied().cycle();
    Flow::at_rest(domain, [4, row.len()], viscosity(0.0))
        .unwrap()
        .with_scalar(0.0, |_, _| Side::Insulated, |_| values.next().unwrap())
        .unwrap()
        .scalar_statistics()
        .unwrap()
}

#[test]
fn the_spatial_variance_uses_the_unrounded_mean() {
    let flow = Case::LidDrivenCavity { reynolds: 100.0 }
        .build([4; 2])
        .unwrap();
    assert!(flow.scalar_statistics().is_none());
    let base = 2.0_f64.powi(53);
    let stats = survey(&[base, base + 2.0, base, base + 2.0]);
    assert_eq!(stats.mean, base);
    assert_eq!(stats.variance, 1.0);
    assert_eq!((stats.minimum, stats.maximum), (base, base + 2.0));
    let uniform = survey(&[f64::MAX; 4]);
    assert_eq!((uniform.mean, uniform.variance), (f64::MAX, 0.0));
    let extremes = survey(&[-f64::MAX, 1.0, 1.0, f64::MAX]);
    assert_eq!((extremes.mean, extremes.variance), (0.5, f64::INFINITY));
    let small = 2.0_f64.powi(-537);
    assert_eq!(
        survey(&[small, -small, small, -small]).variance,
        f64::from_bits(1)
    );
}

#[test]
fn variance_normalizes_a_single_dyed_cell_among_65536() {
    // The population fits in u32. Its square needs the next bit.
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let stats = Flow::at_rest(domain, [256; 2], viscosity(0.0))
        .unwrap()
        .with_scalar(
            0.0,
            |_, _| Side::Insulated,
            |[x, y]| {
                if x < 1.0 / 256.0 && y < 1.0 / 256.0 {
                    1.0
                } else {
                    0.0
                }
            },
        )
        .unwrap()
        .scalar_statistics()
        .unwrap();
    let p = 1.0 / 65536.0;
    assert_eq!(stats.mean, p);
    assert_eq!(stats.variance, p * (1.0 - p));
}

#[test]
fn bulk_speed_keeps_weak_streams_between_opposing_currents() {
    let large = 2.0_f64.powi(480);
    let flow = Flow::new(
        Domain::channel([3.0, 5.0, 4.0]).unwrap(),
        [3, 5, 4],
        viscosity(0.0),
        |axis, [_, y, _]| {
            let layer = y as usize;
            match axis {
                0 => [large, 1.0, -large, 0.5, -0.25][layer],
                1 => 0.0,
                _ => [-large, large, -large, 2.0, large][layer],
            }
        },
    )
    .unwrap();
    assert_eq!(flow.bulk_velocity(), [0.25, 0.0, 0.4]);
}

#[test]
fn channel_bulk_speed_converges_to_two_thirds() {
    let case = Case::PlanePoiseuille {
        reynolds: 10.0,
        aspect: 2.0,
    };
    for n in [4, 8, 16] {
        let mut flow = case.build([2 * n, n]).unwrap();
        flow.advance_to(32.0, TimeStep::Cfl(0.8)).unwrap();
        let [u, v] = flow.bulk_velocity();
        // Each layer lies h² above the parabola. Midpoint quadrature adds another h²/3.
        let expected = 2.0 / 3.0 + 4.0 / (3.0 * (n * n) as f64);
        assert!((u - expected).abs() < 1e-10, "{n} layers, mean speed {u}");
        assert!(v.abs() < 1e-12);
    }
}

proptest! {
    #[test]
    fn whole_grid_statistics_agree_with_rational_moments(
        values in prop::collection::vec(finite_word(), 3..9),
    ) {
        let stats = survey(&values);
        let n = rational(values.len() as f64);
        let mean = values.iter().copied().map(rational).sum::<BigRational>() / &n;
        let variance = values.iter().map(|&x| {
            let d = rational(x) - &mean;
            &d * &d
        }).sum::<BigRational>() / &n;
        prop_assert!(rounds_to(mean, stats.mean));
        prop_assert!(rounds_to(variance, stats.variance));
        prop_assert_eq!(stats.minimum, values.iter().copied().reduce(f64::min).unwrap());
        prop_assert_eq!(stats.maximum, values.iter().copied().reduce(f64::max).unwrap());
    }
}
