use super::*;
use navier::free_surface::phase::TurnCoordinate;

fn physical_operator() -> Operator {
    Operator::new(
        Parameters::new([2.0, 3.0, 0.125, 1.25, 0.5, 0.5]).unwrap(),
        VerticalOrder::STARTING,
    )
    .unwrap()
}

fn forcing() -> Loads {
    std::array::from_fn(|m| Traction {
        normal: [0.02 * (m + 1) as f64, -0.01],
        shear: [[0.01, -0.02], [0.03, 0.015 * (m + 1) as f64]],
    })
}

// Differentiate Lagrange products at their nodes, independently of the native
// hard-coded temporal weights and without subtracting rounded absolute clocks.
fn time_weights(method: Method, theta: f64, duration: f64) -> (Vec<f64>, Vec<f64>) {
    let nodes = if method == Method::BackwardEuler {
        vec![0.0, 1.0]
    } else {
        vec![0.0, 1.0 / 3.0, 1.0]
    };
    let mut values = vec![0.0; nodes.len()];
    let mut rates = values.clone();
    for i in 0..nodes.len() {
        values[i] = (0..nodes.len())
            .filter(|&j| j != i)
            .map(|j| (theta - nodes[j]) / (nodes[i] - nodes[j]))
            .product();
        for j in 0..nodes.len() {
            if j == i {
                continue;
            }
            rates[i] += (0..nodes.len())
                .filter(|&k| k != i && k != j)
                .map(|k| (theta - nodes[k]) / (nodes[i] - nodes[k]))
                .product::<f64>()
                / ((nodes[i] - nodes[j]) * duration);
        }
    }
    (values, rates)
}

#[test]
fn pressure_uses_the_receipt_polynomial_rate_and_original_duration() {
    let op = physical_operator();
    let start = 2.0_f64.powi(52);
    let duration = 4.5;
    let point = [
        TurnCoordinate::from_word(1 << 61),
        TurnCoordinate::from_word(1 << 60),
    ];
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut initial = [ModeCoefficients::ZERO; MODES];
        for (m, value) in initial.iter_mut().enumerate() {
            value.poloidal[0] = [0.003 * (m + 1) as f64, -0.002];
            value.poloidal[1] = [-0.001, 0.004];
            value.height = [0.005, -0.003];
        }
        let mut state = op.state(initial, start).unwrap();
        let a = forcing();
        let b = a.map(|t| Traction {
            normal: t.normal.map(|v| -0.5 * v),
            shear: t.shear.map(|phase| phase.map(|v| 2.0 * v)),
        });
        let cell = op.traction_cell(start, duration, a, b).unwrap();
        let receipt = state
            .prepare(&cell, method, Limits::default(), &mut budget())
            .unwrap()
            .commit();
        assert_ne!(state.time() - start, duration);
        let nodes: Vec<_> = std::iter::once(receipt.source())
            .chain(receipt.stages())
            .collect();
        for theta in [0.0, 1.0 / 3.0, 0.5, 1.0] {
            let (weights, rates) = time_weights(method, theta, duration);
            let r = 0.375;
            let mut expected_pressure = 0.0;
            for m in 0..MODES {
                let angle = 2.0
                    * std::f64::consts::PI
                    * (f64::from(WAVES[m][0]) / 8.0 + f64::from(WAVES[m][1]) / 16.0);
                let phase = [angle.cos(), angle.sin()];
                let square = [0.25, 1.0, 1.25][m];
                for (p, &component) in phase.iter().enumerate() {
                    let a: f64 = nodes
                        .iter()
                        .zip(&weights)
                        .map(|(v, w)| w * v[m].poloidal[0][p])
                        .sum();
                    let b: f64 = nodes
                        .iter()
                        .zip(&weights)
                        .map(|(v, w)| w * v[m].poloidal[1][p])
                        .sum();
                    let at: f64 = nodes
                        .iter()
                        .zip(&rates)
                        .map(|(v, w)| w * v[m].poloidal[0][p])
                        .sum();
                    let bt: f64 = nodes
                        .iter()
                        .zip(&rates)
                        .map(|(v, w)| w * v[m].poloidal[1][p])
                        .sum();
                    let wr = 2.0 * r * a + (3.0 * r * r - 2.0 * r) * b;
                    let wrt = 2.0 * r * at + (3.0 * r * r - 2.0 * r) * bt;
                    expected_pressure += 2.0_f64.sqrt()
                        * component
                        * (6.0 * b / (64.0 * square) - wr / 16.0 - 1.5 * wrt / square);
                }
            }
            let read = receipt.bulk_readout(theta, point, r).unwrap();
            close(read.dynamic_pressure, expected_pressure, 2e-12);
            close(
                read.normal_traction + read.dynamic_pressure,
                read.spatial.normal_viscous_stress,
                2e-14,
            );
            let old = op
                .readout(&receipt.sample(theta).unwrap(), point, r)
                .unwrap();
            assert_eq!(read.spatial.height, old.height);
            assert_eq!(read.spatial.gradient, old.gradient);
            assert_eq!(read.spatial.velocity, old.velocity);
            assert_eq!(
                read.spatial.tangential_viscous_stress,
                old.tangential_viscous_stress
            );
        }
    }
}

#[test]
fn zero_equilibrium_bottom_and_restoring_signs_remain_explicit() {
    let op = physical_operator();
    let point = [TurnCoordinate::from_word(1 << 61); 2];
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut zero = op.rest(0.0).unwrap();
        let zero_cell = op
            .traction_cell(0.0, 0.125, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
            .unwrap();
        let receipt = zero
            .prepare(&zero_cell, method, Limits::default(), &mut budget())
            .unwrap()
            .commit();
        for theta in [0.0, 0.5, 1.0] {
            let read = receipt.surface_load_readout(theta, point).unwrap();
            assert_eq!(read.bulk.dynamic_pressure, 0.0);
            assert_eq!(read.bulk.normal_traction, 0.0);
            assert_eq!(read.bulk.momentum_residual, [0.0; 3]);
            assert_eq!(read.traction_residual, [0.0; 3]);
            assert_eq!(read.kinematic_residual, 0.0);
        }
        let mut values = [ModeCoefficients::ZERO; MODES];
        let mut loads = [Traction::ZERO; MODES];
        for m in 0..MODES {
            values[m].height = [0.01 / (m + 1) as f64, -0.02];
            let restoring = 3.0 * 1.25 + 0.5 * [0.25, 1.0, 1.25][m];
            loads[m].normal = values[m].height.map(|eta| restoring * eta);
        }
        let mut state = op.state(values, 0.0).unwrap();
        let cell = op.traction_cell(0.0, 0.125, loads, loads).unwrap();
        let receipt = state
            .prepare(&cell, method, Limits::default(), &mut budget())
            .unwrap()
            .commit();
        let read = receipt.surface_load_readout(0.5, point).unwrap();
        close(read.bulk.dynamic_pressure, 0.0, 2e-12);
        close(read.bulk.normal_traction, 0.0, 2e-12);
        close(
            read.restoring_normal_traction,
            read.applied_traction[2],
            2e-12,
        );
        for component in read.traction_residual {
            close(component, 0.0, 2e-12);
        }
        assert_eq!(
            receipt
                .bulk_readout(0.5, point, 0.0)
                .unwrap()
                .spatial
                .velocity,
            [0.0; 3]
        );
    }
}

#[test]
fn transverse_input_has_zero_pressure_and_an_observable_bulk_defect() {
    let op = physical_operator();
    let mut loads = [Traction::ZERO; MODES];
    loads[2].shear = [[-0.02, 0.04], [0.01, -0.02]];
    let mut state = op.rest(0.0).unwrap();
    let cell = op.traction_cell(0.0, 0.125, loads, loads).unwrap();
    let receipt = state
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap()
        .commit();
    let read = receipt
        .bulk_readout(0.5, [TurnCoordinate::from_word(0); 2], 0.5)
        .unwrap();
    assert_eq!(read.dynamic_pressure, 0.0);
    assert_eq!(read.normal_traction, 0.0);
    assert!(read.momentum_residual[0].abs() > 1e-8);
    assert!(read.momentum_residual[1].abs() > 1e-8);
    assert_eq!(read.momentum_residual[2], 0.0);
}

#[test]
fn pressure_has_no_mean_and_time_depth_refusals_are_typed() {
    let op = physical_operator();
    let mut state = op.rest(0.0).unwrap();
    let cell = op.traction_cell(0.0, 0.125, forcing(), forcing()).unwrap();
    let receipt = state
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap()
        .commit();
    let point = [TurnCoordinate::from_word(0); 2];
    let mut mean = 0.0;
    let mut square = 0.0;
    for x in 0..8 {
        for y in 0..8 {
            let point = [
                TurnCoordinate::from_word(x << 61),
                TurnCoordinate::from_word(y << 61),
            ];
            let pressure = receipt
                .bulk_readout(0.5, point, 0.5)
                .unwrap()
                .dynamic_pressure;
            mean += pressure / 64.0;
            square += pressure * pressure;
        }
    }
    close(mean, 0.0, 1e-13);
    assert!(square > 1e-8);
    for theta in [f64::NAN, f64::INFINITY, -0.01, 1.01] {
        assert!(matches!(
            receipt.bulk_readout(theta, point, 0.5),
            Err(Error::Time)
        ));
        assert!(matches!(
            receipt.surface_load_readout(theta, point),
            Err(Error::Time)
        ));
    }
    for depth in [f64::NAN, f64::INFINITY, -0.01, 1.01] {
        assert!(matches!(
            receipt.bulk_readout(0.5, point, depth),
            Err(Error::Depth)
        ));
    }
}

#[test]
fn neighboring_receipts_keep_their_own_one_sided_pressure() {
    let op = physical_operator();
    let mut state = op.rest(0.0).unwrap();
    let first_cell = op.traction_cell(0.0, 0.125, forcing(), forcing()).unwrap();
    let first = state
        .prepare(
            &first_cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap()
        .commit();
    let second_cell = op
        .traction_cell(0.125, 0.0625, forcing(), forcing())
        .unwrap();
    let second = state
        .prepare(
            &second_cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap()
        .commit();
    let point = [TurnCoordinate::from_word(0); 2];
    let left = first.bulk_readout(1.0, point, 0.5).unwrap();
    let right = second.bulk_readout(0.0, point, 0.5).unwrap();
    assert_eq!(left.spatial.height, right.spatial.height);
    assert_eq!(left.spatial.velocity, right.spatial.velocity);
    assert!((left.dynamic_pressure - right.dynamic_pressure).abs() > 1e-8);
}
