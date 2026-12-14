use std::f64::consts::TAU;

use navier::{
    hybrid::{DelayBudget, MassTolerance, Particle, Simulation},
    periodic::PeriodicTransport,
};

const DIFFUSIVITY: f64 = 0.05;
const RELEASE: f64 = 0.5;
const END: f64 = 1.0;
const POSITION: f64 = 23.0 / 24.0;
const STOCK: f64 = 0.4;

fn sinc(value: f64) -> f64 {
    value.sin() / value
}

// Integrate the continuum solution over cells centered at j h, including the seam.
fn continuum(cells: usize, velocity: f64) -> Vec<f64> {
    let width = 1.0 / cells as f64;
    let center = (POSITION + velocity * END).rem_euclid(1.0);
    (0..cells)
        .map(|cell| {
            let position = cell as f64 * width;
            let background = width
                * (1.0
                    + 0.2
                        * (-DIFFUSIVITY * TAU.powi(2) * END).exp()
                        * sinc(TAU * width / 2.0)
                        * (TAU * (position - velocity * END)).cos());
            let pulse = (1..=32)
                .map(|mode| {
                    let wave = TAU * f64::from(mode);
                    (-DIFFUSIVITY * wave.powi(2) * (END - RELEASE)).exp()
                        * sinc(wave * width / 2.0)
                        * (wave * (position - center)).cos()
                })
                .sum::<f64>();
            background + STOCK * width * (1.0 + 2.0 * pulse)
        })
        .collect()
}

fn run(cells: usize, velocity: f64, partitioned: bool) -> Vec<f64> {
    let width = 1.0 / cells as f64;
    let field = (0..cells)
        .map(|cell| {
            width * (1.0 + 0.2 * sinc(TAU * width / 2.0) * (TAU * cell as f64 * width).cos())
        })
        .collect();
    let mut simulation = Simulation::new(
        PeriodicTransport::new(cells, 1.0, DIFFUSIVITY, velocity).unwrap(),
        field,
        Particle {
            position: POSITION,
            salt_amount: STOCK,
        },
        1,
        DelayBudget {
            attempts: 4,
            accepted: 4,
        },
        MassTolerance {
            absolute: 1e-12,
            relative: 1e-12,
        },
    )
    .unwrap();
    if partitioned {
        simulation.advance_until(RELEASE / 2.0).unwrap();
    }
    simulation.advance_until(RELEASE).unwrap();
    let particle = simulation.state().particle().unwrap();
    let expected_position = (POSITION + velocity * RELEASE).rem_euclid(1.0);
    assert!((particle.position - expected_position).abs() < 1e-14);
    assert_eq!(particle.salt_amount, STOCK);
    simulation.prepare_release().unwrap().commit();
    if partitioned {
        simulation.advance_until((RELEASE + END) / 2.0).unwrap();
    }
    simulation.advance_until(END).unwrap();
    assert!(simulation.state().particle().is_none());
    assert_eq!(simulation.state().time(), END);
    assert_eq!(simulation.marking(), &[0]);
    assert_eq!(simulation.remaining_actions(), 0);
    let result = simulation.state().dissolved().to_vec();
    assert!(
        result
            .iter()
            .all(|value| value.is_finite() && *value >= 0.0)
    );
    assert!((result.iter().sum::<f64>() - (1.0 + STOCK)).abs() < 1e-12);
    result
}

fn amount_error(actual: &[f64], expected: &[f64]) -> f64 {
    assert_eq!(actual.len(), expected.len());
    actual
        .iter()
        .zip(expected)
        .map(|(actual, expected)| (actual - expected).abs())
        .sum()
}

#[test]
fn flow_release_flow_converges_to_continuum_cell_amounts() {
    // At D (END - RELEASE) = 0.025 the omitted Fourier tail is below 1e-300.
    // The pulse is off-center on every mesh; positive velocity crosses the seam.
    for (velocity, order) in [(0.0, 3.5..4.5), (-0.25, 1.7..2.3), (0.25, 1.7..2.3)] {
        let errors: Vec<_> = [16, 32, 64, 128]
            .into_iter()
            .map(|cells| amount_error(&run(cells, velocity, false), &continuum(cells, velocity)))
            .collect();
        for pair in errors.windows(2) {
            let ratio = pair[0] / pair[1];
            assert!(
                order.contains(&ratio),
                "velocity={velocity}, errors={errors:?}, ratio={ratio}"
            );
        }
        assert!(errors[3] < 0.005, "velocity={velocity}, errors={errors:?}");
    }
}

#[test]
fn partitioning_delays_preserves_the_hybrid_pde_result_to_roundoff() {
    for cells in [31, 32, 63, 64] {
        for velocity in [-0.25, 0.0, 0.25] {
            let direct = run(cells, velocity, false);
            let partitioned = run(cells, velocity, true);
            assert!(amount_error(&direct, &partitioned) < 1e-13);
        }
    }
}
