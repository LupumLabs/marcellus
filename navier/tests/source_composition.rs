use std::f64::consts::{PI, TAU};

use navier::{
    hybrid::{
        DelayBudget, MassTolerance, Particle, Simulation,
        suspension::{
            Arrival, Fluid, Grain, GrainId, Kinetics, Model, Regime, Solid, Stepping,
            SubstepBudget, Suspension,
        },
    },
    periodic::PeriodicTransport,
};

const DIFFUSIVITY: f64 = 0.05;
const EMIT_UNTIL: f64 = 0.5;
const OBSERVE_AT: f64 = 1.0;
const POSITION: f64 = 23.0 / 24.0;
const STOCK: f64 = 0.4;

fn sinc(value: f64) -> f64 {
    value.sin() / value
}

// Integral of STOCK * rate * exp(-rate t) * exp(-decay (observed_at - t)).
// Factoring at the larger exponent avoids a growing exponential at high modes.
fn duhamel(decay: f64, rate: f64, emitted_until: f64, observed_at: f64) -> f64 {
    assert!(0.0 <= emitted_until && emitted_until <= observed_at);
    let difference = (decay - rate).abs();
    let integral = if difference == 0.0 {
        emitted_until
    } else {
        -(-difference * emitted_until).exp_m1() / difference
    };
    let exponent = if decay > rate {
        -decay * (observed_at - emitted_until) - rate * emitted_until
    } else {
        -decay * observed_at
    };
    STOCK * rate * exponent.exp() * integral
}

fn released(rate: f64) -> f64 {
    -STOCK * (-rate * EMIT_UNTIL).exp_m1()
}

// Linearity permits summing public single-packet trajectories. This does not
// exercise the suspension's field-dependent rates or its split provider.
fn pulse_train(cells: usize, velocity: f64, rate: f64, pulses: u32) -> Vec<f64> {
    let width = 1.0 / cells as f64;
    let duration = EMIT_UNTIL / f64::from(pulses);
    let mut result = vec![0.0; cells];
    for pulse in 0..pulses {
        let start = f64::from(pulse) * duration;
        let release_at = start + duration / 2.0;
        let amount = STOCK * (-rate * start).exp() * -(-rate * duration).exp_m1();
        let field = (0..cells)
            .map(|cell| {
                width / f64::from(pulses)
                    * (1.0 + 0.2 * sinc(TAU * width / 2.0) * (TAU * cell as f64 * width).cos())
            })
            .collect();
        let mut simulation = Simulation::new(
            PeriodicTransport::new(cells, 1.0, DIFFUSIVITY, velocity).unwrap(),
            field,
            Particle {
                position: POSITION,
                salt_amount: amount,
            },
            1,
            DelayBudget {
                attempts: 2,
                accepted: 2,
            },
            MassTolerance {
                absolute: 1e-12,
                relative: 1e-12,
            },
        )
        .unwrap();
        simulation.advance_until(release_at).unwrap();
        simulation.prepare_release().unwrap().commit();
        simulation.advance_until(OBSERVE_AT).unwrap();
        assert!(simulation.state().particle().is_none());
        assert_eq!(simulation.marking(), &[0]);
        assert_eq!(simulation.remaining_actions(), 0);
        for (sum, value) in result.iter_mut().zip(simulation.state().dissolved()) {
            assert!(value.is_finite() && *value >= 0.0);
            *sum += value;
        }
    }
    assert!((result.iter().sum::<f64>() - 1.0 - released(rate)).abs() < 1e-12);
    result
}

// Full inverse DFT of the stationary, barycentrically spread source. No FFT,
// production operator, evolution routine or rounded rates build this reference.
fn spatial_ode(cells: usize, rate: f64, emitted_until: f64, observed_at: f64) -> Vec<f64> {
    let width = 1.0 / cells as f64;
    let coordinate = POSITION / width;
    let left = coordinate.floor();
    let fraction = coordinate - left;
    let decay = |mode: usize| {
        4.0 * DIFFUSIVITY / width.powi(2) * (TAU * mode as f64 / (2.0 * cells as f64)).sin().powi(2)
    };
    (0..cells)
        .map(|cell| {
            let background = width
                * (1.0
                    + 0.2
                        * sinc(TAU * width / 2.0)
                        * (-decay(1) * observed_at).exp()
                        * (TAU * cell as f64 * width).cos());
            let source = (0..cells)
                .map(|mode| {
                    let angle = TAU * mode as f64 / cells as f64;
                    let weight = (1.0 - fraction) * (angle * (cell as f64 - left)).cos()
                        + fraction * (angle * (cell as f64 - left - 1.0)).cos();
                    duhamel(decay(mode), rate, emitted_until, observed_at) * weight
                })
                .sum::<f64>();
            background + width * source
        })
        .collect()
}

// The source travels with the fluid, so every emission has the same advected
// center at observation. Integrate the Fourier solution over centered cells.
fn continuum(cells: usize, velocity: f64, rate: f64) -> Vec<f64> {
    let width = 1.0 / cells as f64;
    let center = POSITION + velocity * OBSERVE_AT;
    (0..cells)
        .map(|cell| {
            let position = cell as f64 * width;
            let background = width
                * (1.0
                    + 0.2
                        * (-DIFFUSIVITY * TAU.powi(2) * OBSERVE_AT).exp()
                        * sinc(TAU * width / 2.0)
                        * (TAU * (position - velocity * OBSERVE_AT)).cos());
            let source = (1..=32)
                .map(|mode| {
                    let wave = TAU * f64::from(mode);
                    duhamel(DIFFUSIVITY * wave.powi(2), rate, EMIT_UNTIL, OBSERVE_AT)
                        * sinc(wave * width / 2.0)
                        * (wave * (position - center)).cos()
                })
                .sum::<f64>();
            background + width * (released(rate) + 2.0 * source)
        })
        .collect()
}

fn amount_error(actual: &[f64], expected: &[f64]) -> f64 {
    assert_eq!(actual.len(), expected.len());
    actual
        .iter()
        .zip(expected)
        .map(|(a, b)| (a - b).abs())
        .sum()
}

fn suspension(cells: usize, rate: f64, residual: f64, step: f64) -> Suspension {
    let model = Model::new(
        PeriodicTransport::new(cells, 1.0, DIFFUSIVITY, 0.0).unwrap(),
        1.0,
        Solid::new(4.0 * PI / 3.0, 1.0).unwrap(),
        Fluid::new(1.0, 1.0, 0.0, 300.0).unwrap(),
        residual,
        Stepping {
            max_substep: step,
            max_cell_fraction: 0.5,
            event_time_tolerance: 1e-12,
            max_event_iterations: 64,
        },
    )
    .unwrap();
    let width = 1.0 / cells as f64;
    let field = (0..cells)
        .map(|cell| {
            width * (1.0 + 0.2 * sinc(TAU * width / 2.0) * (TAU * cell as f64 * width).cos())
        })
        .collect();
    Suspension::new(
        model,
        Regime {
            max_particle_reynolds: 0.0,
            max_radius_ratio: 2.0,
            min_brownian_peclet: 0.0,
        },
        field,
        vec![(
            Grain {
                id: GrainId::new(0).unwrap(),
                position: POSITION,
                stock: STOCK,
            },
            Kinetics::FirstOrder { rate },
        )],
        1,
        DelayBudget {
            attempts: 2,
            accepted: 2,
        },
        MassTolerance {
            absolute: 1e-12,
            relative: 1e-12,
        },
    )
    .unwrap()
}

fn assert_inventory(owner: &Suspension) {
    assert!((owner.state().total_salt() - (1.0 + STOCK)).abs() < 1e-12);
    assert!(
        owner
            .state()
            .dissolved()
            .iter()
            .all(|&n| n.is_finite() && n >= 0.0)
    );
}

// Full discrete heat kernel of the stationary reset, including the zero mode.
fn residual_field(cells: usize, residual: f64, elapsed: f64) -> Vec<f64> {
    let width = 1.0 / cells as f64;
    let coordinate = POSITION / width;
    let left = coordinate.floor();
    let fraction = coordinate - left;
    (0..cells)
        .map(|cell| {
            residual
                * width
                * (0..cells)
                    .map(|mode| {
                        let angle = TAU * mode as f64 / cells as f64;
                        let decay = 4.0 * DIFFUSIVITY / width.powi(2) * (angle / 2.0).sin().powi(2);
                        let weight = (1.0 - fraction) * (angle * (cell as f64 - left)).cos()
                            + fraction * (angle * (cell as f64 - left - 1.0)).cos();
                        (-decay * elapsed).exp() * weight
                    })
                    .sum::<f64>()
        })
        .collect()
}

#[test]
fn suspension_keeps_zero_slip_finite_at_tiny_first_order_rates() {
    for rate in [0.0, f64::from_bits(1), 1e-310] {
        let mut owner = suspension(16, rate, 1e-4, 1.0);
        let (_, receipt) = owner
            .prepare_until(1.0, &mut SubstepBudget::new(1))
            .unwrap()
            .commit();
        assert_eq!(receipt.arrival, Arrival::Horizon { at: 1.0 });
        assert_eq!(receipt.deposited, 0.0);
        assert_eq!(owner.state().grains()[0].stock, STOCK);
        assert_eq!(owner.state().grains()[0].position, POSITION);
        assert_inventory(&owner);
    }
}

#[test]
fn suspension_halves_the_attempted_interval_when_the_horizon_limits_the_step() {
    let mut owner = suspension(16, 1e6, 1e-4, 1.0);
    let mut work = SubstepBudget::new(3);
    let (_, receipt) = owner.prepare_until(1e-6, &mut work).unwrap().commit();

    assert_eq!(receipt.arrival, Arrival::Horizon { at: 1e-6 });
    assert_eq!(receipt.substeps, 2);
    assert_eq!(receipt.halvings, 1);
    assert_eq!(receipt.event_trials, 0);
    assert_eq!(work.remaining(), 0);
    assert!((owner.state().grains()[0].stock - STOCK * (-1.0_f64).exp()).abs() < 1e-14);
    assert_eq!(owner.state().grains()[0].position, POSITION);
    assert_inventory(&owner);
}

#[test]
fn suspension_converges_to_duhamel_with_emission_at_the_observation_time() {
    for cells in [15, 16] {
        let resonance = 4.0 * DIFFUSIVITY / (1.0 / cells as f64).powi(2)
            * (TAU / (2.0 * cells as f64)).sin().powi(2);
        for rate in [0.7, resonance] {
            let reference = spatial_ode(cells, rate, OBSERVE_AT, OBSERVE_AT);
            let mut errors = Vec::new();
            for steps in [32, 64, 128, 256] {
                let mut owner = suspension(cells, rate, 1e-4, OBSERVE_AT / f64::from(steps));
                let (_, receipt) = owner
                    .prepare_until(OBSERVE_AT, &mut SubstepBudget::new(1_000))
                    .unwrap()
                    .commit();
                assert_eq!(receipt.arrival, Arrival::Horizon { at: OBSERVE_AT });
                let grain = owner.state().grains()[0];
                assert_eq!(grain.position, POSITION);
                assert!((grain.stock - STOCK * (-rate * OBSERVE_AT).exp()).abs() < 1e-14);
                assert_inventory(&owner);
                errors.push(amount_error(owner.state().dissolved(), &reference));
            }
            for pair in errors.windows(2) {
                assert!(
                    (3.7..4.3).contains(&(pair[0] / pair[1])),
                    "N={cells}, rate={rate}, errors={errors:?}"
                );
            }
            assert!(
                errors[3] < 1e-5,
                "N={cells}, rate={rate}, errors={errors:?}"
            );
        }
    }
}

#[test]
fn suspension_reset_matches_the_threshold_model_and_exposes_early_release_error() {
    let rate = 2.0;
    let observed_at = 4.0;
    for cells in [15, 16] {
        let uninterrupted = spatial_ode(cells, rate, observed_at, observed_at);
        let remaining = STOCK * (-rate * observed_at).exp();
        for residual in [0.1, 0.03, 0.01] {
            let crossing = (STOCK / residual).ln() / rate;
            let mut exact_cutoff = spatial_ode(cells, rate, crossing, observed_at);
            let impulse = residual_field(cells, residual, observed_at - crossing);
            for (cell, deposit) in exact_cutoff.iter_mut().zip(impulse) {
                *cell += deposit;
            }
            assert!((exact_cutoff.iter().sum::<f64>() - (1.0 + STOCK)).abs() < 1e-13);
            // Both tail evolutions are positive and conservative. Include the
            // uninterrupted grain's remaining stock in the augmented error.
            let policy_error = amount_error(&exact_cutoff, &uninterrupted) + remaining;
            assert!(policy_error <= 2.0 * residual + 1e-13);
            let mut numerical_errors = Vec::new();
            for steps in [256, 512, 1024] {
                let mut owner = suspension(cells, rate, residual, observed_at / f64::from(steps));
                let mut work = SubstepBudget::new(2_000);
                let (_, receipt) = owner
                    .prepare_until(observed_at, &mut work)
                    .unwrap()
                    .commit();
                let Arrival::Event {
                    at, grain, bracket, ..
                } = receipt.arrival
                else {
                    panic!("expected the residual crossing");
                };
                assert!((at - crossing).abs() < 2e-12);
                assert!(bracket.hi - bracket.lo <= 1e-12);
                let (_, reset) = owner.prepare_extinguish(grain).unwrap().commit();
                assert!((reset.residual - residual).abs() < 1e-12);
                assert_eq!(reset.position, POSITION);
                owner
                    .prepare_until(observed_at, &mut work)
                    .unwrap()
                    .commit();
                assert!(owner.state().grains().is_empty());
                assert_eq!(owner.marking(), &[0]);
                assert_eq!(owner.remaining_actions(), 0);
                assert_inventory(&owner);
                numerical_errors.push(amount_error(owner.state().dissolved(), &exact_cutoff));
            }
            assert!(
                numerical_errors.windows(2).all(|pair| pair[1] < pair[0]),
                "errors={numerical_errors:?}"
            );
            assert!(numerical_errors[2] < 1e-6, "errors={numerical_errors:?}");
            assert!(
                policy_error > 100.0 * numerical_errors[2],
                "policy={policy_error}, numerical={numerical_errors:?}"
            );
        }
    }
}

#[test]
fn source_timing_converges_to_the_independent_duhamel_ode() {
    for cells in [15, 16] {
        // Include coincident reaction and first-mode diffusion decay rates.
        let resonance = 4.0 * DIFFUSIVITY / (1.0 / cells as f64).powi(2)
            * (TAU / (2.0 * cells as f64)).sin().powi(2);
        for rate in [0.7, resonance] {
            let reference = spatial_ode(cells, rate, EMIT_UNTIL, OBSERVE_AT);
            assert!((reference.iter().sum::<f64>() - 1.0 - released(rate)).abs() < 1e-13);
            let errors: Vec<_> = [8, 16, 32, 64]
                .into_iter()
                .map(|pulses| amount_error(&pulse_train(cells, 0.0, rate, pulses), &reference))
                .collect();
            for pair in errors.windows(2) {
                let ratio = pair[0] / pair[1];
                assert!(
                    (3.8..4.2).contains(&ratio),
                    "N={cells}, rate={rate}, errors={errors:?}"
                );
            }
            assert!(
                errors[3] < 1e-6,
                "N={cells}, rate={rate}, errors={errors:?}"
            );
        }
    }
}

#[test]
fn continuous_source_bridge_converges_to_continuum_cell_amounts() {
    let rate = 0.7;
    // Every emission diffuses for at least 0.5 s. The omitted amount tail is
    // bounded by that of STOCK released at EMIT_UNTIL, below 1e-300 mol.
    for (velocity, order) in [(0.0, 3.5..4.5), (-0.25, 1.7..2.3), (0.25, 1.7..2.3)] {
        let errors: Vec<_> = [16, 32, 64, 128]
            .into_iter()
            .map(|cells| {
                let coarse_time = pulse_train(cells, velocity, rate, 128);
                let fine_time = pulse_train(cells, velocity, rate, 256);
                let reference = continuum(cells, velocity, rate);
                let spatial_error = amount_error(&fine_time, &reference);
                let temporal_difference = amount_error(&fine_time, &coarse_time);
                assert!(
                    temporal_difference < 0.01 * spatial_error,
                    "N={cells}, v={velocity}, time={temporal_difference}, space={spatial_error}"
                );
                spatial_error
            })
            .collect();
        for pair in errors.windows(2) {
            let ratio = pair[0] / pair[1];
            assert!(order.contains(&ratio), "v={velocity}, errors={errors:?}");
        }
        assert!(errors[3] < 0.002, "v={velocity}, errors={errors:?}");
    }
}
