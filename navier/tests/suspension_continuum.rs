use std::f64::consts::{PI, TAU};

use navier::{
    hybrid::{
        DelayBudget, MassTolerance,
        suspension::{
            Arrival, Fluid, Grain, GrainId, Kinetics, Model, Regime, Sherwood, Solid, Stepping,
            SubstepBudget, Suspension,
        },
    },
    periodic::PeriodicTransport,
};

const DIFFUSIVITY: f64 = 0.1;
const INITIAL_STOCK: f64 = 2.0;
const FLOOR: f64 = 0.05;
const HORIZON: f64 = 1.0;
const RADIUS_SCALE: f64 = 0.01;
const PROBE_TIMES: [f64; 3] = [0.25, 0.5, HORIZON];

// L = A_c = c_sat = 1. The integrated periodic self-kernel is
// t + 1/(12D) - sum_{k>=1} exp(-D (2pi k)^2 t)/(2pi^2 D k^2).
// The Bernoulli term sums the entire zero-lag Fourier tail analytically.
fn integrated_heat(time: f64, modes: u32) -> f64 {
    assert!(time >= 0.0 && time.is_finite() && modes > 0);
    if time == 0.0 {
        return 0.0;
    }
    let tail_bound = (-DIFFUSIVITY * (TAU * f64::from(modes)).powi(2) * time).exp()
        / (2.0 * PI.powi(2) * DIFFUSIVITY * f64::from(modes));
    assert!(tail_bound < 1e-15, "unresolved heat series: {tail_bound}");
    time + 1.0 / (12.0 * DIFFUSIVITY)
        - (1..=modes)
            .map(|k| {
                let decay = DIFFUSIVITY * (TAU * f64::from(k)).powi(2);
                2.0 * (-decay * time).exp() / decay
            })
            .sum::<f64>()
}

fn heat_bins(steps: u32, modes: u32) -> Vec<f64> {
    assert!((1..=8192).contains(&steps));
    let step = HORIZON / f64::from(steps);
    let mut previous = 0.0;
    (1..=steps)
        .map(|index| {
            let next = integrated_heat(f64::from(index) * step, modes);
            let bin = next - previous;
            assert!(bin.is_finite() && bin > 0.0);
            previous = next;
            bin
        })
        .collect()
}

#[derive(Clone, Copy, Debug)]
struct Endpoint {
    stock: f64,
    sample: f64,
    // Fixed physical Fourier observations, rotated to the grain position.
    moments: [(f64, f64); 2],
}

#[derive(Clone, Copy, Debug)]
struct Probes([Endpoint; 3]);

#[derive(Clone, Copy)]
enum Conductance {
    Constant,
    Shrinking,
}

impl Conductance {
    fn at(self, stock: f64) -> f64 {
        match self {
            Self::Constant => 1.0,
            Self::Shrinking => stock.cbrt(),
        }
    }
}

// Implicit constant-rate product integration of c(t) = integral K(t-u) q(u) du,
// q(t) = s(t)^(1/3) (1-c(t))_+, s(t) = s0 - integral q(u) du.
// No finite-grid operator, production stencil, kinetics or split flow is used.
fn feedback(bins: &[f64], conductance: Conductance) -> Probes {
    assert!(!bins.is_empty() && bins.len() <= 8192 && bins.len().is_multiple_of(4));
    assert!(bins.iter().all(|bin| bin.is_finite() && *bin > 0.0));
    let step = HORIZON / bins.len() as f64;
    let mut rates = Vec::with_capacity(bins.len());
    let mut stock = INITIAL_STOCK;
    let mut probes = Vec::with_capacity(PROBE_TIMES.len());
    let mut moments = [(0.0, 0.0); 2];
    for index in 0..bins.len() {
        let history: f64 = rates
            .iter()
            .rev()
            .zip(&bins[1..=index])
            .map(|(rate, weight)| rate * weight)
            .sum();
        let residual = |rate: f64| {
            let next = stock - step * rate;
            assert!(next >= FLOOR);
            rate - conductance.at(next) * (1.0 - history - bins[0] * rate).max(0.0)
        };
        let mut lo = 0.0;
        let mut hi = ((stock - FLOOR) / step).min(conductance.at(stock) * (1.0 - history).max(0.0));
        assert!(residual(lo) <= 0.0 && residual(hi) >= 0.0);
        for _ in 0..64 {
            let mid = lo + (hi - lo) / 2.0;
            if mid == lo || mid == hi {
                break;
            }
            if residual(mid) < 0.0 {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let rate = lo + (hi - lo) / 2.0;
        assert!(residual(rate).abs() < 1e-14);
        rates.push(rate);
        stock -= step * rate;
        let sample = history + bins[0] * rate;
        assert!(stock > FLOOR && (0.0..1.0).contains(&sample));
        for (index, moment) in moments.iter_mut().enumerate() {
            let decay = DIFFUSIVITY * (TAU * (index + 1) as f64).powi(2);
            moment.0 = (-decay * step).exp() * moment.0 + rate * -(-decay * step).exp_m1() / decay;
        }
        if [bins.len() / 4, bins.len() / 2, bins.len()].contains(&(index + 1)) {
            probes.push(Endpoint {
                stock,
                sample,
                moments,
            });
        }
    }
    assert!((stock + step * rates.iter().sum::<f64>() - INITIAL_STOCK).abs() < 2e-13);
    Probes(probes.try_into().unwrap())
}

fn continuum(steps: u32, modes: u32) -> Probes {
    feedback(&heat_bins(steps, modes), Conductance::Shrinking)
}

fn production(cells: u32, steps: u32, position: f64) -> Probes {
    let width = 1.0 / f64::from(cells);
    let model = Model::new(
        PeriodicTransport::new(cells as usize, 1.0, DIFFUSIVITY, 0.0).unwrap(),
        1.0,
        Solid::new(4.0 * PI * RADIUS_SCALE.powi(3) / 3.0, 1.0).unwrap(),
        Fluid::new(1.0, 1.0, 0.0, 300.0).unwrap(),
        FLOOR,
        Stepping {
            max_substep: HORIZON / f64::from(steps),
            max_cell_fraction: 0.5,
            event_time_tolerance: 1e-12,
            max_event_iterations: 64,
        },
    )
    .unwrap();
    let mut owner = Suspension::new(
        model,
        Regime {
            max_particle_reynolds: 0.0,
            max_radius_ratio: 0.1,
            // Manufactured stationary comparison; Brownian motion is excluded.
            min_brownian_peclet: 0.0,
        },
        vec![0.0; cells as usize],
        vec![(
            Grain {
                id: GrainId::new(0).unwrap(),
                position,
                stock: INITIAL_STOCK,
            },
            Kinetics::MassTransfer {
                diffusivity: 1.0 / (4.0 * PI * RADIUS_SCALE),
                saturation: 1.0,
                surface_rate: None,
                sherwood: Sherwood::Stagnant,
            },
        )],
        1,
        DelayBudget {
            attempts: 3,
            accepted: 3,
        },
        MassTolerance {
            absolute: 1e-12,
            relative: 1e-12,
        },
    )
    .unwrap();
    let mut probes = Vec::with_capacity(PROBE_TIMES.len());
    let mut work = SubstepBudget::new(100_000);
    for time in PROBE_TIMES {
        let (_, receipt) = owner.prepare_until(time, &mut work).unwrap().commit();
        assert!(matches!(receipt.arrival, Arrival::Horizon { at } if at == time));
        assert_eq!(receipt.halvings, 0);
        let state = owner.state();
        assert_eq!(state.grains()[0].position, position);
        assert!((state.total_salt() - INITIAL_STOCK).abs() < 2e-12);
        assert!(state.dissolved().iter().all(|amount| *amount >= 0.0));
        let coordinate = position / width;
        let left = coordinate.floor() as usize;
        let fraction = coordinate - coordinate.floor();
        let sample = ((1.0 - fraction) * state.dissolved()[left]
            + fraction * state.dissolved()[(left + 1) % cells as usize])
            / width;
        let moments = std::array::from_fn(|k| {
            let wave = TAU * (k + 1) as f64;
            let argument = wave * width / 2.0;
            let cell_average = argument.sin() / argument;
            state.dissolved().iter().enumerate().fold(
                (0.0, 0.0),
                |(real, imaginary), (j, amount)| {
                    let angle = wave * (j as f64 * width - position);
                    (
                        real + cell_average * amount * angle.cos(),
                        imaginary - cell_average * amount * angle.sin(),
                    )
                },
            )
        });
        assert!(state.grains()[0].stock > FLOOR);
        probes.push(Endpoint {
            stock: state.grains()[0].stock,
            sample,
            moments,
        });
    }
    Probes(probes.try_into().unwrap())
}

impl Probes {
    fn errors(self, other: Self) -> [f64; 4] {
        self.0
            .into_iter()
            .zip(other.0)
            .fold([0.0; 4], |maxima, (a, b)| {
                let errors = a.errors(b);
                std::array::from_fn(|k| maxima[k].max(errors[k]))
            })
    }
}

impl Endpoint {
    // Stock (mol), point concentration (mol/m^3), two Fourier amounts (mol).
    fn errors(self, other: Self) -> [f64; 4] {
        [
            (self.stock - other.stock).abs(),
            (self.sample - other.sample).abs(),
            (self.moments[0].0 - other.moments[0].0).hypot(self.moments[0].1 - other.moments[0].1),
            (self.moments[1].0 - other.moments[1].0).hypot(self.moments[1].1 - other.moments[1].1),
        ]
    }
}

#[test]
fn integrated_kernel_retains_the_short_lag_and_mean_mode() {
    for steps in [2048, 4096, 8192] {
        let bins = heat_bins(steps, 256);
        let refined = heat_bins(steps, 512);
        assert!(bins.iter().zip(refined).all(|(a, b)| (a - b).abs() < 2e-15));
        let short_lag = (HORIZON / f64::from(steps) / (PI * DIFFUSIVITY)).sqrt();
        assert!((bins[0] - short_lag).abs() < 2e-15);
        assert!((bins.iter().sum::<f64>() - integrated_heat(HORIZON, 256)).abs() < 2e-15);
    }
    assert!((integrated_heat(16.0, 256) - 16.0 - 1.0 / (12.0 * DIFFUSIVITY)).abs() < 2e-15);
}

#[test]
fn stationary_nonlinear_feedback_converges_under_separate_time_and_mesh_refinement() {
    let reference = continuum(8192, 256);
    let coarse_reference = continuum(4096, 256);
    let temporal = coarse_reference.errors(reference);
    let previous_temporal = continuum(2048, 256).errors(coarse_reference);
    for (coarse, fine) in previous_temporal.into_iter().zip(temporal) {
        assert!(
            fine < coarse / 1.5,
            "reference refinement: {coarse}, {fine}"
        );
    }
    for position in [0.317, 23.0 / 24.0] {
        let mut first = None;
        let mut final_endpoint = [f64::INFINITY; 4];
        let mut previous = [f64::INFINITY; 4];
        for cells in [16, 32, 64, 128] {
            let actual = production(cells, 256 * cells, position);
            let coarse = production(cells, 128 * cells, position);
            let production_temporal = coarse.errors(actual);
            let previous_temporal = production(cells, 64 * cells, position).errors(coarse);
            let spatial = actual.errors(reference);
            eprintln!(
                "x={position} cells={cells} errors={spatial:?}, time={production_temporal:?}, reference={temporal:?}"
            );
            for k in 0..4 {
                assert!(temporal[k] < spatial[k] / 20.0);
                assert!(production_temporal[k] < spatial[k] / 20.0);
                assert!(production_temporal[k] < previous_temporal[k] / 3.0);
            }
            assert!(spatial[0] < previous[0]);
            first.get_or_insert(spatial);
            previous = spatial;
            final_endpoint = actual.0[2].errors(reference.0[2]);
        }
        for (error, coarse) in previous.into_iter().zip(first.unwrap()) {
            assert!(error < coarse);
        }
        for (error, limit) in previous.into_iter().zip([0.005, 0.005, 0.002, 0.0005]) {
            assert!(
                error < limit,
                "finest spatial error {error} exceeds {limit}"
            );
        }
        for (error, limit) in final_endpoint
            .into_iter()
            .zip([0.005, 0.005, 0.001, 0.0005])
        {
            assert!(error < limit);
        }
    }
}

// erfcx(z) = 2/sqrt(pi) integral_0^infinity exp(-u^2-2zu) du.
// For z >= 0 the omitted tail after eight is below exp(-64)/(8 sqrt(pi)).
fn scaled_erfc(z: f64, panels: u32) -> f64 {
    assert!(z >= 0.0 && panels > 0 && panels.is_multiple_of(2));
    let step = 8.0 / f64::from(panels);
    let value = |u: f64| (-u * u - 2.0 * z * u).exp();
    let interior: f64 = (1..panels)
        .map(|i| (if i % 2 == 0 { 2.0 } else { 4.0 }) * value(f64::from(i) * step))
        .sum();
    2.0 / PI.sqrt() * step / 3.0 * (value(0.0) + interior + value(8.0))
}

#[test]
fn product_integration_converges_to_the_independent_abel_solution() {
    let b = 1.0 / (2.0 * DIFFUSIVITY.sqrt());
    let rate = scaled_erfc(b * HORIZON.sqrt(), 8192);
    let coarse_rate = scaled_erfc(b * HORIZON.sqrt(), 4096);
    assert!((coarse_rate - rate).abs() < 1e-11);
    let stock = INITIAL_STOCK - (rate - 1.0) / b.powi(2) - 2.0 * HORIZON.sqrt() / (b * PI.sqrt());
    let mut previous = [f64::INFINITY; 2];
    for steps in [1024, 2048, 4096, 8192] {
        let primitive =
            |j: u32| (f64::from(j) / f64::from(steps) * HORIZON / (PI * DIFFUSIVITY)).sqrt();
        let bins: Vec<_> = (0..steps)
            .map(|j| primitive(j + 1) - primitive(j))
            .collect();
        let actual = feedback(&bins, Conductance::Constant).0[2];
        let errors = [
            (actual.stock - stock).abs(),
            (1.0 - actual.sample - rate).abs(),
        ];
        for (fine, coarse) in errors.into_iter().zip(previous) {
            assert!(fine < coarse / 1.8);
        }
        previous = errors;
    }
    assert!(
        previous[0] < 5e-5 && previous[1] < 2e-5,
        "Abel errors: {previous:?}"
    );
}
