use std::{
    array,
    f64::consts::{PI, TAU},
};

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

const CELLS: usize = 32;
const DIFFUSIVITY: f64 = 0.002;
const MOLECULAR: f64 = 0.002;
const SURFACE: f64 = 0.004;

#[derive(Clone)]
struct State {
    amounts: [f64; CELLS],
    stocks: [f64; 2],
    // Unwrapped in the oracle; only interpolation and error measurement wrap.
    positions: [f64; 2],
}

#[derive(Clone, Copy)]
struct Case {
    positions: [f64; 2],
    direction: f64,
    saturation: f64,
    residual: f64,
}

impl Case {
    fn smooth() -> Self {
        Self {
            positions: [0.10, 0.11],
            direction: 1.0,
            saturation: 1.0,
            residual: 1e-4,
        }
    }

    fn initial(self) -> State {
        State {
            amounts: array::from_fn(|j| {
                (0.5 + 0.25 * (TAU * j as f64 / CELLS as f64).cos()) / CELLS as f64
            }),
            stocks: [0.02, 0.01],
            positions: self.positions,
        }
    }

    fn owner(self, step: f64) -> Suspension {
        let transport =
            PeriodicTransport::new(CELLS, 1.0, DIFFUSIVITY, self.direction * 0.05).unwrap();
        // C_s = 3/(4 pi), hence a = s^(1/3); Stokes slip = direction * 0.3 a^2.
        let solid = Solid::new(2.35 * 4.0 * PI / 3.0, 2.35).unwrap();
        let fluid = Fluid::new(1.0, 1.0, self.direction, 300.0).unwrap();
        let model = Model::new(
            transport,
            1.0,
            solid,
            fluid,
            self.residual,
            Stepping {
                max_substep: step,
                max_cell_fraction: 0.5,
                event_time_tolerance: 1e-12,
                max_event_iterations: 64,
            },
        )
        .unwrap();
        let initial = self.initial();
        let grains = (0..2)
            .map(|i| {
                (
                    Grain {
                        id: GrainId::new(i as u8).unwrap(),
                        position: initial.positions[i],
                        stock: initial.stocks[i],
                    },
                    Kinetics::MassTransfer {
                        diffusivity: MOLECULAR,
                        saturation: self.saturation,
                        surface_rate: Some(SURFACE),
                        sherwood: Sherwood::CreepingFlow,
                    },
                )
            })
            .collect();
        Suspension::new(
            model,
            Regime {
                max_particle_reynolds: 1.0,
                max_radius_ratio: 2.0,
                min_brownian_peclet: 10.0,
            },
            initial.amounts.to_vec(),
            grains,
            2,
            DelayBudget {
                attempts: 1,
                accepted: 1,
            },
            MassTolerance {
                absolute: 1e-12,
                relative: 1e-12,
            },
        )
        .unwrap()
    }

    // Assemble shared face transfers and simultaneous grain sources directly.
    // No production RHS, stencil, rate, slip, FFT or split step is used here.
    fn rhs(self, state: &State) -> State {
        let width = 1.0 / CELLS as f64;
        let velocity = self.direction * 0.05;
        let mut derivative = State {
            amounts: [0.0; CELLS],
            stocks: [0.0; 2],
            positions: [0.0; 2],
        };
        for left in 0..CELLS {
            let right = (left + 1) % CELLS;
            let upwind = if velocity >= 0.0 {
                state.amounts[left]
            } else {
                state.amounts[right]
            };
            let flux = DIFFUSIVITY * (state.amounts[left] - state.amounts[right]) / width.powi(2)
                + velocity * upwind / width;
            derivative.amounts[left] -= flux;
            derivative.amounts[right] += flux;
        }
        for i in 0..2 {
            assert!(state.stocks[i] > 0.0);
            let coordinate = state.positions[i].rem_euclid(1.0) / width;
            let left = coordinate.floor() as usize % CELLS;
            let right = (left + 1) % CELLS;
            let fraction = coordinate - coordinate.floor();
            let concentration =
                ((1.0 - fraction) * state.amounts[left] + fraction * state.amounts[right]) / width;
            let radius = state.stocks[i].cbrt();
            let slip = self.direction * 0.3 * radius.powi(2);
            let sherwood = 1.0 + (1.0 + 2.0 * radius * slip.abs() / MOLECULAR).cbrt();
            let resistance = SURFACE.recip() + 2.0 * radius / (sherwood * MOLECULAR);
            let rate =
                4.0 * PI * radius.powi(2) * (self.saturation - concentration).max(0.0) / resistance;
            derivative.stocks[i] = -rate;
            derivative.positions[i] = velocity + slip;
            derivative.amounts[left] += (1.0 - fraction) * rate;
            derivative.amounts[right] += fraction * rate;
        }
        derivative
    }
}

impl State {
    fn add(&self, slope: &Self, scale: f64) -> Self {
        Self {
            amounts: array::from_fn(|i| self.amounts[i] + scale * slope.amounts[i]),
            stocks: array::from_fn(|i| self.stocks[i] + scale * slope.stocks[i]),
            positions: array::from_fn(|i| self.positions[i] + scale * slope.positions[i]),
        }
    }

    fn total(&self) -> f64 {
        self.amounts.iter().sum::<f64>() + self.stocks.iter().sum::<f64>()
    }
}

fn rk4(case: Case, state: &State, step: f64) -> State {
    let first = case.rhs(state);
    let second = case.rhs(&state.add(&first, step / 2.0));
    let third = case.rhs(&state.add(&second, step / 2.0));
    let fourth = case.rhs(&state.add(&third, step));
    state
        .add(&first, step / 6.0)
        .add(&second, step / 3.0)
        .add(&third, step / 3.0)
        .add(&fourth, step / 6.0)
}

struct Endpoint {
    time: f64,
    state: State,
    crossing: Option<usize>,
}

fn reference(case: Case, horizon: f64, steps: u32) -> Endpoint {
    let step = horizon / f64::from(steps);
    let mut state = case.initial();
    let initial_total = state.total();
    for index in 0..steps {
        let next = rk4(case, &state, step);
        assert!(
            next.amounts
                .iter()
                .all(|&amount| amount.is_finite() && amount >= 0.0)
        );
        assert!((next.total() - initial_total).abs() < 2e-13);
        let first = (0..2)
            .filter(|&i| next.stocks[i] <= case.residual)
            .map(|i| {
                (
                    i,
                    (state.stocks[i] - case.residual) / (state.stocks[i] - next.stocks[i]),
                )
            })
            .min_by(|a, b| a.1.total_cmp(&b.1));
        if let Some((grain, fraction)) = first {
            // Refine this linear root interpolation with the oracle time step.
            let blend = |a: f64, b: f64| a + fraction * (b - a);
            return Endpoint {
                time: (f64::from(index) + fraction) * step,
                state: State {
                    amounts: array::from_fn(|i| blend(state.amounts[i], next.amounts[i])),
                    stocks: array::from_fn(|i| blend(state.stocks[i], next.stocks[i])),
                    positions: array::from_fn(|i| blend(state.positions[i], next.positions[i])),
                },
                crossing: Some(grain),
            };
        }
        state = next;
    }
    Endpoint {
        time: horizon,
        state,
        crossing: None,
    }
}

fn production(case: Case, horizon: f64, steps: u32) -> Endpoint {
    let mut owner = case.owner(horizon / f64::from(steps));
    let (_, receipt) = owner
        .prepare_until(horizon, &mut SubstepBudget::new(100_000))
        .unwrap()
        .commit();
    let crossing = match receipt.arrival {
        Arrival::Horizon { at } => {
            assert_eq!(at, horizon);
            None
        }
        Arrival::Event { grain, bracket, .. } => {
            assert!(bracket.hi - bracket.lo <= 1e-12);
            assert!(bracket.stock_lo > case.residual && bracket.stock_hi <= case.residual);
            Some(usize::from(grain.get()))
        }
    };
    let actual = owner.state();
    let state = State {
        amounts: actual.dissolved().try_into().unwrap(),
        stocks: array::from_fn(|i| actual.grains()[i].stock),
        positions: array::from_fn(|i| actual.grains()[i].position),
    };
    assert!((state.total() - case.initial().total()).abs() < 1e-12);
    assert!(
        state
            .amounts
            .iter()
            .all(|&amount| amount.is_finite() && amount >= 0.0)
    );
    Endpoint {
        time: actual.time(),
        state,
        crossing,
    }
}

// Separate dimensioned metrics: field amount l1 (mol), stock l1 (mol),
// maximum circular position distance (m). No arbitrary joint weighting.
#[derive(Debug, Clone, Copy)]
struct Errors {
    field_moles: f64,
    stock_moles: f64,
    position_meters: f64,
}

impl Errors {
    fn scaled(self, factor: f64) -> Self {
        Self {
            field_moles: factor * self.field_moles,
            stock_moles: factor * self.stock_moles,
            position_meters: factor * self.position_meters,
        }
    }

    fn assert_below(self, bound: Self) {
        assert!(
            self.field_moles < bound.field_moles,
            "error={self:?}, bound={bound:?}"
        );
        assert!(
            self.stock_moles < bound.stock_moles,
            "error={self:?}, bound={bound:?}"
        );
        assert!(
            self.position_meters < bound.position_meters,
            "error={self:?}, bound={bound:?}"
        );
    }

    fn ratios(self, finer: Self) -> [f64; 3] {
        [
            self.field_moles / finer.field_moles,
            self.stock_moles / finer.stock_moles,
            self.position_meters / finer.position_meters,
        ]
    }
}

fn errors(actual: &State, expected: &State) -> Errors {
    let field = actual
        .amounts
        .iter()
        .zip(expected.amounts)
        .map(|(a, b)| (a - b).abs())
        .sum();
    let stock = actual
        .stocks
        .iter()
        .zip(expected.stocks)
        .map(|(a, b)| (a - b).abs())
        .sum();
    let position = actual
        .positions
        .iter()
        .zip(expected.positions)
        .map(|(a, b)| {
            let distance = (a - b).rem_euclid(1.0);
            distance.min(1.0 - distance)
        })
        .fold(0.0, f64::max);
    Errors {
        field_moles: field,
        stock_moles: stock,
        position_meters: position,
    }
}

#[test]
fn simultaneous_two_grain_flow_is_second_order_on_a_smooth_interval() {
    let case = Case::smooth();
    let horizon = 0.125;
    let coarse_reference = reference(case, horizon, 128);
    let fine_reference = reference(case, horizon, 256);
    assert!(fine_reference.crossing.is_none());
    let oracle_difference = errors(&coarse_reference.state, &fine_reference.state);
    let measured: Vec<_> = [4, 8, 16, 32]
        .into_iter()
        .map(|steps| {
            let endpoint = production(case, horizon, steps);
            assert!(endpoint.crossing.is_none());
            errors(&endpoint.state, &fine_reference.state)
        })
        .collect();
    oracle_difference.assert_below(measured[3].scaled(0.01));
    for pair in measured.windows(2) {
        for ratio in pair[0].ratios(pair[1]) {
            assert!(
                (3.7..4.3).contains(&ratio),
                "ratio={ratio}, errors={measured:?}"
            );
        }
    }
    measured[3].assert_below(Errors {
        field_moles: 1e-8,
        stock_moles: 1e-10,
        position_meters: 1e-10,
    });
}

#[test]
fn coupled_flow_tracks_seams_and_saturation_without_an_order_assumption() {
    for case in [
        Case {
            positions: [0.98, 0.97],
            ..Case::smooth()
        },
        Case {
            positions: [0.02, 0.03],
            direction: -1.0,
            ..Case::smooth()
        },
        Case {
            saturation: 0.68,
            ..Case::smooth()
        },
    ] {
        let coarse_reference = reference(case, 2.0, 8192);
        let fine_reference = reference(case, 2.0, 16384);
        assert!(fine_reference.crossing.is_none());
        if case.saturation < 1.0 {
            assert_eq!(
                reference(case, 0.125, 512).state.stocks,
                case.initial().stocks
            );
            assert!(
                fine_reference
                    .state
                    .stocks
                    .iter()
                    .zip(case.initial().stocks)
                    .all(|(&s, initial)| s < initial)
            );
        } else {
            assert!(
                fine_reference
                    .state
                    .positions
                    .iter()
                    .all(|&x| !(0.0..1.0).contains(&x))
            );
        }
        let coarse = production(case, 2.0, 128);
        let fine = production(case, 2.0, 256);
        assert!(coarse.crossing.is_none() && fine.crossing.is_none());
        let coarse_error = errors(&coarse.state, &fine_reference.state);
        let fine_error = errors(&fine.state, &fine_reference.state);
        let oracle_difference = errors(&coarse_reference.state, &fine_reference.state);
        oracle_difference.assert_below(fine_error.scaled(0.05));
        fine_error.assert_below(coarse_error);
        fine_error.assert_below(Errors {
            field_moles: 5e-8,
            stock_moles: 1e-8,
            position_meters: 5e-9,
        });
    }
}

#[test]
fn extinction_time_converges_to_the_unsplit_reference_crossing() {
    let case = Case {
        residual: 0.009,
        ..Case::smooth()
    };
    let coarse_reference = reference(case, 4.0, 16384);
    let fine_reference = reference(case, 4.0, 32768);
    assert_eq!(fine_reference.crossing, Some(1));
    let mut time_errors = Vec::new();
    let mut state_errors = Vec::new();
    for steps in [128, 256, 512] {
        let endpoint = production(case, 4.0, steps);
        assert_eq!(endpoint.crossing, fine_reference.crossing);
        time_errors.push((endpoint.time - fine_reference.time).abs());
        state_errors.push(errors(&endpoint.state, &fine_reference.state));
    }
    let oracle_difference = errors(&coarse_reference.state, &fine_reference.state);
    oracle_difference.assert_below(state_errors[2].scaled(0.05));
    state_errors[2].assert_below(Errors {
        field_moles: 2e-7,
        stock_moles: 1e-8,
        position_meters: 3e-7,
    });
    assert!((coarse_reference.time - fine_reference.time).abs() < time_errors[2] / 20.0);
    assert!(
        time_errors.windows(2).all(|pair| pair[1] < pair[0]),
        "errors={time_errors:?}"
    );
    assert!(time_errors[2] < 5e-6, "errors={time_errors:?}");
}
