//! Acceptance checks for the complete fluid and circuit step.

use std::num::NonZeroU32;

use mhd::{
    CouplingError, CouplingWorkspace, EnergyCheck, Error, PeriodicMhd3, StepBudget, StepLimits,
    TransverseTransfer,
    interop::{
        Axis3, Grid3, GridLimits, SolveError, SolveOptions, Stokes3Cancellation, Stokes3Error,
        Stokes3Limits,
    },
};
use proptest::prelude::*;

const SHAPE: [usize; 3] = [4; 3];
const CELLS: usize = 64;
const DENSITY: f64 = 2.0;
const VISCOSITY: f64 = 0.125;
const CONDUCTIVITY: f64 = 3.0;
const INDUCTION: [f64; 3] = [0.5, 1.0, -0.5];

fn model(induction: [f64; 3]) -> PeriodicMhd3 {
    model_with_lengths(induction, [4.0, 8.0, 12.0])
}

fn model_with_lengths(induction: [f64; 3], lengths: [f64; 3]) -> PeriodicMhd3 {
    let grid = Grid3::new(
        SHAPE,
        lengths,
        GridLimits {
            cells: CELLS,
            faces: 3 * CELLS,
        },
    )
    .unwrap();
    PeriodicMhd3::new(
        grid,
        DENSITY,
        VISCOSITY,
        &[CONDUCTIVITY; 3 * CELLS],
        induction,
    )
    .unwrap()
}

fn limits() -> StepLimits {
    StepLimits::new(
        Stokes3Limits {
            workspace_values: 100_000,
            momentum: 1e-12,
            divergence: 1e-12,
            velocity_imaginary: 1e-12,
            pressure_imaginary: 1e-12,
            work_balance: 1e-9,
        },
        SolveOptions {
            tolerance_amperes: 1e-12,
            max_iterations: 200,
        },
        NonZeroU32::new(40).unwrap(),
        1e-9,
    )
    .unwrap()
}

#[test]
fn explicit_limits_refuse_invalid_tolerances_before_a_solve() {
    let valid = limits();
    let fluid = valid.fluid;
    for invalid in [
        -f64::from_bits(1),
        f64::NEG_INFINITY,
        f64::NAN,
        f64::INFINITY,
    ] {
        for candidate in [
            Stokes3Limits {
                momentum: invalid,
                ..fluid
            },
            Stokes3Limits {
                divergence: invalid,
                ..fluid
            },
            Stokes3Limits {
                velocity_imaginary: invalid,
                ..fluid
            },
            Stokes3Limits {
                pressure_imaginary: invalid,
                ..fluid
            },
            Stokes3Limits {
                work_balance: invalid,
                ..fluid
            },
        ] {
            assert!(matches!(
                StepLimits::new(candidate, valid.electric, NonZeroU32::MIN, 0.0),
                Err(Error::Limits)
            ));
        }
        let electric = SolveOptions {
            tolerance_amperes: invalid,
            ..valid.electric
        };
        for (solver, energy) in [(electric, 0.0), (valid.electric, invalid)] {
            assert!(matches!(
                StepLimits::new(fluid, solver, NonZeroU32::MIN, energy),
                Err(Error::Limits)
            ));
        }
    }
}

#[test]
fn exact_zero_tolerances_are_valid_limits() {
    let valid = limits();
    for zero in [0.0, -0.0] {
        let fluid = Stokes3Limits {
            momentum: zero,
            divergence: zero,
            velocity_imaginary: zero,
            pressure_imaginary: zero,
            work_balance: zero,
            ..valid.fluid
        };
        let electric = SolveOptions {
            tolerance_amperes: zero,
            ..valid.electric
        };
        StepLimits::new(fluid, electric, NonZeroU32::MIN, zero).unwrap();
    }
}

fn shear(grid: &Grid3) -> Vec<f64> {
    grid.faces()
        .map(|face| match face.axis() {
            Axis3::X => phase(grid, face.tail()),
            Axis3::Y | Axis3::Z => 0.0,
        })
        .collect()
}

fn phase(grid: &Grid3, cell: usize) -> f64 {
    [1.0, 0.0, -1.0, 0.0][grid.coordinates(cell).unwrap()[1]]
}

fn shear_rate(by: f64) -> f64 {
    // The second difference of the quarter-wave is -2/dy² times the mode.
    VISCOSITY * 2.0 / 2.0_f64.powi(2) + CONDUCTIVITY * by.powi(2) / DENSITY
}

fn near(actual: f64, expected: f64, tolerance: f64) {
    assert!(
        (actual - expected).abs() <= tolerance,
        "{actual:.17e} != {expected:.17e}"
    );
}

#[test]
fn implicit_shear_matches_the_discrete_mode_and_deposits_endpoint_heat() {
    let model = model(INDUCTION);
    let grid = model.grid();
    let initial = shear(grid);
    let limits = limits();
    let timestep = 0.0625;
    let rate = shear_rate(INDUCTION[1]);
    let mut state = model.state(initial.clone(), 0.0, 0.0).unwrap();

    for step in 1..=3 {
        let mut budget = StepBudget::new(1_000_000);
        let receipt = state.advance(timestep, limits, &mut budget).unwrap();
        let amplitude = (1.0 + timestep * rate).powi(-(step as i32));
        assert_eq!(state.step(), step);
        assert_eq!(receipt.step(), step);
        assert_eq!(receipt.source_time(), (step - 1) as f64 * timestep);
        assert_eq!(state.time(), step as f64 * timestep);
        assert_eq!(receipt.endpoint_time(), state.time());
        assert!(receipt.coupling_iterations() > 1);
        assert!(budget.remaining() < 1_000_000);
        assert!(receipt.max_momentum_residual() <= limits.fluid.momentum);
        assert!(receipt.max_divergence() <= limits.fluid.divergence);
        assert!(receipt.electric().max_residual_amperes() <= limits.electric.tolerance_amperes);
        assert!(receipt.electric().iterations() > 0);
        assert_eq!(receipt.electric().gauge_cells(), &[0]);
        assert_eq!(receipt.electric().cell_potential()[0], 0.0);
        assert_eq!(state.pressure()[0], 0.0);
        assert!(
            state
                .pressure()
                .iter()
                .any(|pressure| pressure.abs() > 1e-3)
        );

        for (&velocity, &base) in state.velocity().iter().zip(&initial) {
            near(velocity, amplitude * base, 1e-12);
        }
        let [dx, dy, _] = grid.spacing();
        for (face, current) in grid.faces().zip(receipt.electric().currents().faces()) {
            let expected = if face.axis() == Axis3::Z {
                CONDUCTIVITY * amplitude * phase(grid, face.tail()) * INDUCTION[1] * dx * dy
            } else {
                0.0
            };
            near(current.current(), expected, 1e-11);
        }
        for (cell, heat) in receipt.cell_ohmic_heat().iter().enumerate() {
            let drive = amplitude * phase(grid, cell) * INDUCTION[1];
            let expected = timestep * grid.cell_volume() * CONDUCTIVITY * drive * drive;
            near(*heat, expected, 1e-12);
        }
        let work = receipt.energy();
        assert!(work.kinetic_after() < work.kinetic_before());
        assert!(work.viscous_dissipation() > 0.0);
        assert!(work.temporal_dissipation() > 0.0);
        near(work.ohmic_heat(), work.circuit_heat(), 1e-12);
        near(work.native_force_work(), work.lorentz_work(), 1e-12);
        near(work.lorentz_work(), -work.ohmic_heat(), 1e-12);
        near(work.balance(), 0.0, 1e-10);
    }
}

fn transverse_shear(grid: &Grid3, x_signs: [f64; 4]) -> Vec<f64> {
    grid.faces()
        .map(|face| {
            if face.axis() == Axis3::Z {
                x_signs[grid.coordinates(face.tail()).unwrap()[0]] * phase(grid, face.tail())
            } else {
                0.0
            }
        })
        .collect()
}

#[test]
fn quadratic_transfer_recovers_projected_nyquist_loss_and_endpoint_heat() {
    let model = model_with_lengths([0.0, 1.0, 0.0], [4.0; 3]);
    assert_eq!(model.transverse_transfer(), TransverseTransfer::Midpoint);
    let model = model.with_transverse_transfer(TransverseTransfer::OrientedQuadratic);
    let initial = transverse_shear(model.grid(), [1.0, -1.0, 1.0, -1.0]);
    let mut state = model.state(initial.clone(), 0.0, 0.0).unwrap();
    let receipt = state
        .advance(1.0 / 16.0, limits(), &mut StepBudget::new(1_000_000))
        .unwrap();
    // ResolvedShear.sample_step and checkerboard give normalized loss 1/12.
    let amplitude = 128.0 / 135.0;
    for (&velocity, base) in state.velocity().iter().zip(initial) {
        near(velocity, base * amplitude, 1e-12);
    }
    let heat = 0.5 * amplitude * amplitude;
    near(receipt.energy().ohmic_heat(), heat, 1e-12);
    near(receipt.cell_ohmic_heat().iter().sum(), heat, 1e-12);
    near(receipt.energy().balance(), 0.0, 1e-11);
    assert!(receipt.max_momentum_residual() <= limits().fluid.momentum);
}

#[test]
fn nyquist_shear_has_zero_magnetic_loss_even_with_a_closed_energy_ledger() {
    let magnetic = model_with_lengths([0.0, 1.0, 0.0], [4.0; 3]);
    let viscous = model_with_lengths([0.0; 3], [4.0; 3]);
    let grid = magnetic.grid();
    let timestep = 1.0 / 16.0;
    let nyquist = transverse_shear(grid, [1.0, -1.0, 1.0, -1.0]);
    let mut with_field = magnetic.state(nyquist.clone(), 0.0, 0.0).unwrap();
    let mut without_field = viscous.state(nyquist.clone(), 0.0, 0.0).unwrap();
    let receipt = with_field
        .advance(timestep, limits(), &mut StepBudget::new(1_000_000))
        .unwrap();
    without_field
        .advance(timestep, limits(), &mut StepBudget::new(1_000_000))
        .unwrap();

    assert_eq!(with_field.velocity(), without_field.velocity());
    assert!(
        receipt
            .electric()
            .currents()
            .faces()
            .iter()
            .all(|face| face.current() == 0.0)
    );
    assert_eq!(receipt.energy().ohmic_heat(), 0.0);
    assert!(receipt.energy().viscous_dissipation() > 0.0);
    near(receipt.energy().balance(), 0.0, 1e-12);
    for (&velocity, base) in with_field.velocity().iter().zip(nyquist) {
        near(velocity, base * (64.0 / 67.0), 1e-12);
    }

    let mut control = magnetic
        .state(transverse_shear(grid, [1.0; 4]), 0.0, 0.0)
        .unwrap();
    let receipt = control
        .advance(timestep, limits(), &mut StepBudget::new(1_000_000))
        .unwrap();
    let max_current = receipt
        .electric()
        .currents()
        .faces()
        .iter()
        .map(|face| face.current().abs())
        .fold(0.0, f64::max);
    near(max_current, 192.0 / 71.0, 1e-12);
    near(receipt.energy().ohmic_heat(), 24576.0 / 5041.0, 1e-11);
}

#[test]
fn refused_electric_fluid_and_coupled_trials_preserve_the_installed_state() {
    let model = model(INDUCTION);
    let limits = limits();
    let mut state = model.state(shear(model.grid()), 0.0, 0.0).unwrap();
    state
        .advance(0.0625, limits, &mut StepBudget::new(1_000_000))
        .unwrap();
    let velocity = state.velocity().to_vec();
    let pressure = state.pressure().to_vec();

    let mut short = limits;
    short.electric.max_iterations = 0;
    assert!(matches!(
        state.advance(0.0625, short, &mut StepBudget::new(1_000_000)),
        Err(Error::Potential(SolveError::Nonconvergence {
            iterations: 0,
            ..
        }))
    ));
    assert!(matches!(
        state.advance(0.0625, limits, &mut StepBudget::new(1)),
        Err(Error::Fluid(Stokes3Error::Work))
    ));

    short = limits;
    short.coupling_iterations = NonZeroU32::MIN;
    let mut budget = StepBudget::new(1_000_000);
    assert!(matches!(
        state.advance(0.0625, short, &mut budget),
        Err(Error::Coupling { iterations: 1, .. })
    ));
    assert!(budget.remaining() < 1_000_000);

    short.fluid.momentum = 1.0;
    assert!(matches!(
        state.advance(0.0625, short, &mut budget),
        Err(Error::Energy {
            check: EnergyCheck::Step,
            ..
        })
    ));

    let cancellation = Stokes3Cancellation::default();
    cancellation.cancel();
    let mut cancelled = StepBudget::with_cancellation(1_000_000, cancellation);
    assert!(matches!(
        state.advance(0.0625, limits, &mut cancelled),
        Err(Error::Fluid(Stokes3Error::Cancelled))
    ));
    assert_eq!(cancelled.remaining(), 1_000_000);

    assert_eq!(state.step(), 1);
    assert_eq!(state.time(), 0.0625);
    assert_eq!(state.velocity(), velocity);
    assert_eq!(state.pressure(), pressure);
    let retry = state.advance(0.03125, limits, &mut budget).unwrap();
    assert_eq!(retry.step(), 2);
    assert_eq!(retry.source_time(), 0.0625);
    assert_eq!(retry.endpoint_time(), 0.09375);
}

#[test]
fn source_and_step_admission_refuse_invalid_data_before_work() {
    let model = model(INDUCTION);
    let mut divergent = shear(model.grid());
    divergent[0] += 1.0;
    assert!(matches!(
        model.state(divergent, 0.0, 0.0),
        Err(Error::SourceDivergence { .. })
    ));

    let mut state = model.state(shear(model.grid()), 1.0, 0.0).unwrap();
    let mut budget = StepBudget::new(1_000);
    let mut invalid = limits();
    invalid.energy_joules = f64::NAN;
    assert!(matches!(
        state.advance(0.0625, invalid, &mut budget),
        Err(Error::Limits)
    ));
    for timestep in [0.0, -0.0625, f64::NAN, f64::INFINITY, f64::EPSILON / 4.0] {
        assert!(matches!(
            state.advance(timestep, limits(), &mut budget),
            Err(Error::Fluid(Stokes3Error::Time))
        ));
    }
    assert_eq!(budget.remaining(), 1_000);
    assert_eq!(state.step(), 0);
    assert_eq!(state.time(), 1.0);
}

#[test]
fn zero_induction_recovers_the_native_viscous_step() {
    let model = model([0.0; 3]);
    let initial = shear(model.grid());
    let mut state = model.state(initial.clone(), 0.0, 0.0).unwrap();
    let timestep = 0.0625;
    let mut limits = limits();
    limits.electric.max_iterations = 0;
    let receipt = state
        .advance(timestep, limits, &mut StepBudget::new(1_000_000))
        .unwrap();
    assert_eq!(receipt.coupling_iterations(), 1);
    assert_eq!(receipt.energy().ohmic_heat(), 0.0);
    assert_eq!(receipt.energy().native_force_work(), 0.0);
    assert!(receipt.cell_ohmic_heat().iter().all(|&heat| heat == 0.0));
    for (&value, base) in state.velocity().iter().zip(initial) {
        near(value, base / (1.0 + timestep * shear_rate(0.0)), 1e-12);
    }
}

#[test]
fn kinetic_balance_resolves_shear_loss_beneath_a_large_parallel_mean() {
    let model = model([0.0, 1.0, 0.0]);
    let grid = model.grid();
    let mean = 1_073_741_824.0;
    let initial = grid
        .faces()
        .map(|face| match face.axis() {
            Axis3::X => phase(grid, face.tail()),
            Axis3::Y => mean,
            Axis3::Z => 0.0,
        })
        .collect();
    let mut state = model.state(initial, 0.0, 0.0).unwrap();
    let timestep = 0.0625;
    let receipt = state
        .advance(timestep, limits(), &mut StepBudget::new(1_000_000))
        .unwrap();
    let expected = 1.0 / (1.0 + timestep * shear_rate(1.0));
    near(state.velocity()[0], expected, 1e-12);
    assert_eq!(
        state.velocity()[grid.face_index(0, Axis3::Y).unwrap()],
        mean
    );
    assert_eq!(
        receipt.energy().kinetic_before(),
        receipt.energy().kinetic_after()
    );
    assert!(receipt.energy().ohmic_heat() > 1.0);
    near(receipt.energy().balance(), 0.0, 1e-10);
}

#[test]
fn varying_conductivity_closes_the_current_through_periodic_layers() {
    let grid = Grid3::new(
        SHAPE,
        [4.0, 8.0, 12.0],
        GridLimits {
            cells: CELLS,
            faces: 3 * CELLS,
        },
    )
    .unwrap();
    let layer_conductivity = [1.0_f64, 2.0, 4.0, 4.0];
    let conductivity: Vec<_> = grid
        .faces()
        .map(|face| {
            if face.axis() == Axis3::Z {
                layer_conductivity[grid.coordinates(face.tail()).unwrap()[2]]
            } else {
                CONDUCTIVITY
            }
        })
        .collect();
    let initial = grid
        .faces()
        .map(|face| if face.axis() == Axis3::X { 1.0 } else { 0.0 })
        .collect();
    let model =
        PeriodicMhd3::new(grid, DENSITY, VISCOSITY, &conductivity, [0.0, 1.0, 0.0]).unwrap();
    let mut state = model.state(initial, 0.0, 0.0).unwrap();
    let timestep = 0.0625;
    let receipt = state
        .advance(timestep, limits(), &mut StepBudget::new(1_000_000))
        .unwrap();

    // Each Z column is a series circuit with zero net potential drop.
    let resistances = layer_conductivity.map(f64::recip);
    let effective_conductivity = 4.0 / resistances.iter().sum::<f64>();
    let velocity = 1.0 / (1.0 + timestep * effective_conductivity / DENSITY);
    let grid = model.grid();
    let [dx, dy, _] = grid.spacing();
    let current_density = velocity * effective_conductivity;
    for (index, (face, current)) in grid
        .faces()
        .zip(receipt.electric().currents().faces())
        .enumerate()
    {
        let expected_current = if face.axis() == Axis3::Z {
            current_density * dx * dy
        } else {
            0.0
        };
        let expected_velocity = if face.axis() == Axis3::X {
            velocity
        } else {
            0.0
        };
        near(current.current(), expected_current, 1e-11);
        near(state.velocity()[index], expected_velocity, 1e-12);
    }
    for (cell, heat) in receipt.cell_ohmic_heat().iter().enumerate() {
        let z = grid.coordinates(cell).unwrap()[2];
        let mean_resistance = (resistances[z] + resistances[(z + 3) % 4]) / 2.0;
        let expected = timestep * grid.cell_volume() * current_density.powi(2) * mean_resistance;
        near(*heat, expected, 1e-12);
    }
    assert!(receipt.electric().iterations() > 0);
    near(receipt.energy().balance(), 0.0, 1e-10);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    #[test]
    fn shear_decay_depends_on_the_squared_transverse_field(
        field_ticks in (-8_i32..=8).prop_filter("nonzero transverse field", |ticks| *ticks != 0),
        time_ticks in 2_i32..=8,
        amplitude_ticks in -8_i32..=8,
    ) {
        let by = f64::from(field_ticks) / 8.0;
        let initial_amplitude = f64::from(amplitude_ticks) / 8.0;
        let timestep = f64::from(time_ticks) / 128.0;
        let model = model([0.0, by, 0.0]);
        let initial: Vec<_> = shear(model.grid()).into_iter().map(|u| initial_amplitude * u).collect();
        let mut state = model.state(initial, 0.0, 0.0).unwrap();
        let receipt = state.advance(timestep, limits(), &mut StepBudget::new(1_000_000)).unwrap();
        let expected = initial_amplitude / (1.0 + timestep * shear_rate(by));
        near(state.velocity()[0], expected, 1e-12);
        let z_face = model.grid().face_index(0, Axis3::Z).unwrap();
        near(receipt.electric().currents().faces()[z_face].current(), 2.0 * CONDUCTIVITY * by * expected, 1e-11);
        near(receipt.energy().balance(), 0.0, 1e-10);
    }
}

fn subnormal_shear(density: f64) -> (PeriodicMhd3, Vec<f64>) {
    let grid = Grid3::new(
        SHAPE,
        [4.0; 3],
        GridLimits {
            cells: CELLS,
            faces: 3 * CELLS,
        },
    )
    .unwrap();
    let velocity = grid
        .faces()
        .map(|face| match face.axis() {
            Axis3::X => {
                if grid.coordinates(face.tail()).unwrap()[1].is_multiple_of(2) {
                    1.0
                } else {
                    -1.0
                }
            }
            _ => 0.0,
        })
        .collect();
    let model = PeriodicMhd3::new(
        grid,
        density,
        5.0 * 2.0_f64.powi(-484),
        &[1.0; 3 * CELLS],
        [0.0; 3],
    )
    .unwrap();
    (model, velocity)
}

#[test]
fn subnormal_shear_work_refuses_a_tight_limit_and_accepts_equality() {
    let (model, velocity) = subnormal_shear(2.0_f64.powi(1017));
    let mut state = model.state(velocity.clone(), 0.0, 0.0).unwrap();
    let dt = 2.0_f64.powi(-600);
    let unit = 2.0_f64.powi(-60);
    // The endpoint shear is unchanged. Its 64 forward y differences have
    // squared magnitude four, so rho * dt * nu * 64 * 4 = 10 * unit.
    let exact = 10.0 * unit;
    let mut limits = limits();
    limits.energy_joules = 9.0 * unit;
    limits.coupling_iterations = NonZeroU32::MIN;
    let mut budget = StepBudget::new(1_000_000);
    let refusal = state.advance(dt, limits, &mut budget);
    assert!(
        matches!(refusal, Err(Error::Energy { check: EnergyCheck::Step, joules, limit })
        if joules == exact && limit == 9.0 * unit),
        "{refusal:?}"
    );
    assert_eq!(state.step(), 0);
    assert_eq!(state.time(), 0.0);
    assert_eq!(state.velocity(), velocity);
    assert!(state.pressure().iter().all(|&p| p == 0.0));
    assert!(budget.remaining() < 1_000_000);

    limits.energy_joules = exact;
    let receipt = state.advance(dt, limits, &mut budget).unwrap();
    assert_eq!(receipt.energy().balance(), exact);
    assert_eq!(receipt.energy().viscous_dissipation(), exact);
    assert_eq!(receipt.energy().ohmic_heat(), 0.0);
    assert_eq!(state.velocity(), velocity);
    assert_eq!(state.step(), 1);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]

    #[test]
    fn step_refuses_an_exact_excess_that_rounds_onto_the_limit(q in 0..(1_u64 << 48)) {
        // Each ulp of density adds precisely 5/4 ulps to the balance, within
        // these fixed binades. An increment of 4q+1 leaves a quarter ulp
        // above the nearest-even balance, at every sampled density.
        let density = f64::from_bits(2.0_f64.powi(1017).to_bits() + 4 * q + 1);
        let nearest = f64::from_bits((10.0 * 2.0_f64.powi(-60)).to_bits() + 5 * q + 1);
        let ceiling = nearest.next_up();
        let (model, velocity) = subnormal_shear(density);
        let mut state = model.state(velocity, 0.0, 0.0).unwrap();
        let mut budget = StepBudget::new(1_000_000);
        let dt = 2.0_f64.powi(-600);
        let mut limits = limits();
        limits.energy_joules = nearest;
        limits.coupling_iterations = NonZeroU32::MIN;
        let refusal = state.advance(dt, limits, &mut budget);
        let exceeded = matches!(
            refusal,
            Err(Error::Energy { check: EnergyCheck::Step, joules, limit })
                if joules == ceiling && limit == nearest
        );
        prop_assert!(exceeded, "{refusal:?}");
        prop_assert_eq!(state.step(), 0);
        limits.energy_joules = ceiling;
        let receipt = state.advance(dt, limits, &mut budget).unwrap();
        prop_assert_eq!(receipt.energy().balance(), nearest);
    }
}

#[test]
fn uniform_current_allocations_match_the_circuit_at_a_tight_heat_limit() {
    let grid = Grid3::new(
        SHAPE,
        [4.0; 3],
        GridLimits {
            cells: CELLS,
            faces: 3 * CELLS,
        },
    )
    .unwrap();
    let g = 3.0 / 16.0 + 2.0_f64.powi(-52);
    // The endpoint u=1 and source 1+g solve the one-second implicit drag step.
    let old = grid
        .faces()
        .map(|face| {
            if face.axis() == Axis3::X {
                1.0 + g
            } else {
                0.0
            }
        })
        .collect();
    let model = PeriodicMhd3::new(grid, 1.0, 1.0, &[g; 3 * CELLS], [0.0, 1.0, 0.0]).unwrap();
    let mut state = model.state(old, 0.0, 0.0).unwrap();
    let mut limits = limits();
    limits.energy_joules = 1e-15;
    let receipt = state
        .advance(1.0, limits, &mut StepBudget::new(1_000_000))
        .unwrap();
    assert!(receipt.cell_ohmic_heat().iter().all(|&q| q == g));
    assert_eq!(receipt.energy().ohmic_heat(), 64.0 * g);
    assert_eq!(receipt.energy().circuit_heat(), 64.0 * g);
    assert_eq!(receipt.energy().balance(), 0.0);
}

#[test]
fn scaled_viscous_readout_retains_a_fraction_of_the_smallest_native_rate() {
    let grid = Grid3::new(
        SHAPE,
        [4.0; 3],
        GridLimits {
            cells: CELLS,
            faces: 3 * CELLS,
        },
    )
    .unwrap();
    let amplitude = 2.0_f64.powi(-250);
    let old: Vec<_> = grid
        .faces()
        .map(|face| match face.axis() {
            Axis3::X if grid.coordinates(face.tail()).unwrap()[1].is_multiple_of(2) => amplitude,
            Axis3::X => -amplitude,
            _ => 0.0,
        })
        .collect();
    let model = PeriodicMhd3::new(
        grid,
        2.0_f64.powi(1000),
        5.0 * 2.0_f64.powi(-584),
        &[1.0; 3 * CELLS],
        [0.0; 3],
    )
    .unwrap();
    let mut state = model.state(old.clone(), 0.0, 0.0).unwrap();
    let exact = 5.0 * 2.0_f64.powi(-76);
    let mut policy = limits();
    policy.energy_joules = exact;
    let receipt = state
        .advance(1.0, policy, &mut StepBudget::new(1_000_000))
        .unwrap();
    assert_eq!(state.velocity(), old);
    assert_eq!(receipt.energy().ohmic_heat(), 0.0);
    assert_eq!(receipt.energy().temporal_dissipation(), 0.0);
    assert_eq!(receipt.energy().balance(), exact);
    assert_eq!(receipt.energy().viscous_dissipation(), exact);
}

#[test]
fn accelerated_load_recovers_stiff_mixed_shear_and_retries_from_the_source() {
    assert_eq!(CouplingWorkspace::max_depth(), 32);
    for transfer in [
        TransverseTransfer::Midpoint,
        TransverseTransfer::OrientedQuadratic,
    ] {
        for field in [4.0, 16.0] {
            let model =
                model_with_lengths([0.0, field, 0.0], [4.0; 3]).with_transverse_transfer(transfer);
            let grid = model.grid();
            let ordinary = transverse_shear(grid, [1.0; 4]);
            let alternating = transverse_shear(grid, [1.0, -1.0, 1.0, -1.0]);
            let initial: Vec<_> = ordinary
                .iter()
                .zip(&alternating)
                .map(|(x, y)| x + y)
                .collect();
            let mut state = model.state(initial.clone(), 0.0, 0.0).unwrap();
            let dt = 1.0 / 16.0;
            let mut lim = limits();
            lim.coupling_iterations = NonZeroU32::new(2).unwrap();
            let mut budget = StepBudget::new(1_000_000);
            if field == 4.0 {
                let mut same_cap = lim;
                same_cap.coupling_iterations = NonZeroU32::new(6).unwrap();
                assert!(matches!(
                    state.advance(dt, same_cap, &mut budget),
                    Err(Error::Coupling { iterations: 6, momentum }) if momentum > 200.0
                ));
            }
            CouplingWorkspace::for_model(&model, CouplingWorkspace::max_depth()).unwrap();
            for depth in [0, CouplingWorkspace::max_depth() + 1] {
                assert!(matches!(
                    CouplingWorkspace::for_model(&model, depth),
                    Err(CouplingError::Depth(d)) if d == depth
                ));
            }
            let mut ws = CouplingWorkspace::for_model(&model, 4).unwrap();
            assert!(matches!(
                state.advance_with_anderson(dt, lim, &mut ws, &mut budget),
                Err(CouplingError::Solve(Error::Coupling { iterations: 2, .. }))
            ));
            assert_eq!(state.velocity(), initial);
            assert_eq!(state.step(), 0);
            lim.coupling_iterations = NonZeroU32::new(6).unwrap();
            let receipt = state
                .advance_with_anderson(dt, lim, &mut ws, &mut budget)
                .unwrap();
            assert!(receipt.coupling_iterations() <= 5);
            let field_rate = field * field * CONDUCTIVITY / DENSITY;
            let first = 1.0 / (1.0 + dt * (2.0 * VISCOSITY + field_rate));
            let projected = if transfer == TransverseTransfer::Midpoint {
                0.0
            } else {
                1.0 / 12.0
            };
            let second = 1.0 / (1.0 + dt * (6.0 * VISCOSITY + projected * field_rate));
            for ((u, x), y) in state.velocity().iter().zip(ordinary).zip(alternating) {
                near(*u, first * x + second * y, 1e-12);
            }
            let heat =
                dt * DENSITY * 32.0 * field_rate * (first * first + projected * second * second);
            near(receipt.energy().ohmic_heat(), heat, 1e-10);
            near(receipt.energy().balance(), 0.0, 1e-10);
        }
    }
}

#[test]
fn accelerated_oblique_heterogeneous_step_matches_picard_after_budget_refusal() {
    let grid = Grid3::new(
        SHAPE,
        [4.0, 8.0, 12.0],
        GridLimits {
            cells: CELLS,
            faces: 3 * CELLS,
        },
    )
    .unwrap();
    let conductivity: Vec<_> = (0..grid.face_count())
        .map(|i| 1.0 + (i % 11) as f64 * 0.125)
        .collect();
    let model = PeriodicMhd3::new(grid, DENSITY, VISCOSITY, &conductivity, INDUCTION)
        .unwrap()
        .with_transverse_transfer(TransverseTransfer::OrientedQuadratic);
    let initial = shear(model.grid());
    let mut reference = model.state(initial.clone(), 0.0, 0.0).unwrap();
    let mut state = model.state(initial.clone(), 0.0, 0.0).unwrap();
    let mut ws = CouplingWorkspace::for_model(&model, 2).unwrap();
    let mut budget = StepBudget::new(1_000_000);
    let dt = 0.0625;
    let small = Grid3::new(
        [3; 3],
        [3.0; 3],
        GridLimits {
            cells: 27,
            faces: 81,
        },
    )
    .unwrap();
    let other = PeriodicMhd3::new(small, DENSITY, VISCOSITY, &[1.0; 81], INDUCTION).unwrap();
    let mut wrong = CouplingWorkspace::for_model(&other, 2).unwrap();
    assert!(matches!(
        state.advance_with_anderson(dt, limits(), &mut wrong, &mut budget),
        Err(CouplingError::FaceCount {
            expected: 192,
            actual: 81
        })
    ));
    assert_eq!(budget.remaining(), 1_000_000);
    let mut short = StepBudget::new(0);
    assert!(matches!(
        state.advance_with_anderson(dt, limits(), &mut ws, &mut short),
        Err(CouplingError::Solve(Error::Fluid(Stokes3Error::Work)))
    ));
    let token = Stokes3Cancellation::default();
    token.cancel();
    let mut stopped = StepBudget::with_cancellation(1_000_000, token);
    assert!(matches!(
        state.advance_with_anderson(dt, limits(), &mut ws, &mut stopped),
        Err(CouplingError::Solve(Error::Fluid(Stokes3Error::Cancelled)))
    ));
    assert_eq!(state.velocity(), initial);
    for _ in 0..2 {
        let base = reference.advance(dt, limits(), &mut budget).unwrap();
        let receipt = state
            .advance_with_anderson(dt, limits(), &mut ws, &mut budget)
            .unwrap();
        assert!(receipt.coupling_iterations() > 3);
        for (&actual, &expected) in state.velocity().iter().zip(reference.velocity()) {
            near(actual, expected, 1e-12);
        }
        for (&actual, &expected) in state.pressure().iter().zip(reference.pressure()) {
            near(actual, expected, 2e-11);
        }
        for (&actual, &expected) in receipt.cell_ohmic_heat().iter().zip(base.cell_ohmic_heat()) {
            near(actual, expected, 1e-11);
        }
    }
}
