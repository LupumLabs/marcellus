use super::*;
use crate::{EnergyCheck, GridLimits};

#[test]
fn electromagnetic_gate_resolves_residual_beneath_rounded_power_totals() {
    let grid = Grid3::new(
        [3; 3],
        [3.0, 6.0, 102.0 / 33.0],
        GridLimits {
            cells: 27,
            faces: 81,
        },
    )
    .unwrap();
    let velocity = grid
        .faces()
        .map(|face| match face.axis() {
            Axis3::X => 18.0 / 17.0,
            Axis3::Y | Axis3::Z => 0.0,
        })
        .collect();
    let model = PeriodicMhd3::new(grid, 1.0, 1.0, &[3.0; 81], [0.0, 80.0 / 57.0, 0.0]).unwrap();
    let state = model.state(velocity, 0.0, 0.0).unwrap();
    let endpoint = model
        .electric(
            state.velocity(),
            SolveOptions {
                tolerance_amperes: 0.0,
                max_iterations: 0,
            },
            &StepBudget::new(0),
        )
        .unwrap();
    let power = endpoint.solution.currents().power();
    assert_eq!(power.ohmic_heat(), -power.mechanical_power());
    assert_ne!(power.balance_residual(), 0.0);

    let frame = state.fluid.current();
    let work = model
        .stokes
        .measure_for_energy(
            frame.velocity(),
            frame.velocity(),
            frame.pressure(),
            &endpoint.acceleration,
            1.0,
            1.0,
            &mut Stokes3Budget::new(1_000),
        )
        .unwrap();
    assert!(matches!(
        energy::account(
            model.grid(),
            &endpoint.solution,
            &work,
            0.0,
            &mut StepBudget::new(27)
        ),
        Err(Error::Energy {
            check: EnergyCheck::Electromagnetic,
            ..
        })
    ));
}
#[test]
fn density_scales_work_before_projecting_a_subnormal_native_force() {
    let grid = Grid3::new(
        [4; 3],
        [4.0; 3],
        GridLimits {
            cells: 64,
            faces: 192,
        },
    )
    .unwrap();
    let density = 2.0_f64.powi(1023);
    let speed = 3.0 * 2.0_f64.powi(-540);
    let model = PeriodicMhd3::new(
        grid,
        density,
        1.0,
        &[1.0; 192],
        [0.0, 2.0_f64.powi(511), 0.0],
    )
    .unwrap();
    let uniform = |x: f64| {
        model
            .grid()
            .faces()
            .map(|f| if f.axis() == Axis3::X { x } else { 0.0 })
            .collect()
    };
    let old = model.stokes.velocity(uniform(1.5 * speed)).unwrap();
    let u = model.stokes.velocity(uniform(speed)).unwrap();
    let pressure = model.stokes.pressure(vec![0.0; 64]).unwrap();
    let endpoint = model
        .electric(
            u.as_slice(),
            SolveOptions {
                tolerance_amperes: 0.0,
                max_iterations: 0,
            },
            &StepBudget::new(0),
        )
        .unwrap();
    let mut work_budget = StepBudget::new(2_000);
    let native = model
        .stokes
        .measure_for_energy(
            &old,
            &u,
            &pressure,
            &endpoint.acceleration,
            1.0,
            density,
            &mut work_budget.fluid,
        )
        .unwrap();
    let exact = 9.0 * 2.0_f64.powi(-52);
    assert_eq!(
        endpoint.solution.currents().power().mechanical_power(),
        -exact
    );
    let (ledger, balance_ceiling, heat) = energy::account(
        model.grid(),
        &endpoint.solution,
        &native,
        2.0_f64.powi(-55),
        &mut work_budget,
    )
    .unwrap();
    assert_eq!(balance_ceiling, 0.0);
    assert_eq!(ledger.native_force_work(), -exact);
    assert_eq!(ledger.lorentz_work(), -exact);
    assert_eq!(ledger.kinetic_before(), 2.25 * exact);
    assert_eq!(ledger.kinetic_after(), exact);
    assert_eq!(ledger.temporal_dissipation(), 0.25 * exact);
    assert_eq!(ledger.ohmic_heat(), exact);
    assert!(heat.iter().all(|q| *q == exact / 64.0));
    assert_eq!(ledger.viscous_dissipation(), 0.0);
    assert_eq!(ledger.momentum_residual_work(), 0.0);
    assert_eq!(ledger.pressure_work(), 0.0);
    assert_eq!(ledger.balance(), 0.0);
}
fn uniform_magnetic_model(density: f64, induction: f64) -> PeriodicMhd3 {
    let grid = Grid3::new(
        [4; 3],
        [4.0; 3],
        GridLimits {
            cells: 64,
            faces: 192,
        },
    )
    .unwrap();
    PeriodicMhd3::new(grid, density, 1.0, &[1.0; 192], [0.0, induction, 0.0]).unwrap()
}

fn uniform_x(model: &PeriodicMhd3, speed: f64) -> Vec<f64> {
    model
        .grid()
        .faces()
        .map(|face| if face.axis() == Axis3::X { speed } else { 0.0 })
        .collect()
}

#[test]
fn cancellation_after_reconstruction_skips_the_potential_solve() {
    let model = uniform_magnetic_model(1.0, 1.0);
    let token = Stokes3Cancellation::default();
    let budget = StepBudget::with_cancellation(7, token.clone());
    let velocity = transfer::reconstruct(
        model.grid(),
        model.transverse_transfer(),
        &uniform_x(&model, 1.0),
    )
    .unwrap();
    assert!(velocity.iter().all(|v| *v == [1.0, 0.0, 0.0]));

    token.cancel();
    let result = model.solve_and_scatter(&velocity, &budget, |_| {
        panic!("potential solve started after cancellation")
    });
    assert!(matches!(result, Err(Error::Fluid(Stokes3Error::Cancelled))));
    assert_eq!(budget.remaining(), 7);
}

#[test]
fn cancellation_when_the_potential_solve_returns_precedes_force_scatter() {
    // The circuit solution has a unit transverse force. Scattering it at
    // the least positive density would overflow the native acceleration.
    let model = uniform_magnetic_model(f64::from_bits(1), 1.0);
    let native = uniform_x(&model, 1.0);
    let options = SolveOptions {
        tolerance_amperes: 0.0,
        max_iterations: 0,
    };
    assert!(matches!(
        model.electric(&native, options, &StepBudget::new(7)),
        Err(Error::Arithmetic(crate::ArithmeticStage::ForceTransfer))
    ));
    let velocity =
        transfer::reconstruct(model.grid(), model.transverse_transfer(), &native).unwrap();
    let token = Stokes3Cancellation::default();
    let budget = StepBudget::with_cancellation(7, token.clone());
    let result = model.solve_and_scatter(&velocity, &budget, |inputs| {
        let solution = model.circuit.solve_potential(inputs, options)?;
        assert_eq!(solution.currents().faces()[128].lorentz_force()[0], -1.0);
        token.cancel();
        Ok(solution)
    });
    assert!(matches!(result, Err(Error::Fluid(Stokes3Error::Cancelled))));
    assert_eq!(budget.remaining(), 7);
}

#[test]
fn cancellation_before_commit_preserves_installed_fields_and_spent_work() {
    let grid = Grid3::new(
        [4; 3],
        [4.0; 3],
        GridLimits {
            cells: 64,
            faces: 192,
        },
    )
    .unwrap();
    // Longitudinal drag with a nonuniform conductivity changes both
    // velocity and pressure on each accepted step.
    let conductivity: Vec<_> = grid
        .faces()
        .map(|face| [1.0, 2.0, 3.0, 4.0][grid.coordinates(face.tail()).unwrap()[0]])
        .collect();
    let model = PeriodicMhd3::new(grid, 1.0, 1.0, &conductivity, [0.0, 1.0, 0.0]).unwrap();
    let limits = StepLimits {
        fluid: Stokes3Limits {
            workspace_values: 100_000,
            momentum: 1e-9,
            divergence: 1e-10,
            velocity_imaginary: 1e-12,
            pressure_imaginary: 1e-12,
            work_balance: 1e-9,
        },
        electric: SolveOptions {
            tolerance_amperes: 1e-12,
            max_iterations: 200,
        },
        coupling_iterations: NonZeroU32::new(64).unwrap(),
        energy_joules: 1e-9,
    };
    let initial = uniform_x(&model, 1.0);
    let mut control = model.state(initial.clone(), 2.0, 1e-10).unwrap();
    let mut state = model.state(initial, 2.0, 1e-10).unwrap();
    let credits = 1_000_000;
    let dt = 0.0625;
    for installed in [&mut control, &mut state] {
        installed
            .advance(dt, limits, &mut StepBudget::new(credits))
            .unwrap();
    }
    let words = |field: &[f64]| field.iter().map(|x| x.to_bits()).collect::<Vec<_>>();
    let source_step = state.step();
    let source_time = state.time().to_bits();
    let source_velocity = words(state.velocity());
    let source_pressure = words(state.pressure());
    assert_eq!(source_step, 1);
    assert!(state.pressure().iter().any(|&p| p != 0.0));

    let mut completed = StepBudget::with_cancellation(credits, Stokes3Cancellation::default());
    control.advance(dt, limits, &mut completed).unwrap();
    assert!(completed.remaining() < credits);
    assert_ne!(words(control.velocity()), source_velocity);
    assert_ne!(words(control.pressure()), source_pressure);

    let token = Stokes3Cancellation::default();
    let mut budget = StepBudget::with_cancellation(credits, token.clone());
    budget.before_commit = Some(Stokes3Cancellation::cancel);
    let result = state.advance(dt, limits, &mut budget);
    assert!(token.is_cancelled());
    assert!(matches!(result, Err(Error::Fluid(Stokes3Error::Cancelled))));
    assert_eq!(state.step(), source_step);
    assert_eq!(state.time().to_bits(), source_time);
    assert_eq!(words(state.velocity()), source_velocity);
    assert_eq!(words(state.pressure()), source_pressure);
    assert_eq!(budget.remaining(), completed.remaining());
}

#[test]
fn subnormal_transpose_force_reaches_the_fluid_before_mass_conversion() {
    let density = f64::from_bits(2);
    let model = uniform_magnetic_model(density, 2.0_f64.powi(-537));
    let old = uniform_x(&model, 2.0);
    let options = SolveOptions {
        tolerance_amperes: 0.0,
        max_iterations: 0,
    };
    let endpoint = model.electric(&old, options, &StepBudget::new(0)).unwrap();
    assert!(
        endpoint.solution.currents().faces()[128..]
            .iter()
            .all(|face| face.lorentz_force()[0] == -density)
    );
    assert_eq!(endpoint.acceleration.as_slice(), uniform_x(&model, -1.0));

    let mut state = model.state(old.clone(), 0.0, 0.0).unwrap();
    let limits = StepLimits {
        fluid: Stokes3Limits {
            workspace_values: 100_000,
            momentum: 0.0,
            divergence: 0.0,
            velocity_imaginary: 0.0,
            pressure_imaginary: 0.0,
            work_balance: 0.0,
        },
        electric: options,
        coupling_iterations: NonZeroU32::new(1).unwrap(),
        energy_joules: 1e-9,
    };
    assert!(
        matches!(state.advance(1.0, limits, &mut StepBudget::new(1_000_000)), Err(Error::Coupling { iterations: 1, momentum }) if momentum > 0.0)
    );
    assert_eq!(state.step(), 0);
    assert_eq!(state.time(), 0.0);
    assert_eq!(state.velocity(), old);
}

#[test]
fn two_half_subnormal_face_deposits_make_one_cell_quantum() {
    let model = uniform_magnetic_model(1.0, 1.0);
    let speed = 2.0_f64.powi(-536);
    let old = model
        .stokes
        .velocity(uniform_x(&model, 1.25 * speed))
        .unwrap();
    let u = model.stokes.velocity(uniform_x(&model, speed)).unwrap();
    let p = model.stokes.pressure(vec![0.0; 64]).unwrap();
    let options = SolveOptions {
        tolerance_amperes: 0.0,
        max_iterations: 0,
    };
    let endpoint = model
        .electric(u.as_slice(), options, &StepBudget::new(0))
        .unwrap();
    let dt = 0.25;
    let mut budget = StepBudget::new(320);
    let native = model
        .stokes
        .measure_for_energy(
            &old,
            &u,
            &p,
            &endpoint.acceleration,
            dt,
            1.0,
            &mut budget.fluid,
        )
        .unwrap();
    assert_eq!(native.maximum_momentum, 0.0);
    let (ledger, balance_ceiling, heat) =
        energy::account(model.grid(), &endpoint.solution, &native, 0.0, &mut budget).unwrap();
    assert_eq!(balance_ceiling, 0.0);
    assert_eq!(heat, vec![f64::from_bits(1); 64]);
    assert_eq!(ledger.kinetic_before(), f64::from_bits(200));
    assert_eq!(ledger.kinetic_after(), f64::from_bits(128));
    assert_eq!(ledger.temporal_dissipation(), f64::from_bits(8));
    assert_eq!(ledger.ohmic_heat(), f64::from_bits(64));
    assert_eq!(ledger.circuit_heat(), f64::from_bits(64));
    assert_eq!(ledger.lorentz_work(), -f64::from_bits(64));
    assert_eq!(ledger.balance(), 0.0);
}
#[test]
fn force_and_native_work_use_the_same_unrounded_subnormal_mass() {
    let q = f64::from_bits(1);
    let grid = Grid3::new(
        [4; 3],
        [2.0, 4.0, 4.0],
        GridLimits {
            cells: 64,
            faces: 192,
        },
    )
    .unwrap();
    assert_eq!(grid.cell_volume(), 0.5);
    let density = 3.0 * q;
    assert_eq!(density * grid.cell_volume(), 2.0 * q);
    let model = PeriodicMhd3::new(
        grid,
        density,
        1.0,
        &[3.0; 192],
        [0.0, 2.0_f64.powi(-537), 0.0],
    )
    .unwrap();
    let old = model.stokes.velocity(uniform_x(&model, 4.0)).unwrap();
    let u = model.stokes.velocity(uniform_x(&model, 2.0)).unwrap();
    let p = model.stokes.pressure(vec![0.0; 64]).unwrap();
    let options = SolveOptions {
        tolerance_amperes: 0.0,
        max_iterations: 0,
    };
    let endpoint = model
        .electric(u.as_slice(), options, &StepBudget::new(0))
        .unwrap();
    assert!(
        endpoint.solution.currents().faces()[128..]
            .iter()
            .all(|f| f.lorentz_force()[0] == -3.0 * q)
    );
    assert_eq!(endpoint.acceleration.as_slice(), uniform_x(&model, -2.0));
    let mut budget = StepBudget::new(320);
    let native = model
        .stokes
        .measure_for_energy(
            &old,
            &u,
            &p,
            &endpoint.acceleration,
            1.0,
            density,
            &mut budget.fluid,
        )
        .unwrap();
    assert_eq!(native.maximum_momentum, 0.0);
    let (ledger, balance_ceiling, heat) =
        energy::account(model.grid(), &endpoint.solution, &native, 0.0, &mut budget).unwrap();
    assert_eq!(balance_ceiling, 0.0);
    assert_eq!(ledger.native_force_work(), -384.0 * q);
    assert_eq!(ledger.lorentz_work(), -384.0 * q);
    assert_eq!(ledger.circuit_heat(), 384.0 * q);
    assert_eq!(heat, vec![6.0 * q; 64]);
    assert_eq!(ledger.balance(), 0.0);
}

#[test]
fn circuit_work_integrates_face_powers_before_rounding_each_channel() {
    let rates = [1.0, 2.0_f64.powi(-54), 2.0_f64.powi(-55), 2.0_f64.powi(-55)];
    let grid = Grid3::new(
        [4; 3],
        [4.0; 3],
        GridLimits {
            cells: 64,
            faces: 192,
        },
    )
    .unwrap();
    let conductivity: Vec<_> = grid
        .faces()
        .map(|f| rates[grid.coordinates(f.tail()).unwrap()[1]])
        .collect();
    let model = PeriodicMhd3::new(grid, 1.0, 1.0, &conductivity, [0.0, 1.0, 0.0]).unwrap();
    let grid = model.grid();
    // The four y=1,z=0 source faces jointly supply the exact low-order
    // kinetic term. All source differences are constant along x.
    let old = model
        .stokes
        .velocity(
            grid.faces()
                .map(|f| {
                    let [_, y, z] = grid.coordinates(f.tail()).unwrap();
                    match (f.axis(), y, z) {
                        (Axis3::X, 0, _) => 2.5,
                        (Axis3::X, 1, 0) => 1.0 + 3.0 * f64::EPSILON,
                        (Axis3::X, _, _) => 1.0,
                        _ => 0.0,
                    }
                })
                .collect(),
        )
        .unwrap();
    let u = model.stokes.velocity(uniform_x(&model, 1.0)).unwrap();
    let p = model.stokes.pressure(vec![0.0; 64]).unwrap();
    let options = SolveOptions {
        tolerance_amperes: 0.0,
        max_iterations: 0,
    };
    let endpoint = model
        .electric(u.as_slice(), options, &StepBudget::new(0))
        .unwrap();
    let power = endpoint.solution.currents().power();
    assert_eq!(power.mechanical_power(), -16.0);
    assert_eq!(power.ohmic_heat(), 16.0);
    let dt = 1.5;
    let mut budget = StepBudget::new(320);
    let native = model
        .stokes
        .measure_for_energy(
            &old,
            &u,
            &p,
            &endpoint.acceleration,
            dt,
            1.0,
            &mut budget.fluid,
        )
        .unwrap();
    let projected = 24.0_f64.next_up();
    assert_eq!(native.force_joules, -projected);
    let (ledger, balance_ceiling, heat) =
        energy::account(grid, &endpoint.solution, &native, 0.0, &mut budget).unwrap();
    assert_eq!(balance_ceiling, 0.0);
    assert!(
        heat.iter()
            .enumerate()
            .all(|(c, &q)| q == dt * rates[grid.coordinates(c).unwrap()[1]])
    );
    assert_eq!(ledger.lorentz_work(), -projected);
    assert_eq!(ledger.native_force_work(), -projected);
    assert_eq!(ledger.circuit_heat(), projected);
    assert_eq!(ledger.ohmic_heat(), projected);
    assert_eq!(ledger.balance(), 0.0);
}
#[test]
fn electric_phases_require_minimum_native_work_before_solving() {
    let model = uniform_magnetic_model(1.0, 1.0);
    let grid = model.grid();
    let cells = grid.cells() as u64;
    let trial_work = model.stokes.prepare_work_credits().unwrap() + 5 * cells;
    let limits = StepLimits {
        fluid: Stokes3Limits {
            workspace_values: 100_000,
            momentum: 0.0,
            divergence: 0.0,
            velocity_imaginary: 0.0,
            pressure_imaginary: 0.0,
            work_balance: 0.0,
        },
        electric: SolveOptions {
            tolerance_amperes: 0.0,
            max_iterations: 0,
        },
        coupling_iterations: NonZeroU32::MIN,
        energy_joules: 0.0,
    };
    let sheared: Vec<_> = grid
        .faces()
        .map(|face| {
            if face.axis() == Axis3::X && grid.coordinates(face.tail()).unwrap()[2] == 0 {
                1.0
            } else {
                0.0
            }
        })
        .collect();
    let mut state = model.state(sheared.clone(), 0.0, 0.0).unwrap();
    assert!(matches!(
        model.electric(&sheared, limits.electric, &StepBudget::new(1)),
        Err(Error::Potential(_))
    ));
    for credits in [1, trial_work - 1] {
        let mut budget = StepBudget::new(credits);
        assert!(matches!(
            state.advance(1.0, limits, &mut budget),
            Err(Error::Fluid(Stokes3Error::Work))
        ));
        assert_eq!(budget.remaining(), credits);
        assert_eq!(state.velocity(), sheared);
        assert_eq!(state.time(), 0.0);
    }

    let still = vec![0.0; grid.face_count()];
    let mut state = model.state(still, 0.0, 0.0).unwrap();
    let mut exact = StepBudget::new(trial_work);
    let receipt = state.advance(1.0, limits, &mut exact).unwrap();
    assert_eq!(receipt.step(), 1);
    assert_eq!(exact.remaining(), 0);

    let moving = uniform_x(&model, 1.0);
    let mut state = model.state(moving.clone(), 0.0, 0.0).unwrap();
    let retry = StepLimits {
        coupling_iterations: NonZeroU32::new(2).unwrap(),
        ..limits
    };
    let mut budget = StepBudget::new(trial_work + 1);
    assert!(matches!(
        state.advance(1.0, retry, &mut budget),
        Err(Error::Fluid(Stokes3Error::Work))
    ));
    // The first trial spent preparation and endpoint measurement. It
    // refused on momentum, leaving its heat allowance and the extra credit.
    assert_eq!(budget.remaining(), cells + 1);
    assert_eq!(state.velocity(), moving);
    assert_eq!(state.step(), 0);
    assert_eq!(state.time(), 0.0);
}

#[test]
fn heat_phase_requires_credits_for_every_cell_after_endpoint_measurement() {
    let model = uniform_magnetic_model(1.0, 1.0);
    let grid = model.grid();
    let old = model.stokes.velocity(uniform_x(&model, 2.0)).unwrap();
    let u = model.stokes.velocity(uniform_x(&model, 1.0)).unwrap();
    let p = model.stokes.pressure(vec![0.0; grid.cells()]).unwrap();
    let options = SolveOptions {
        tolerance_amperes: 0.0,
        max_iterations: 0,
    };
    let endpoint = model
        .electric(u.as_slice(), options, &StepBudget::new(0))
        .unwrap();
    let cells = grid.cells() as u64;
    let rows = grid.face_count() as u64 + cells;
    for heat_credits in [0, cells - 1, cells, cells + 1] {
        let mut budget = StepBudget::new(rows + heat_credits);
        let native = model
            .stokes
            .measure_for_energy(
                &old,
                &u,
                &p,
                &endpoint.acceleration,
                1.0,
                1.0,
                &mut budget.fluid,
            )
            .unwrap();
        assert_eq!(budget.remaining(), heat_credits);
        let result = energy::account(grid, &endpoint.solution, &native, 0.0, &mut budget);
        if heat_credits < cells {
            assert!(matches!(result, Err(Error::Fluid(Stokes3Error::Work))));
            assert_eq!(budget.remaining(), heat_credits);
        } else {
            let (ledger, balance_ceiling, heat) = result.unwrap();
            assert_eq!(balance_ceiling, 0.0);
            assert_eq!(heat, vec![1.0; grid.cells()]);
            assert_eq!(ledger.balance(), 0.0);
            assert_eq!(budget.remaining(), heat_credits - cells);
        }
    }
}
#[test]
fn endpoint_work_refusal_retries_the_new_lorentz_load() {
    let grid = Grid3::new(
        [4; 3],
        [4.0; 3],
        GridLimits {
            cells: 64,
            faces: 192,
        },
    )
    .unwrap();
    let conductivity = 0.625 + 2.0_f64.powi(-53);
    let model = PeriodicMhd3::new(grid, 1.0, 1.0, &[conductivity; 192], [0.0, 1.0, 0.0]).unwrap();
    let initial = uniform_x(&model, 1.0);
    let mut state = model.state(initial.clone(), 0.0, 0.0).unwrap();
    let mut limits = StepLimits {
        fluid: Stokes3Limits {
            workspace_values: 100_000,
            momentum: 0.5,
            divergence: 0.0,
            velocity_imaginary: 0.0,
            pressure_imaginary: 0.0,
            work_balance: 2.0_f64.powi(-52),
        },
        electric: SolveOptions {
            tolerance_amperes: 0.0,
            max_iterations: 0,
        },
        coupling_iterations: NonZeroU32::MIN,
        energy_joules: 1e-9,
    };
    let mut budget = StepBudget::new(1_000_000);
    let first_defect = {
        let frozen = model.electric(&initial, limits.electric, &budget).unwrap();
        let trial = state
            .fluid
            .prepare(frozen.acceleration, 1.0, limits.fluid, &mut budget.fluid)
            .unwrap();
        assert!(trial.receipt().diagnostics().work().defect.abs() <= limits.fluid.work_balance);
        let candidate = trial.candidate();
        let endpoint = model
            .electric(candidate.velocity().as_slice(), limits.electric, &budget)
            .unwrap();
        model
            .stokes
            .measure_for_energy(
                trial.source().velocity(),
                candidate.velocity(),
                candidate.pressure(),
                &endpoint.acceleration,
                1.0,
                1.0,
                &mut budget.fluid,
            )
            .unwrap()
            .native_work_defect
            .abs()
    };
    assert!(first_defect > limits.fluid.work_balance);
    let refusal = state.advance(1.0, limits, &mut budget);
    assert!(
        matches!(refusal, Err(Error::Fluid(Stokes3Error::Diagnostic {
        quantity: Stokes3Quantity::WorkBalance, actual, limit
    })) if actual == first_defect && limit == limits.fluid.work_balance)
    );
    assert_eq!(state.step(), 0);
    assert_eq!(state.velocity(), initial);
    limits.coupling_iterations = NonZeroU32::new(64).unwrap();
    let receipt = state.advance(1.0, limits, &mut budget).unwrap();
    assert!(receipt.coupling_iterations() > 1);
    let old = model.stokes.velocity(initial).unwrap();
    let current = state.fluid.current();
    let endpoint = model
        .electric(state.velocity(), limits.electric, &budget)
        .unwrap();
    let measured = model
        .stokes
        .measure_for_energy(
            &old,
            current.velocity(),
            current.pressure(),
            &endpoint.acceleration,
            1.0,
            1.0,
            &mut budget.fluid,
        )
        .unwrap();
    assert!(measured.native_work_defect.abs() <= limits.fluid.work_balance);
    assert_eq!(measured.maximum_momentum, receipt.max_momentum_residual());
    assert!(receipt.max_momentum_residual() <= limits.fluid.momentum);
    assert_eq!(receipt.max_divergence(), 0.0);
    assert!(receipt.electric().max_residual_amperes() <= limits.electric.tolerance_amperes);
    let balance = measured
        .energy_balance(receipt.cell_ohmic_heat(), &mut budget.fluid)
        .unwrap();
    assert_eq!(balance.joules, receipt.energy().balance());
    assert!(balance.magnitude_ceiling <= limits.energy_joules);
    assert_eq!(state.step(), 1);
}

#[test]
fn dependent_load_secant_restarts_and_a_fresh_secant_recovers_the_root() {
    let model = uniform_magnetic_model(1.0, 1.0);
    let mut mixer = CouplingWorkspace::for_model(&model, 2).unwrap();
    let n = model.grid().face_count();
    mixer.reset(&vec![1.0; n], 1.0);
    let budget = StepBudget::new(0);
    let mut proposal = |trial, measured| {
        let mut x = vec![0.0; n];
        let mut t = vec![0.0; n];
        x[0] = trial;
        t[0] = measured;
        mixer.propose(&x, &t, &budget).unwrap().unwrap()[0]
    };
    // The first two residuals coincide. The next pair determines r(x) = 4 - 3x.
    assert_eq!(proposal(0.0, 1.0), 1.0);
    assert_eq!(proposal(1.0, 2.0), 2.0);
    assert!((proposal(2.0, 0.0) - 4.0 / 3.0).abs() < 1e-15);
}

#[test]
fn nonfinite_load_extrapolation_and_residual_allow_measured_load_fallback() {
    let model = uniform_magnetic_model(1.0, 1.0);
    let mut mixer = CouplingWorkspace::for_model(&model, 2).unwrap();
    let pulse = |value| {
        let mut v = vec![0.0; model.grid().face_count()];
        v[0] = value;
        v
    };
    let budget = StepBudget::new(0);
    mixer.reset(&pulse(1e308), 1.0);
    let first = mixer
        .propose(&pulse(0.0), &pulse(1e308), &budget)
        .unwrap()
        .unwrap();
    // A finite pair with a secant root beyond binary64 range.
    let measured = pulse(1.7e308);
    assert!(mixer.propose(&first, &measured, &budget).unwrap().is_none());
    assert_eq!(
        mixer
            .propose(&measured, &measured, &budget)
            .unwrap()
            .unwrap(),
        measured
    );
    // Even subtraction can overflow. Discard both sides of that difference.
    assert!(
        mixer
            .propose(&measured, &pulse(-1.7e308), &budget)
            .unwrap()
            .is_none()
    );
    assert_eq!(
        mixer
            .propose(&pulse(0.0), &pulse(1.0), &budget)
            .unwrap()
            .unwrap(),
        pulse(1.0)
    );
}

#[test]
fn imposed_induction_control_owned_state_checkpoints_and_midpoint_binding() {
    use std::sync::Arc;

    use crate::{
        CheckpointError, OwnedMhdState, ReplayStepError, TransverseTransfer,
        signed_current_replay::ReplayLimits,
    };

    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<PeriodicMhd3>();
    assert_send_sync::<OwnedMhdState>();

    let grid = Grid3::new(
        [4; 3],
        [4.0, 8.0, 12.0],
        GridLimits {
            cells: 64,
            faces: 192,
        },
    )
    .unwrap();
    let base_model =
        PeriodicMhd3::new(grid.clone(), 2.0, 0.15, &[3.0; 192], [0.0, 0.25, 0.0]).unwrap();
    let quad_model = PeriodicMhd3::new(grid.clone(), 2.0, 0.15, &[3.0; 192], [0.0, 0.25, 0.0])
        .unwrap()
        .with_transverse_transfer(TransverseTransfer::OrientedQuadratic);
    assert_ne!(base_model.fingerprint(), quad_model.fingerprint());

    let model = Arc::new(base_model);
    let initial: Vec<f64> = model
        .grid()
        .faces()
        .map(|face| match face.axis() {
            Axis3::X => [1.0, 0.0, -1.0, 0.0][model.grid().coordinates(face.tail()).unwrap()[1]],
            Axis3::Y | Axis3::Z => 0.0,
        })
        .collect();
    let limits = StepLimits {
        fluid: Stokes3Limits {
            workspace_values: 100_000,
            momentum: 1e-12,
            divergence: 1e-12,
            velocity_imaginary: 1e-12,
            pressure_imaginary: 1e-12,
            work_balance: 1e-10,
        },
        electric: SolveOptions {
            tolerance_amperes: 1e-12,
            max_iterations: 200,
        },
        coupling_iterations: NonZeroU32::new(40).unwrap(),
        energy_joules: 1e-9,
    };

    let mut owned = OwnedMhdState::new(Arc::clone(&model), initial.clone(), 0.0, 1e-12).unwrap();
    let cp0 = owned.checkpoint().unwrap();

    // Zero-credit preflight fails cleanly before cloning or expanding induction on both borrowed and owned paths.
    let mut borrowed_zero = model.state(initial.clone(), 0.0, 1e-12).unwrap();
    let mut zero_budget = StepBudget::new(0);
    assert!(matches!(
        borrowed_zero.advance_with_induction(0.05, [0.0, 1.0, 0.0], limits, &mut zero_budget),
        Err(Error::Fluid(Stokes3Error::Work))
    ));
    assert!(matches!(
        owned.advance_with_induction(0.05, [0.0, 1.0, 0.0], limits, &mut zero_budget),
        Err(Error::Fluid(Stokes3Error::Work))
    ));
    assert_eq!(zero_budget.remaining(), 0);
    assert_eq!(owned.step(), 0);

    // Nonfinite imposed induction fails before charging work and leaves state untouched.
    let mut budget = StepBudget::new(2_000_000);
    let rem_before = budget.remaining();
    assert!(matches!(
        owned.advance_with_induction(0.05, [f64::NAN, 0.0, 0.0], limits, &mut budget),
        Err(Error::Induction)
    ));
    assert_eq!(budget.remaining(), rem_before);
    assert_eq!(owned.step(), 0);

    // Parallel induction B || u_x yields zero Ohmic heat; transverse B_y yields strong braking.
    let r_par = owned
        .advance_with_induction(0.05, [1.5, 0.0, 0.0], limits, &mut budget)
        .unwrap();
    assert_eq!(r_par.step(), 1);
    assert_eq!(r_par.imposed_induction(), [1.5, 0.0, 0.0]);
    assert_eq!(r_par.energy().ohmic_heat(), 0.0);

    owned.restore_checkpoint(&cp0).unwrap();
    assert_eq!(owned.step(), 0);
    assert_eq!(owned.velocity(), initial.as_slice());

    // Multi-step equivalence between borrowed MhdState and OwnedMhdState across alternating
    // explicit overrides and model defaults, plus nonzero-step checkpoint restore and continuation.
    let mut borrowed = model.state(initial.clone(), 0.0, 1e-12).unwrap();
    let mut ws_owned = CouplingWorkspace::for_model(&model, 4).unwrap();
    let mut ws_borrowed = CouplingWorkspace::for_model(&model, 4).unwrap();

    let o1 = owned
        .advance_with_anderson_with_induction(
            0.05,
            [0.0, 1.0, 0.0],
            limits,
            &mut ws_owned,
            &mut budget,
        )
        .unwrap();
    let b1 = borrowed
        .advance_with_anderson_with_induction(
            0.05,
            [0.0, 1.0, 0.0],
            limits,
            &mut ws_borrowed,
            &mut budget,
        )
        .unwrap();
    assert_eq!(o1.energy(), b1.energy());
    assert_eq!(o1.cell_ohmic_heat(), b1.cell_ohmic_heat());
    assert_eq!(
        o1.max_current_residual_amperes(),
        b1.electric().max_residual_amperes()
    );
    assert!(o1.energy().ohmic_heat() > 0.0);
    assert!(o1.energy().kinetic_after() < r_par.energy().kinetic_after());
    assert_eq!(owned.velocity(), borrowed.velocity());
    assert_eq!(owned.pressure(), borrowed.pressure());

    let cp1 = owned.checkpoint().unwrap();
    assert_eq!(cp1.step(), 1);

    let o2 = owned.advance(0.05, limits, &mut budget).unwrap();
    let b2 = borrowed.advance(0.05, limits, &mut budget).unwrap();
    assert_eq!(o2.imposed_induction(), [0.0, 0.25, 0.0]);
    assert_eq!(o2.energy(), b2.energy());
    assert_eq!(owned.velocity(), borrowed.velocity());
    assert_eq!(owned.pressure(), borrowed.pressure());
    assert_eq!(owned.step(), 2);

    // Restoring step-1 checkpoint reproduces pressure, time, divergence, step, and step-2 continuation identically.
    owned.restore_checkpoint(&cp1).unwrap();
    assert_eq!(owned.step(), cp1.step());
    assert_eq!(owned.time(), cp1.time());
    assert_eq!(owned.divergence(), cp1.divergence());
    assert_eq!(owned.velocity(), cp1.velocity());
    assert_eq!(owned.pressure(), cp1.pressure());
    let o2_replay = owned.advance(0.05, limits, &mut budget).unwrap();
    assert_eq!(o2_replay, o2);
    assert_eq!(o2.into_cell_ohmic_heat(), b2.into_cell_ohmic_heat());

    // Checkpoint mismatch against a different transfer model fails closed.
    let mut quad_state =
        OwnedMhdState::new(Arc::new(quad_model), initial.clone(), 0.0, 1e-12).unwrap();
    assert_eq!(quad_state.restore_checkpoint(&cp0), Err(CheckpointError));

    // Midpoint replay binding rolls back complete state atomically while keeping native work charged.
    owned.restore_checkpoint(&cp1).unwrap();
    let before_fail = owned.checkpoint().unwrap();
    let rem_before_fail = budget.remaining();
    let bad_replay = owned.advance_and_bind_midpoint(
        0.05,
        Some([0.0, 0.5, 0.0]),
        limits,
        Some(&mut ws_owned),
        -58,
        ReplayLimits {
            faces: 0,
            cells: 64,
            owners: 64,
        },
        &mut budget,
    );
    assert!(matches!(bad_replay, Err(ReplayStepError::Midpoint(_))));
    assert_eq!(owned.checkpoint().unwrap(), before_fail);
    assert!(budget.remaining() < rem_before_fail);

    let (ok_receipt, midpoint_model) = owned
        .advance_and_bind_midpoint(
            0.05,
            Some([0.0, 0.5, 0.0]),
            limits,
            Some(&mut ws_owned),
            -58,
            ReplayLimits {
                faces: 192,
                cells: 64,
                owners: 64,
            },
            &mut budget,
        )
        .unwrap();
    assert_eq!(ok_receipt.step(), 2);
    assert_eq!(owned.step(), 2);
    assert!(midpoint_model.units().duration_significand.get() > 0);
}

fn drag_model() -> (PeriodicMhd3, StepLimits) {
    let grid = Grid3::new(
        [4; 3],
        [4.0; 3],
        GridLimits {
            cells: 64,
            faces: 192,
        },
    )
    .unwrap();
    let conductivity: Vec<_> = grid
        .faces()
        .map(|face| 1.0 + grid.coordinates(face.tail()).unwrap()[0] as f64)
        .collect();
    let model = PeriodicMhd3::new(grid, 1.0, 1.0, &conductivity, [0.0, 1.0, 0.0]).unwrap();
    let limits = StepLimits {
        fluid: Stokes3Limits {
            workspace_values: 100_000,
            momentum: 1e-9,
            divergence: 1e-10,
            velocity_imaginary: 1e-12,
            pressure_imaginary: 1e-12,
            work_balance: 1e-9,
        },
        electric: SolveOptions {
            tolerance_amperes: 1e-12,
            max_iterations: 200,
        },
        coupling_iterations: NonZeroU32::new(64).unwrap(),
        energy_joules: 1e-9,
    };
    (model, limits)
}

#[test]
fn accepted_step_leaves_the_first_load_of_the_next_one() {
    let (model, limits) = drag_model();
    let initial = uniform_x(&model, 1.0);
    let model = std::sync::Arc::new(model);
    let mut owned = OwnedMhdState::new(model.clone(), initial.clone(), 0.0, 1e-10).unwrap();
    let mut state = model.state(initial, 0.0, 1e-10).unwrap();
    let default = model.default_induction();
    let tighter = SolveOptions {
        tolerance_amperes: 1e-13,
        ..limits.electric
    };
    let shorter = SolveOptions {
        max_iterations: 199,
        ..tighter
    };
    // The first step and each changed input need one solve more than their trials.
    for (induction, electric, extra) in [
        (default, limits.electric, 1),
        (default, limits.electric, 0),
        ([0.0, 0.5, 0.5], limits.electric, 1),
        ([0.0, 0.5, 0.5], limits.electric, 0),
        ([0.0, 0.5, 0.5], tighter, 1),
        ([0.0, 0.5, 0.5], tighter, 0),
        ([0.0, 0.5, 0.5], shorter, 1),
        ([0.0, 0.5, 0.5], shorter, 0),
    ] {
        let limits = StepLimits { electric, ..limits };
        let solves = |budget: &StepBudget| {
            budget
                .potential_solves
                .load(std::sync::atomic::Ordering::Relaxed)
        };
        let mut budget = StepBudget::new(1_000_000);
        let receipt = state
            .advance_with_induction(0.05, induction, limits, &mut budget)
            .unwrap();
        assert_eq!(solves(&budget), receipt.coupling_iterations() + extra);
        let mut budget = StepBudget::new(1_000_000);
        let receipt = owned
            .advance_with_induction(0.05, induction, limits, &mut budget)
            .unwrap();
        assert_eq!(solves(&budget), receipt.coupling_iterations() + extra);
    }
}

#[test]
fn retained_load_never_changes_a_step() {
    let (model, limits) = drag_model();
    let model = std::sync::Arc::new(model);
    let initial = uniform_x(&model, 1.0);
    let mut state = model.state(initial.clone(), 0.0, 1e-10).unwrap();
    let mut fresh = model.state(initial.clone(), 0.0, 1e-10).unwrap();
    let mut owned = OwnedMhdState::new(model.clone(), initial, 0.0, 1e-10).unwrap();
    let start = owned.checkpoint().unwrap();
    let words = |field: &[f64]| field.iter().map(|x| x.to_bits()).collect::<Vec<_>>();
    let one_trial = StepLimits {
        coupling_iterations: NonZeroU32::new(1).unwrap(),
        ..limits
    };
    let turned = Some([0.5, 0.0, 1.0]);
    let mut refused = 0;
    for (induction, limits, mixed) in [
        (None, limits, false),
        (None, limits, false),
        // A refusal consumes the load but not the velocity.
        (None, one_trial, false),
        (None, limits, false),
        (turned, limits, false),
        (turned, limits, true),
        (turned, limits, false),
        (None, limits, false),
    ] {
        fresh.load = None;
        let mut results = Vec::new();
        for state in [&mut state, &mut fresh] {
            let mut history = CouplingWorkspace::for_model(&model, 2).unwrap();
            let mut budget = StepBudget::new(1_000_000);
            let (scratch, mixer) = if mixed {
                let (s, h) = history.split_mut();
                (Some(s), Some(h))
            } else {
                (None, None)
            };
            let result = state.advance_inner(0.05, induction, limits, &mut budget, scratch, mixer);
            let result = result.map(|r| (r.coupling_iterations(), *r.energy()));
            results.push((format!("{result:?}"), budget.remaining()));
        }
        let mut history = CouplingWorkspace::for_model(&model, 2).unwrap();
        let mut budget = StepBudget::new(1_000_000);
        let b = induction.unwrap_or(model.default_induction());
        let result = if mixed {
            owned.advance_with_anderson_with_induction(0.05, b, limits, &mut history, &mut budget)
        } else {
            let result = owned.advance_with_induction(0.05, b, limits, &mut budget);
            result.map_err(CouplingError::from)
        };
        let result = result
            .map(|r| (r.coupling_iterations(), *r.energy()))
            .map_err(|error| match error {
                CouplingError::Solve(error) => error,
                error => panic!("{error}"),
            });
        results.push((format!("{result:?}"), budget.remaining()));
        assert!(results.windows(2).all(|pair| pair[0] == pair[1]));
        refused += u32::from(result.is_err());
        for (velocity, pressure) in [
            (state.velocity(), state.pressure()),
            (owned.velocity(), owned.pressure()),
        ] {
            assert_eq!(words(velocity), words(fresh.velocity()));
            assert_eq!(words(pressure), words(fresh.pressure()));
        }
    }
    assert_eq!(refused, 1);

    // A restored velocity needs its own load.
    let mut budget = StepBudget::new(1_000_000);
    owned.restore_checkpoint(&start).unwrap();
    let mut first = model.state(start.velocity().to_vec(), 0.0, 1e-10).unwrap();
    owned.advance(0.05, limits, &mut budget).unwrap();
    first.advance(0.05, limits, &mut budget).unwrap();
    assert_eq!(words(owned.velocity()), words(first.velocity()));
}

#[test]
fn quasi_static_workspace_reuses_scratch_and_matches_unpooled_steps_bit_for_bit() {
    use std::sync::Arc;

    let grid = Grid3::new(
        [3; 3],
        [3.0; 3],
        GridLimits {
            cells: 27,
            faces: 81,
        },
    )
    .unwrap();
    let model = Arc::new(PeriodicMhd3::new(grid, 2.0, 0.125, &[3.0; 81], [0.0, 1.0, 0.0]).unwrap());
    let other_grid = Grid3::new(
        [4, 3, 3],
        [4.0, 3.0, 3.0],
        GridLimits {
            cells: 36,
            faces: 108,
        },
    )
    .unwrap();
    let other_model =
        PeriodicMhd3::new(other_grid, 2.0, 0.125, &[3.0; 108], [0.0, 1.0, 0.0]).unwrap();

    assert!(matches!(
        QuasiStaticWorkspace::with_anderson(&model, 0),
        Err(CouplingError::Depth(0))
    ));
    assert!(matches!(
        QuasiStaticWorkspace::with_anderson(&model, CouplingWorkspace::max_depth() + 1),
        Err(CouplingError::Depth(_))
    ));

    let velocity: Vec<f64> = model
        .grid()
        .faces()
        .map(|face| match face.axis() {
            Axis3::X => 1.0,
            Axis3::Y | Axis3::Z => 0.0,
        })
        .collect();
    let limits = StepLimits {
        fluid: Stokes3Limits {
            workspace_values: 100_000,
            momentum: 1e-12,
            divergence: 1e-12,
            velocity_imaginary: 1e-12,
            pressure_imaginary: 1e-12,
            work_balance: 1e-9,
        },
        electric: SolveOptions {
            tolerance_amperes: 1e-12,
            max_iterations: 200,
        },
        coupling_iterations: NonZeroU32::new(20).unwrap(),
        energy_joules: 1e-9,
    };

    let mut wrong_ws = QuasiStaticWorkspace::for_model(&other_model).unwrap();
    assert_eq!(wrong_ws.anderson_depth(), None);
    let mut owned_err =
        OwnedMhdState::new(Arc::clone(&model), velocity.clone(), 0.0, 1e-12).unwrap();
    let mut untouched_budget = StepBudget::new(100);
    assert!(matches!(
        owned_err.advance_with_workspace(0.05, limits, &mut wrong_ws, &mut untouched_budget),
        Err(CouplingError::FaceCount {
            expected: 81,
            actual: 108,
        })
    ));
    assert_eq!(untouched_budget.remaining(), 100);

    // Picard workspace: bit-identical across default induction, induction override, and refused retry,
    // with zero scratch buffer reallocations.
    let mut picard_ws = QuasiStaticWorkspace::for_model(&model).unwrap();
    let initial_ptrs = picard_ws.scratch_ptrs();
    let mut owned_ws =
        OwnedMhdState::new(Arc::clone(&model), velocity.clone(), 0.0, 1e-12).unwrap();
    let mut owned_ref =
        OwnedMhdState::new(Arc::clone(&model), velocity.clone(), 0.0, 1e-12).unwrap();
    let mut state_ws = model.state(velocity.clone(), 0.0, 1e-12).unwrap();

    for (idx, induction) in [None, Some([0.0, 1.5, 0.25]), Some([0.0, 1.5, 0.25])]
        .into_iter()
        .enumerate()
    {
        let mut b_ws = StepBudget::new(1_000_000);
        let mut b_ref = StepBudget::new(1_000_000);
        let mut b_state = StepBudget::new(1_000_000);
        let r_ws = match induction {
            None => owned_ws
                .advance_with_workspace(0.05, limits, &mut picard_ws, &mut b_ws)
                .unwrap(),
            Some(b) => owned_ws
                .advance_with_induction_and_workspace(0.05, b, limits, &mut picard_ws, &mut b_ws)
                .unwrap(),
        };
        let r_ref = match induction {
            None => owned_ref.advance(0.05, limits, &mut b_ref).unwrap(),
            Some(b) => owned_ref
                .advance_with_induction(0.05, b, limits, &mut b_ref)
                .unwrap(),
        };
        let r_state = match induction {
            None => state_ws
                .advance_with_workspace(0.05, limits, &mut picard_ws, &mut b_state)
                .unwrap(),
            Some(b) => state_ws
                .advance_with_induction_and_workspace(0.05, b, limits, &mut picard_ws, &mut b_state)
                .unwrap(),
        };
        assert_eq!(
            picard_ws.scratch_ptrs(),
            initial_ptrs,
            "step {idx} reallocated Picard scratch"
        );
        assert_eq!(b_ws.remaining(), b_ref.remaining());
        assert_eq!(b_state.remaining(), b_ref.remaining());
        assert_eq!(r_ws.coupling_iterations(), r_ref.coupling_iterations());
        assert_eq!(r_ws.energy(), r_ref.energy());
        assert_eq!(
            r_ws.cell_ohmic_heat()
                .iter()
                .map(|v| v.to_bits())
                .collect::<Vec<_>>(),
            r_ref
                .cell_ohmic_heat()
                .iter()
                .map(|v| v.to_bits())
                .collect::<Vec<_>>()
        );
        assert_eq!(r_state.energy(), r_ref.energy());
        assert_eq!(
            owned_ws
                .velocity()
                .iter()
                .map(|v| v.to_bits())
                .collect::<Vec<_>>(),
            owned_ref
                .velocity()
                .iter()
                .map(|v| v.to_bits())
                .collect::<Vec<_>>()
        );
        assert_eq!(
            state_ws
                .velocity()
                .iter()
                .map(|v| v.to_bits())
                .collect::<Vec<_>>(),
            owned_ref
                .velocity()
                .iter()
                .map(|v| v.to_bits())
                .collect::<Vec<_>>()
        );
    }

    // Refused EnergyCheck::Step trial after heat construction leaves installed state intact,
    // keeps scratch buffers un-reallocated, and a subsequent retry matches an unpooled step.
    let retry_induction = [0.0, 1.25, 0.0];
    let before_refusal = owned_ws.velocity().to_vec();
    let before_step = owned_ws.step();
    let mut b_retry_ref = StepBudget::new(1_000_000);
    let r_retry_ref = owned_ref
        .advance_with_induction(0.05, retry_induction, limits, &mut b_retry_ref)
        .unwrap();
    let tight_energy = StepLimits {
        coupling_iterations: NonZeroU32::new(r_retry_ref.coupling_iterations()).unwrap(),
        energy_joules: r_retry_ref.energy().balance().abs() * 0.5,
        ..limits
    };
    let mut b_fail = StepBudget::new(1_000_000);
    let refusal = owned_ws
        .advance_with_induction_and_workspace(
            0.05,
            retry_induction,
            tight_energy,
            &mut picard_ws,
            &mut b_fail,
        )
        .unwrap_err();
    assert!(
        matches!(
            refusal,
            CouplingError::Solve(Error::Energy {
                check: EnergyCheck::Step,
                ..
            })
        ),
        "expected EnergyCheck::Step refusal (balance={}), got {refusal:?}",
        r_retry_ref.energy().balance()
    );
    assert_eq!(picard_ws.scratch_ptrs(), initial_ptrs);
    assert_eq!(owned_ws.step(), before_step);
    assert_eq!(owned_ws.velocity(), before_refusal.as_slice());

    let mut b_retry_ws = StepBudget::new(1_000_000);
    let r_retry_ws = owned_ws
        .advance_with_induction_and_workspace(
            0.05,
            retry_induction,
            limits,
            &mut picard_ws,
            &mut b_retry_ws,
        )
        .unwrap();
    assert_eq!(picard_ws.scratch_ptrs(), initial_ptrs);
    assert_eq!(b_retry_ws.remaining(), b_retry_ref.remaining());
    assert_eq!(
        r_retry_ws.coupling_iterations(),
        r_retry_ref.coupling_iterations()
    );
    assert_eq!(r_retry_ws.energy(), r_retry_ref.energy());
    assert_eq!(
        r_retry_ws
            .cell_ohmic_heat()
            .iter()
            .map(|v| v.to_bits())
            .collect::<Vec<_>>(),
        r_retry_ref
            .cell_ohmic_heat()
            .iter()
            .map(|v| v.to_bits())
            .collect::<Vec<_>>()
    );

    // Anderson workspace: bit-identical to CouplingWorkspace with zero scratch reallocations.
    let mut anderson_ws = QuasiStaticWorkspace::with_anderson(&model, 3).unwrap();
    assert_eq!(anderson_ws.anderson_depth(), Some(3));
    let anderson_ptrs = anderson_ws.scratch_ptrs();
    let mut coupling_ws = CouplingWorkspace::for_model(&model, 3).unwrap();
    let coupling_ptrs = coupling_ws.scratch_ptrs();

    let mut owned_aws =
        OwnedMhdState::new(Arc::clone(&model), velocity.clone(), 0.0, 1e-12).unwrap();
    let mut owned_cws = OwnedMhdState::new(Arc::clone(&model), velocity, 0.0, 1e-12).unwrap();
    let mut b_aws = StepBudget::new(1_000_000);
    let mut b_cws = StepBudget::new(1_000_000);
    let r_aws = owned_aws
        .advance_with_induction_and_workspace(
            0.05,
            [0.0, 2.0, 0.5],
            limits,
            &mut anderson_ws,
            &mut b_aws,
        )
        .unwrap();
    let r_cws = owned_cws
        .advance_with_anderson_with_induction(
            0.05,
            [0.0, 2.0, 0.5],
            limits,
            &mut coupling_ws,
            &mut b_cws,
        )
        .unwrap();
    assert_eq!(anderson_ws.scratch_ptrs(), anderson_ptrs);
    assert_eq!(coupling_ws.scratch_ptrs(), coupling_ptrs);
    assert_eq!(b_aws.remaining(), b_cws.remaining());
    assert_eq!(r_aws.energy(), r_cws.energy());
    assert_eq!(
        owned_aws
            .velocity()
            .iter()
            .map(|v| v.to_bits())
            .collect::<Vec<_>>(),
        owned_cws
            .velocity()
            .iter()
            .map(|v| v.to_bits())
            .collect::<Vec<_>>()
    );
}
