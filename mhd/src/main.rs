//! Run a periodic magnetic shear damping benchmark.

use std::io::{self, Write};
use std::num::NonZeroU32;
use std::process::ExitCode;

use mhd::{
    Axis3, Grid3, GridLimits, PeriodicMhd3, SolveOptions, StepBudget, StepLimits, Stokes3Limits,
};

const USAGE: &str = "Usage: mhd [steps]\nRun the periodic magnetic shear benchmark for 1 to 1000 steps (default 4).";

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let steps = match (args.next(), args.next()) {
        (None, None) => 4,
        (Some(arg), None) if arg == "--help" || arg == "-h" => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        (Some(arg), None) => match arg.to_str().and_then(|arg| arg.parse::<u32>().ok()) {
            Some(steps @ 1..=1000) => steps,
            _ => {
                eprintln!("{USAGE}");
                return ExitCode::from(2);
            }
        },
        _ => {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
    };

    match run(steps, io::stdout().lock()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("mhd: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run(steps: u32, mut output: impl Write) -> Result<(), Box<dyn std::error::Error>> {
    let grid = Grid3::new(
        [4; 3],
        [4.0, 8.0, 12.0],
        GridLimits {
            cells: 64,
            faces: 192,
        },
    )?;
    let velocity = grid
        .faces()
        .map(|face| match face.axis() {
            Axis3::X => [1.0, 0.0, -1.0, 0.0][grid.coordinates(face.tail()).unwrap()[1]],
            Axis3::Y | Axis3::Z => 0.0,
        })
        .collect();
    let model = PeriodicMhd3::new(grid, 2.0, 0.15, &[3.0; 192], [0.0, 1.0, 0.0])?;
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
    let mut state = model.state(velocity, 0.0, limits.fluid.divergence)?;
    writeln!(
        output,
        "step,time_s,kinetic_J,ohmic_J,viscous_J,balance_J,momentum_m_s2,current_A"
    )?;
    for _ in 0..steps {
        let step = state.advance(0.05, limits, &mut StepBudget::new(1_000_000))?;
        writeln!(
            output,
            "{},{:.12e},{:.12e},{:.12e},{:.12e},{:.12e},{:.12e},{:.12e}",
            step.step,
            step.endpoint_time,
            step.energy.kinetic_after,
            step.energy.ohmic_heat,
            step.energy.viscous_dissipation,
            step.energy.balance,
            step.max_momentum_residual,
            step.electric().max_residual_amperes(),
        )?;
    }
    output.flush()?;
    Ok(())
}
