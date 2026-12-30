//! Run a periodic magnetic shear damping benchmark.

use std::io::{self, Write};
use std::process::ExitCode;

use mhd::{
    case::{Case, grid},
    interop::Axis3,
};

const USAGE: &str = "Usage: mhd [steps]\nRun the periodic magnetic shear benchmark for 1 to 1000 steps (default 4).";

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let steps = match (args.next(), args.next()) {
        (None, None) => 4,
        (Some(arg), None) if arg == "--help" || arg == "-h" => {
            return finish(writeln!(io::stdout().lock(), "{USAGE}").map_err(Into::into));
        }
        (Some(arg), None) => match arg.to_str().and_then(|arg| arg.parse::<u32>().ok()) {
            Some(steps @ 1..=1000) => steps,
            _ => {
                report(USAGE);
                return ExitCode::from(2);
            }
        },
        _ => {
            report(USAGE);
            return ExitCode::from(2);
        }
    };

    finish(run(steps, io::stdout().lock()))
}

/// Write to standard error. A failed write must not change the exit code.
fn report(message: &str) {
    let _ = writeln!(io::stderr().lock(), "{message}");
}

fn finish(result: Result<(), Box<dyn std::error::Error>>) -> ExitCode {
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            report(&format!("mhd: {error}"));
            ExitCode::FAILURE
        }
    }
}

fn run(steps: u32, mut output: impl Write) -> Result<(), Box<dyn std::error::Error>> {
    let mesh = grid([4; 3], [4.0, 8.0, 12.0])?;
    let case = Case::uniform(mesh, 2.0, 0.15, 3.0, [0.0, 1.0, 0.0])?;
    let grid = case.model().grid();
    let velocity = grid
        .faces()
        .map(|face| match face.axis() {
            Axis3::X => [1.0, 0.0, -1.0, 0.0][grid.coordinates(face.tail()).unwrap()[1]],
            Axis3::Y | Axis3::Z => 0.0,
        })
        .collect();
    let mut state = case
        .model()
        .state(velocity, 0.0, case.limits().fluid.divergence)?;
    writeln!(
        output,
        "step,time_s,kinetic_J,ohmic_J,viscous_J,balance_J,momentum_m_s2,current_A"
    )?;
    for _ in 0..steps {
        let step = state.advance(0.05, case.limits(), &mut case.budget()?)?;
        writeln!(
            output,
            "{},{:.12e},{:.12e},{:.12e},{:.12e},{:.12e},{:.12e},{:.12e}",
            step.step(),
            step.endpoint_time(),
            step.energy().kinetic_after(),
            step.energy().ohmic_heat(),
            step.energy().viscous_dissipation(),
            step.energy().balance(),
            step.max_momentum_residual(),
            step.electric().max_residual_amperes(),
        )?;
    }
    output.flush()?;
    Ok(())
}
