//! Air between a warm floor and a cold ceiling turns over in rolls, at a Rayleigh number
//! of 100,000. Prints how much more heat they carry than still air would, and writes
//! the temperature and the velocity to a new `convection.pvd`, for ParaView, in the
//! directory named on the command line: `cargo run --release --example convection -- /tmp`.

use std::f64::consts::PI;

use navier::flow::{Domain, Flow, Side, TimeStep, Viscosity, Wall, io::Series};

/// Cells from the floor to the ceiling, one metre apart.
const HEIGHT: usize = 64;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let directory = std::env::args_os().nth(1).ok_or("name a directory")?;
    let mut series = Series::create(directory, "convection")?;
    let (rayleigh, prandtl) = (1e5_f64, 0.71);
    // The buoyancy of the whole temperature difference is 1 m/s².
    let viscosity = (prandtl / rayleigh).sqrt();
    let plates = |_, wall| match wall {
        Wall::Lower => Side::Held(0.5),
        Wall::Upper => Side::Held(-0.5),
    };
    let ripple = |[x, y]: [f64; 2]| 0.5 - y + 0.01 * (PI * x).cos() * (PI * y).sin();
    let room = Domain::channel([4.0, 1.0])?;
    let mut flow = Flow::at_rest(room, [4 * HEIGHT, HEIGHT], Viscosity::new(viscosity)?)?
        .with_scalar(viscosity / prandtl, plates, ripple)?
        .with_buoyancy([0.0, 1.0])?;
    for second in 0..=100 {
        flow.run_until(f64::from(second), TimeStep::Cfl(0.9), |_, _| {})?;
        if second % 2 == 0 {
            let temperature = flow.scalar().expect("it was given above");
            series.append(&flow, &[("temperature", temperature)])?;
        }
        if second % 20 == 0 {
            let nusselt = flow.nusselt(1).expect("both plates are held");
            println!("{second:3} s: Nusselt number {nusselt:.3}");
        }
    }
    Ok(())
}
