//! A lid slides over a square cavity at a Reynolds number of 1000. Snapshots of the
//! first 50 s go to `cavity.pvd`, for ParaView, in the directory named on the command
//! line: `cargo run --release --example cavity -- /tmp`.

use navier::flow::{Case, TimeStep, diagnostics, io::Series};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let directory = std::env::args_os().nth(1).ok_or("name a directory")?;
    let mut flow = Case::LidDrivenCavity { reynolds: 1000.0 }.build([128; 2])?;
    let mut series = Series::create(directory, "cavity")?;
    let mut run = flow.sample_every(5.0, 10, TimeStep::Cfl(0.7))?;
    while let Some(flow) = run.next_sample()? {
        let time = flow.time();
        let pressure = flow.pressure()?;
        let vorticity = diagnostics::vorticity(flow.velocity())?;
        series.append(flow, &[("pressure", &pressure), ("vorticity", &vorticity)])?;
        let energy = flow.kinetic_energy();
        println!("{time:2} s: kinetic energy {energy:.4e} m4/s2");
    }
    Ok(())
}
