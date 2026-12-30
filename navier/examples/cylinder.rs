//! A cylinder in a stream sheds vortices at a Reynolds number of 100. Prints its drag,
//! its lift and how often it sheds, and writes about two periods of the wake to a new
//! `cylinder.pvd`, for ParaView, in the directory named on the command line:
//! `cargo run --release --example cylinder -- /tmp`.

use navier::flow::{
    Domain, Flow, TimeStep, Viscosity,
    diagnostics::{Oscillation, vorticity},
    drag::fringe,
    io::Series,
};

/// Cells per diameter. The cylinder is one metre wide, the stream has 1 m/s.
const ACROSS: usize = 10;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let directory = std::env::args_os().nth(1).ok_or("name a directory")?;
    let mut series = Series::create(directory, "cylinder")?;
    let body = |[x, y]: [f64; 2]| (x - 8.0).hypot(y - 8.0) - 0.5;
    let stream = |axis: usize, _: [f64; 2]| [1.0, 0.0][axis];
    // By itself the wake would take long to lose its symmetry.
    let gust = |axis: usize, [x, y]: [f64; 2]| {
        let swirl = 0.5 * (-(x - 9.5).powi(2) - (y - 8.0).powi(2)).exp();
        [1.0, swirl][axis]
    };
    let sides = Domain::periodic([32.0, 16.0])?;
    let mut flow = Flow::new(
        sides,
        [32 * ACROSS, 16 * ACROSS],
        Viscosity::new(0.01)?,
        gust,
    )?
    .with_body(8.0 * ACROSS as f64, body)?
    // The box is periodic: this keeps the wake from coming in again.
    .with_drag(fringe(0, 28.0..32.0, 4.0), stream)?;

    let size = TimeStep::Cfl(0.8);
    flow.run_until(60.0, size, |_, _| {})?;
    let (mut drag, mut lift) = (Vec::new(), Vec::new());
    for half in 121..=200 {
        flow.run_until(0.5 * f64::from(half), size, |flow, report| {
            let [along, across] = flow.drag_force(0).expect("the body came first");
            // Coefficients: over half the squared speed and the width.
            drag.push((report.time, 2.0 * along));
            lift.push((report.time, 2.0 * across));
        })?;
        if half > 176 {
            series.append(&flow, &[("vorticity", &vorticity(flow.velocity())?)])?;
        }
    }
    let of = |samples: &[_]| Oscillation::of(samples).ok_or("the wake does not swing regularly");
    let (drag, lift) = (of(&drag)?, of(&lift)?);
    println!("drag coefficient {:.3}", drag.mean);
    println!(
        "lift coefficient {:.3}, root mean square about its mean",
        lift.deviation
    );
    println!("Strouhal number  {:.3}", lift.frequency);
    Ok(())
}
