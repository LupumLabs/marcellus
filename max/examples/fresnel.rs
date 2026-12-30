//! A pulse at normal incidence on a dielectric interface.
//! Run with `cargo run --features field --example fresnel`.

use std::io::{self, Write};

use max::Axis;
use max::field::{Domain, Ends, Initial, Limits, Maxwell, Medium, Setup, TimeStep};

// A_z(x - t) has compact support in the incident medium. E_z = dA_z/dx
// there, with unit amplitude at the centre of the pulse.
fn incident(x: f64) -> (f64, f64) {
    let s = x - 0.5;
    let u = (s / 0.375).powi(2);
    let envelope = (1.0 - u).max(0.0);
    (s * envelope.powi(6), (1.0 - 13.0 * u) * envelope.powi(5))
}

struct Reading {
    reflected: f64,
    transmitted: f64,
    residual: f64,
}

const GRIDS: [usize; 4] = [128, 256, 512, 1024];

fn measure(n: usize) -> Result<Reading, Box<dyn std::error::Error>> {
    let setup = Setup::new(
        Domain::new([2.0, 1.0], [Ends::Open, Ends::Periodic]),
        [n, 1],
        TimeStep::Fixed(1.0 / n as f64),
        8.0,
        Limits::new(1024),
    )?;
    let left = Medium::new(1.0, 1.0)?;
    let right = Medium::new(4.0, 1.0)?;
    let mut solver = Maxwell::tm(
        &setup,
        |[x, _]| if x < 1.0 { left } else { right },
        Initial {
            electric: |_, [x, _]: [f64; 2]| incident(x).1,
            potential: |_, [x, _]: [f64; 2]| incident(x).0,
        },
    )?;
    let before = solver.energy();
    let mut outflow = 0.0;
    for _ in 0..n {
        outflow += solver.step()?.energy().outflow();
    }
    // The centre hits x = 1 at t = 1/2. The two outgoing waves travel
    // at 1 and 1/2 m/s. Neither has yet reached the outer boundary.
    let probe = |i| solver.electric(Axis::Z, [i, 0]).ok_or("missing TM probe");
    Ok(Reading {
        reflected: probe(n / 4)?,
        transmitted: probe(5 * n / 8)?,
        residual: solver.energy() - before + outflow,
    })
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    if std::env::args_os().nth(1).is_some() {
        return Err("usage: fresnel".into());
    }
    let mut csv = io::BufWriter::new(io::stdout().lock());
    writeln!(
        csv,
        "cells,reflected_V_per_m,transmitted_V_per_m,residual_J"
    )?;
    for n in GRIDS {
        let r = measure(n)?;
        writeln!(csv, "{n},{},{},{}", r.reflected, r.transmitted, r.residual)?;
    }
    csv.flush()?;
    Ok(())
}

#[test]
fn both_signed_amplitudes_converge_to_fresnel_at_second_order() {
    // Impedances 1 and 1/2 ohm. Tangential E and H are continuous.
    let reflection = (0.5 - 1.0) / (0.5 + 1.0);
    let transmission = 1.0 + reflection;
    let errors = GRIDS.map(|n| {
        let r = measure(n).unwrap();
        assert!(r.residual.abs() < 1e-12);
        [
            (r.reflected - reflection).abs(),
            (r.transmitted - transmission).abs(),
        ]
    });
    for i in 0..2 {
        assert!(errors[0][i] < 0.02);
        for pair in errors[1..].windows(2) {
            assert!(
                (3.4..4.5).contains(&(pair[0][i] / pair[1][i])),
                "{errors:?}"
            );
        }
        assert!(errors[3][i] < 0.0002, "{errors:?}");
    }
}
