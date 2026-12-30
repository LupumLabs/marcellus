//! What happens when the drive stops? Keep a driven control on the same clock.
//! Run `cargo run --release --example channel_shutdown`.

use std::{
    error::Error,
    f64::consts::PI,
    io::{self, Write},
};

use navier::flow::{Case, SampleTimes, TimeStep};

const RE: f64 = 10.0;

/// After shutdown the steady parabola 4y(1-y) diffuses between fixed walls.
/// Each odd sine coefficient 32/(kπ)³ contributes another factor 2/(kπ)
/// to the mean. At elapsed times ≥ 0.5 the discarded tail is below 1e-25.
fn continuum(elapsed: f64) -> f64 {
    [1, 3, 5, 7, 9]
        .into_iter()
        .map(|k| {
            let wave = f64::from(k) * PI;
            64.0 / wave.powi(4) * (-wave * wave * elapsed / RE).exp()
        })
        .sum()
}

struct Reading {
    elapsed: f64,
    driven: f64,
    coasting: f64,
}

fn measure(ny: usize) -> Result<Vec<Reading>, Box<dyn Error>> {
    let case = Case::PlanePoiseuille {
        reynolds: RE,
        aspect: 2.0,
    };
    let mut control = case.build([2 * ny, ny])?;
    let step = TimeStep::Cfl(0.8);
    control.advance_to(32.0, step)?;
    let mut trial = control.try_fork()?;
    trial.set_force([0.0; 2])?;

    let switch = control.time();
    let grid = SampleTimes::new(switch, 0.5, 6)?;
    let mut readings = Vec::with_capacity(grid.len());
    for time in grid {
        control.advance_to(time, step)?;
        trial.advance_to(time, step)?;
        readings.push(Reading {
            elapsed: time - switch,
            driven: control.bulk_velocity()[0],
            coasting: trial.bulk_velocity()[0],
        });
    }
    Ok(readings)
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut out = io::stdout().lock();
    writeln!(out, "ny,elapsed,driven,coasting,continuum_coasting")?;
    for ny in [4, 8, 16] {
        for s in measure(ny)? {
            writeln!(
                out,
                "{ny},{:.1},{:.8},{:.8},{:.8}",
                s.elapsed,
                s.driven,
                s.coasting,
                continuum(s.elapsed)
            )?;
        }
    }
    Ok(out.flush()?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_undriven_branch_decays_and_its_error_shrinks_on_refinement() {
        let mut previous = f64::INFINITY;
        for ny in [4, 8, 16] {
            let rows = measure(ny).unwrap();
            assert_eq!(rows.len(), 6);
            let steady = 2.0 / 3.0 + 4.0 / (3.0 * (ny * ny) as f64);
            let mut last_speed = steady;
            let mut error = 0.0_f64;
            for row in rows {
                assert!((row.driven - steady).abs() < 1e-10);
                assert!(0.0 < row.coasting && row.coasting < last_speed);
                last_speed = row.coasting;
                error = error.max((row.coasting - continuum(row.elapsed)).abs());
            }
            assert!(error < previous / 3.0, "ny={ny} error={error}");
            previous = error;
        }
        assert!(previous < 0.006);
    }
}
