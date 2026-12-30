//! A centreline speed can hide the profile error of a plane channel.
//! Double the resolution at fixed Reynolds number and measure both.
//! `cargo run --release --example channel_refinement`

mod restart;

use std::{
    error::Error,
    io::{self, Write},
};

use navier::flow::{Case, SampleTimes, TimeStep, diagnostics::Trace};

struct Reading {
    time: f64,
    centre: f64,
    error: f64,
}

fn measure(channel: Case, height: usize) -> Result<Reading, Box<dyn Error>> {
    let mut flow = channel.build([2 * height, height])?;
    let centre = flow.probe([1.0, 0.5])?;
    let half = 0.5 / height as f64;
    let line = flow.probe_line([1.0, half], [1.0, 1.0 - half], height)?;

    let step = TimeStep::Cfl(0.8);
    let times = SampleTimes::new(0.0, 1.0, 36)?;
    flow.advance_to(4.0, step)?;
    let mut resumed = restart::resume(&flow)?;
    let mut energy = Trace::new(times.len())?;
    let mut run = times.run(&mut resumed, step)?;
    while let Some(state) = run.next_sample()? {
        flow.advance_to(state.time(), step)?;
        restart::check_state(&flow, state)?;
        energy.record(state.time(), state.kinetic_energy())?;
        if energy.is_steady(4, 0.0, 1e-9)? == Some(true) {
            let mut error = 0.0_f64;
            for ([_, y], sample) in line.sample_flow(state)? {
                let exact = 4.0 * y * (1.0 - y);
                error = error.max((sample.velocity[0] - exact).abs());
            }
            return Ok(Reading {
                time: state.time(),
                centre: centre.sample_flow(state)?.velocity[0],
                error,
            });
        }
    }
    Err("the sampled energy did not settle in the measurement window".into())
}

fn main() -> Result<(), Box<dyn Error>> {
    let channel = Case::PlanePoiseuille {
        reynolds: 10.0,
        aspect: 2.0,
    };
    let mut out = io::stdout().lock();
    writeln!(out, "ny,stop_time,centre_speed,max_profile_error")?;
    for n in [4, 8, 16] {
        let Reading {
            time,
            centre,
            error,
        } = measure(channel, n)?;
        writeln!(out, "{n},{time:.0},{centre:.12},{error:.12}")?;
    }
    Ok(out.flush()?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn grid_doubling_reveals_what_the_midpoint_hides() {
        let channel = Case::PlanePoiseuille {
            reynolds: 10.0,
            aspect: 2.0,
        };
        let coarse = measure(channel, 4).unwrap();
        let fine = measure(channel, 8).unwrap();
        // Linear interpolation cancels the h² offset halfway between layers.
        for reading in [&coarse, &fine] {
            assert!((reading.centre - 1.0).abs() < 1e-9);
        }
        assert!((coarse.error - 1.0 / 16.0).abs() < 1e-9);
        assert!((coarse.error / fine.error - 4.0).abs() < 1e-7);
    }
}
