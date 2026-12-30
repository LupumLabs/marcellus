//! Force an exact discrete shear mode for a quarter second. Restart on four
//! threads halfway through the pulse and again after switching it off. Compare
//! every field bit with an uninterrupted run and measure time error
//! against the solution of the spatially discrete equations.
//!
//! `cargo run --release --example pulse_restart > decay.csv`

use std::{
    error::Error,
    f64::consts::TAU,
    io::{self, Write},
};

use navier::flow::{Domain, Flow, Side, TimeStep, Viscosity};

mod restart;
use restart::{check_state, resume};

const GRID: [usize; 2] = [16, 32];
const NU: f64 = 0.012;
const KAPPA: f64 = 0.008;
const DRIVE: f64 = 1.5;
const HEATING: f64 = 0.5;
const SWITCH_OFF: f64 = 0.25;
const END: f64 = 1.0;
const STEP: TimeStep = TimeStep::Fixed(1.0 / 128.0);
// At a row centre the probe needs no interpolation across the sine wave.
const Y: f64 = 9.5 / GRID[1] as f64;

fn pulse() -> Result<Flow<2>, Box<dyn Error>> {
    let domain = Domain::periodic([1.0; 2])?;
    let mut flow = Flow::at_rest(domain, GRID, Viscosity::new(NU)?)?
        .with_body_force(|axis, [_, y]| {
            if axis == 0 {
                DRIVE * (TAU * y).sin()
            } else {
                0.0
            }
        })?
        .with_scalar(KAPPA, |_, _| Side::Insulated, |_| 0.0)?
        .with_scalar_source(|[_, y]| HEATING + (TAU * y).cos())?;
    flow.advance_to(SWITCH_OFF / 2.0, STEP)?;
    let mut resumed = resume(&flow)?;
    while let Some(step) = flow.step_until(SWITCH_OFF, STEP)? {
        if resumed.step_until(SWITCH_OFF, STEP)? != Some(step) {
            return Err(format!("forced step reports differ at t = {}", flow.time()).into());
        }
        check_state(&flow, &resumed)?;
    }
    // The physical pulse ends here, independently of either checkpoint.
    flow.clear_body_force();
    flow.clear_scalar_source();
    Ok(flow)
}

/// The transverse mode is an eigenvector of the second difference.
/// Its amplitude solves a' + decay * a = rate during the pulse.
fn mode(diffusivity: f64, rate: f64, time: f64) -> f64 {
    let h = 1.0 / GRID[1] as f64;
    let decay = diffusivity * (2.0 * (TAU * h / 2.0).sin() / h).powi(2);
    let on = time.min(SWITCH_OFF);
    let built = -rate * (-decay * on).exp_m1() / decay;
    built * (-decay * (time - on)).exp()
}

fn reference(time: f64) -> (f64, f64) {
    let (sin, cos) = (TAU * Y).sin_cos();
    let velocity = mode(NU, DRIVE, time) * sin;
    let scalar = HEATING * time.min(SWITCH_OFF) + mode(KAPPA, 1.0, time) * cos;
    (velocity, scalar)
}

fn compare(mut out: impl Write) -> Result<f64, Box<dyn Error>> {
    let mut serial = pulse()?;
    let mut resumed = resume(&serial)?;
    let probe = serial.probe([0.5, Y])?;
    let mut peak = 0.0_f64;
    writeln!(out, "time,u,temperature,exact_u,exact_temperature")?;
    loop {
        check_state(&serial, &resumed)?;
        let sample = probe.sample_flow(&resumed)?;
        let (u, t) = (
            sample.velocity[0],
            sample.scalar.expect("temperature attached"),
        );
        let (exact_u, exact_t) = reference(sample.time);
        peak = peak.max((u - exact_u).abs()).max((t - exact_t).abs());
        writeln!(
            out,
            "{:.7},{u:.12e},{t:.12e},{exact_u:.12e},{exact_t:.12e}",
            sample.time
        )?;
        let next = serial.step_until(END, STEP)?;
        if next != resumed.step_until(END, STEP)? {
            return Err(format!("step reports differ at t = {}", serial.time()).into());
        }
        if next.is_none() {
            break;
        }
    }
    out.flush()?;
    Ok(peak)
}

fn main() -> Result<(), Box<dyn Error>> {
    let peak = compare(io::stdout().lock())?;
    eprintln!("forced restart matched through t = {SWITCH_OFF}");
    eprintln!("restart matched through t = {END}, peak absolute probe error = {peak:.3e}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_pulse_heats_the_mean_and_both_modes_survive_restart() -> Result<(), Box<dyn Error>> {
        let serial = pulse()?;
        assert_eq!(serial.time(), SWITCH_OFF);
        assert!(serial.body_force().is_none());
        assert!(serial.scalar_source().is_none());
        let resumed = resume(&serial)?;
        check_state(&serial, &resumed)?;
        let field = resumed.scalar().unwrap();
        let total = field.values().iter().sum::<f64>() * field.layout().cell_volume();
        assert!((total - HEATING * SWITCH_OFF).abs() < 1e-13);
        assert!(resumed.kinetic_energy() > 0.0);
        Ok(())
    }

    #[test]
    fn the_restarted_decay_follows_the_discrete_mode() -> Result<(), Box<dyn Error>> {
        let peak = compare(io::sink())?;
        assert!(peak < 1e-8, "peak absolute error {peak}");
        Ok(())
    }
}
