//! Did the dye mix or just pass the probe?
//! Run `cargo run --release --example tracer_mixing`.

use std::{
    error::Error,
    f64::consts::TAU,
    io::{self, Write},
};

use navier::flow::{Domain, Flow, Side, TimeStep, Viscosity};

struct Reading {
    time: f64,
    probe: f64,
    mean: f64,
    remaining: f64,
    continuum: f64,
}

fn measure(nx: usize, kappa: f64) -> Result<Vec<Reading>, Box<dyn Error>> {
    let mut flow = Flow::new(
        Domain::periodic([1.0, 0.25])?,
        [nx, 4],
        Viscosity::ZERO,
        |axis, _| [1.0, 0.0][axis],
    )?
    .with_scalar(
        kappa,
        |_, _| Side::Insulated,
        |[x, _]| 0.5 + 0.5 * (TAU * x).cos(),
    )?;
    let probe = flow.probe([0.0, 0.125])?;
    let initial = flow.scalar_statistics().ok_or("missing dye")?.variance;
    let mut readings = Vec::with_capacity(4);
    let mut run = flow.sample_every(0.25, 4, TimeStep::Cfl(0.5))?;
    while let Some(state) = run.next_sample()? {
        let time = state.time();
        let dye = state.scalar_statistics().ok_or("missing dye")?;
        readings.push(Reading {
            time,
            probe: probe.sample_flow(state)?.scalar.ok_or("missing sample")?,
            mean: dye.mean,
            remaining: dye.variance / initial,
            // The amplitude decays at kappa times the squared wave number.
            continuum: (-2.0 * kappa * TAU * TAU * time).exp(),
        });
    }
    Ok(readings)
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut out = io::stdout().lock();
    writeln!(
        out,
        "nx,kappa,time,probe,mean,variance_ratio,continuum_ratio"
    )?;
    for nx in [16, 32, 64] {
        for kappa in [0.0, 0.01] {
            for s in measure(nx, kappa)? {
                writeln!(
                    out,
                    "{nx},{kappa:.2},{:.2},{:.8},{:.8},{:.8},{:.8}",
                    s.time, s.probe, s.mean, s.remaining, s.continuum
                )?;
            }
        }
    }
    Ok(out.flush()?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_probe_crosses_the_mean_even_without_diffusion() {
        let carried = measure(64, 0.0).unwrap();
        let mixed = measure(64, 0.01).unwrap();
        for run in [&carried, &mixed] {
            assert!((run[0].probe - 0.5).abs() < 0.002);
            assert!(run.iter().all(|s| (s.mean - 0.5).abs() < 1e-12));
        }
        assert!(carried[3].probe > 0.99 && carried[3].remaining > 0.999);
        assert!(mixed[3].remaining < 0.46);
    }

    #[test]
    fn variance_decay_approaches_the_diffusive_solution() {
        for kappa in [0.0, 0.01] {
            let errors = [16, 32, 64].map(|nx| {
                let wave = measure(nx, kappa).unwrap();
                let last = wave.last().unwrap();
                (last.remaining - last.continuum).abs()
            });
            assert!(errors[0] > errors[1] && errors[1] > errors[2]);
            assert!(errors[2] < 0.001);
        }
    }
}
