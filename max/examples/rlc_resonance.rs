//! Measure the complex current of a series RLC circuit under a 1 V peak drive.
//! Run with `cargo run --release --example rlc_resonance`.
//! Append `-- --trace` for the first 16 cycles at the continuum resonance.

use std::{
    f64::consts::TAU,
    io::{self, Write},
};

use max::experiment::{SeriesRlc, SeriesState, TransientError};

const TANK: SeriesRlc = match SeriesRlc::new(10.0, 0.01, 1e-6) {
    Ok(circuit) => circuit,
    Err(_) => panic!("invalid series circuit"),
};

fn resonance() -> f64 {
    1.0 / (TANK.inductance() * TANK.capacitance()).sqrt()
}

/// Coefficients of cos and sin in the current, positive phase for lag.
#[derive(Default)]
struct Response {
    cosine: f64,
    sine: f64,
}

impl Response {
    fn predicted(omega: f64) -> Self {
        let r = TANK.resistance();
        let x = omega * TANK.inductance() - 1.0 / (omega * TANK.capacitance());
        let square = r * r + x * x;
        Self {
            cosine: r / square,
            sine: x / square,
        }
    }

    fn peak(&self) -> f64 {
        self.cosine.hypot(self.sine)
    }

    fn lag(&self) -> f64 {
        self.sine.atan2(self.cosine)
    }

    fn error(&self, other: &Self) -> f64 {
        (self.cosine - other.cosine).hypot(self.sine - other.sine) / other.peak()
    }
}

fn drive(step: u32, per_cycle: u32) -> (f64, f64) {
    let phase = TAU * (f64::from(step % per_cycle) + 0.5) / f64::from(per_cycle);
    phase.sin_cos()
}

fn response(omega: f64, per_cycle: u32) -> Result<(Response, Response), TransientError> {
    let dt = TAU / omega / f64::from(per_cycle);
    let mut run = TANK.start(dt, SeriesState::default())?;
    let mut current = Response::default();
    for n in 0..160 * per_cycle {
        let (s, c) = drive(n, per_cycle);
        let i = run.step(c)?.midpoint().current;
        if n >= 152 * per_cycle {
            current.cosine += i * c;
            current.sine += i * s;
        }
    }
    current.cosine /= 4.0 * f64::from(per_cycle);
    current.sine /= 4.0 * f64::from(per_cycle);
    // Midpoint differencing replaces jω by j(2/dt)tan(ω dt/2).
    let grid = Response::predicted(2.0 / dt * (omega * dt / 2.0).tan());
    Ok((current, grid))
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let mut csv = io::BufWriter::new(io::stdout().lock());
    match (args.next(), args.next()) {
        (None, None) => {
            writeln!(
                csv,
                "steps_per_cycle,frequency_Hz,peak_A,lag_rad,grid_A,grid_lag_rad,continuum_A,continuum_lag_rad,relative_error"
            )?;
            for ratio in [0.6, 0.8, 0.9, 0.95, 0.98, 1.0, 1.02, 1.05, 1.1, 1.2, 1.4] {
                let omega = resonance() * ratio;
                let exact = Response::predicted(omega);
                for n in [32, 64, 128, 256] {
                    let (m, grid) = response(omega, n)?;
                    writeln!(
                        csv,
                        "{n},{},{},{},{},{},{},{},{}",
                        omega / TAU,
                        m.peak(),
                        m.lag(),
                        grid.peak(),
                        grid.lag(),
                        exact.peak(),
                        exact.lag(),
                        m.error(&exact)
                    )?;
                }
            }
        }
        (Some(flag), None) if flag == "--trace" => {
            writeln!(
                csv,
                "step,end_s,source_mid_V,current_mid_A,voltage_mid_V,current_end_A,voltage_end_V,stored_J,work_J,heat_J,residual_J"
            )?;
            let mut run = TANK.start(TAU / resonance() / 64.0, SeriesState::default())?;
            for n in 0..16 * 64 {
                let (_, u) = drive(n, 64);
                let s = run.step(u)?;
                let e = s.energy();
                writeln!(
                    csv,
                    "{},{},{u},{},{},{},{},{},{},{},{}",
                    s.step(),
                    s.time(),
                    s.midpoint().current,
                    s.midpoint().voltage,
                    s.end().current,
                    s.end().voltage,
                    e.after(),
                    e.work(),
                    e.heat(),
                    e.residual()
                )?;
            }
        }
        _ => return Err("usage: rlc_resonance [--trace]".into()),
    }
    csv.flush()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn measured_phasor_tracks_the_grid_and_converges_at_resonance() {
        for ratio in [0.8, 1.0, 1.2] {
            let omega = resonance() * ratio;
            let exact = Response::predicted(omega);
            let errors = [32, 64, 128, 256].map(|n| {
                let (m, grid) = response(omega, n).unwrap();
                assert!(m.error(&grid) < 1e-12);
                m.error(&exact)
            });
            for pair in errors.windows(2) {
                assert!((3.8..4.2).contains(&(pair[0] / pair[1])), "{errors:?}");
            }
        }
    }
}
