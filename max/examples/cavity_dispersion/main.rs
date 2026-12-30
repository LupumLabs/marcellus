//! Dispersion of the TM(2,1) resonance of a rectangular vacuum cavity.
//! Run with `cargo run --release --features field --example cavity_dispersion`.
//! Append `-- --trace` to sample the finest grid every 0.1 ns.

use std::{
    f64::consts::PI,
    io::{self, Write},
};

use max::{
    experiment::{Sample, Schedule},
    field::{Limits, Medium, TimeStep},
};

mod cavity;
mod fit;

use cavity::{Cavity, CavityReading};

const CASE: Cavity = Cavity {
    lengths: [0.60, 0.45],
    mode: [2, 1],
    medium: Medium::VACUUM,
    peak: 3.0,
};

struct Measurement {
    dt: f64,
    measured: f64,
    grid: f64,
    continuum: f64,
    max_field_error: f64,
    energy_drift: f64,
}

fn measure(
    scale: usize,
    mut observe: impl FnMut(Sample, CavityReading, f64) -> io::Result<()>,
) -> Result<Measurement, Box<dyn std::error::Error>> {
    let mut mode = CASE.start(
        [16 * scale, 12 * scale],
        TimeStep::Cfl(0.8),
        4e-8,
        Limits::new(64 * 48),
    )?;
    let dt = mode.field().dt();
    let schedule = Schedule::new(dt, 1e-10, 256 * scale as u64)?;
    let start = mode.field().energy();
    let edge = [4 * scale, 6 * scale];
    let (mut previous, mut now) = (0.0, 0.0);
    let mut sums = (0.0, 0.0);
    let mut max_field_error = 0.0_f64;
    let mut energy_drift = 0.0_f64;
    for step in 0..=schedule.steps() {
        if step != 0 {
            mode.step()?;
        }
        let reading = mode.probe(edge).ok_or("missing cavity probe")?;
        let energy = mode.field().energy();
        // Fit every step, including those between displayed samples.
        if step >= 2 {
            sums = fit::accumulate(sums, previous, now, reading.electric);
        }
        (previous, now) = (now, reading.electric);
        max_field_error = max_field_error.max((now - reading.grid).abs());
        energy_drift = energy_drift.max(((energy - start) / start).abs());
        if let Some(sample) = schedule.at(step) {
            observe(sample, reading, energy)?;
        }
    }
    let coefficient = fit::coefficient(sums);
    if !(0.0 < coefficient && coefficient < 1.0) {
        return Err("expected a resolved oscillation".into());
    }
    Ok(Measurement {
        dt,
        measured: coefficient.sqrt().asin() / PI / dt,
        grid: mode.grid_hz(),
        continuum: mode.continuum_hz(),
        max_field_error,
        energy_drift,
    })
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let mut csv = io::BufWriter::new(io::stdout().lock());
    match (args.next(), args.next()) {
        (None, None) => {
            writeln!(
                csv,
                "nx,ny,dt_s,measured_Hz,grid_Hz,continuum_Hz,relative_error,max_grid_error_V_per_m,max_relative_energy_drift"
            )?;
            for scale in [1, 2, 4] {
                let m = measure(scale, |_, _, _| Ok(()))?;
                writeln!(
                    csv,
                    "{},{},{},{},{},{},{},{},{}",
                    16 * scale,
                    12 * scale,
                    m.dt,
                    m.measured,
                    m.grid,
                    m.continuum,
                    (m.measured / m.continuum - 1.0).abs(),
                    m.max_field_error,
                    m.energy_drift
                )?;
            }
        }
        (Some(flag), None) if flag == "--trace" => {
            writeln!(
                csv,
                "index,step,target_s,time_s,x_m,y_m,measured_V_per_m,grid_V_per_m,continuum_V_per_m,energy_J"
            )?;
            measure(4, |s, r, energy| {
                let [x, y] = r.position;
                writeln!(
                    csv,
                    "{},{},{},{},{x},{y},{},{},{},{energy}",
                    s.index(),
                    s.step(),
                    s.target(),
                    s.time(),
                    r.electric,
                    r.grid,
                    r.continuum
                )
            })?;
        }
        _ => return Err("usage: cavity_dispersion [--trace]".into()),
    }
    csv.flush()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_probe_follows_the_grid_and_converges_to_the_continuum() {
        let exact = 0.5 * Medium::VACUUM.speed() * (2.0_f64 / 0.60).hypot(1.0 / 0.45);
        let errors = [1, 2, 4].map(|scale| {
            let mut count = 0;
            let m = measure(scale, |s, r, _| {
                assert_eq!(r.position, [0.15, 0.225]);
                assert_eq!(s.index(), count);
                count += 1;
                Ok(())
            })
            .unwrap();
            assert!(count > 150);
            assert!((m.continuum / exact - 1.0).abs() < 1e-14);
            assert!((m.measured / m.grid - 1.0).abs() < 1e-10);
            assert!(m.max_field_error < 1e-9);
            assert!(m.energy_drift < 1e-10);
            (m.measured / exact - 1.0).abs()
        });
        for pair in errors.windows(2) {
            assert!((3.8..4.2).contains(&(pair[0] / pair[1])), "{errors:?}");
        }
    }
}
