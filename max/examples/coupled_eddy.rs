//! A driven winding and a shorted secondary, coupled by mutual inductance.
//! Run with `cargo run --release --example coupled_eddy`.
//! Append `-- --trace` for each interval of the finest grid.

use std::io::{self, Write};

use max::experiment::{CoupledLoops, CoupledStep, LoopDrive};

const R: f64 = 1.5;
const L: f64 = 0.25;
const M: f64 = 0.125;
const DRIVE: LoopDrive = LoopDrive {
    source: [5.0, 0.0],
    motion: [-1.0, 0.0],
};

// For equal windings the sum and difference of the currents decay
// toward the same equilibrium with inductances L+M and L-M.
fn analytic(time: f64) -> [f64; 2] {
    let target = (DRIVE.source[0] + DRIVE.motion[0]) / R;
    let mode = |l: f64| -target * (-time * R / l).exp_m1();
    let sum = mode(L + M);
    let difference = mode(L - M);
    [(sum + difference) / 2.0, (sum - difference) / 2.0]
}

#[derive(Default)]
struct Summary {
    max_error: f64,
    peak: f64,
    peak_time: f64,
    secondary_heat: f64,
    max_residual: f64,
}

fn measure(
    steps: u32,
    mut observe: impl FnMut(CoupledStep, [f64; 2]) -> io::Result<()>,
) -> Result<Summary, Box<dyn std::error::Error>> {
    let mut run = CoupledLoops::new([R; 2], [L; 2], M)?.start(0.5 / f64::from(steps), [0.0; 2])?;
    let mut summary = Summary::default();
    for _ in 0..steps {
        let row = run.step(DRIVE)?;
        let [x, y] = analytic(row.time());
        let [i, j] = row.end();
        summary.max_error = summary.max_error.max((i - x).hypot(j - y));
        if j.abs() > summary.peak.abs() {
            summary.peak = j;
            summary.peak_time = row.time();
        }
        summary.secondary_heat += row.heat()[1];
        summary.max_residual = summary.max_residual.max(row.energy().residual().abs());
        observe(row, [x, y])?;
    }
    Ok(summary)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let mut csv = io::BufWriter::new(io::stdout().lock());
    match (args.next(), args.next()) {
        (None, None) => {
            writeln!(
                csv,
                "steps,dt_s,max_error_A,secondary_peak_A,peak_s,secondary_heat_J,max_abs_residual_J"
            )?;
            for n in [8, 16, 32, 64, 128] {
                let m = measure(n, |_, _| Ok(()))?;
                writeln!(
                    csv,
                    "{n},{},{},{},{},{},{}",
                    0.5 / f64::from(n),
                    m.max_error,
                    m.peak,
                    m.peak_time,
                    m.secondary_heat,
                    m.max_residual
                )?;
            }
        }
        (Some(flag), None) if flag == "--trace" => {
            writeln!(
                csv,
                "step,end_s,primary_A,secondary_A,exact_primary_A,exact_secondary_A,mid_primary_A,mid_secondary_A,induced_primary_V,induced_secondary_V,stored_J,source_J,mechanical_J,primary_heat_J,secondary_heat_J,residual_J"
            )?;
            measure(128, |row, [x, y]| {
                let [i, j] = row.end();
                let [p, q] = row.midpoint();
                let [w, z] = row.induced();
                let [a, b] = row.heat();
                writeln!(
                    csv,
                    "{},{},{i},{j},{x},{y},{p},{q},{w},{z},{},{},{},{a},{b},{}",
                    row.step(),
                    row.time(),
                    row.energy().after(),
                    row.source_work(),
                    row.mechanical_work(),
                    row.energy().residual()
                )
            })?;
        }
        _ => return Err("usage: coupled_eddy [--trace]".into()),
    }
    csv.flush()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_shorted_secondary_opposes_the_rise_and_dissipates_energy() {
        let errors = [16, 32, 64, 128].map(|steps| {
            let m = measure(steps, |row, _| {
                assert!(row.end()[0] > 0.0 && row.end()[1] < 0.0);
                assert!(row.mechanical_work() > 0.0);
                Ok(())
            })
            .unwrap();
            assert!((0.12..0.16).contains(&m.peak_time));
            assert!((-0.53..-0.50).contains(&m.peak));
            assert!(m.secondary_heat > 0.0);
            assert!(m.max_residual < 1e-14);
            m.max_error
        });
        for pair in errors.windows(2) {
            assert!((3.8..4.2).contains(&(pair[0] / pair[1])), "{errors:?}");
        }
    }
}
