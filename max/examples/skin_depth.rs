//! Skin depth and phase lag in a driven conductor.
//! Run with `cargo run --features field --example skin_depth`.
//! Append `-- --trace` for the finest grid's two probes and energy ledger.

use std::{
    f64::consts::{FRAC_PI_2, PI, TAU},
    io::{self, Write},
};

use max::Axis;
use max::field::{Domain, Ends, Initial, Limits, Maxwell, Medium, Setup, StepReport, TimeStep};

const EPSILON: f64 = 0.8; // F/m
const MU: f64 = 5.0; // H/m
const SIGMA: f64 = 40.0; // S/m
const OMEGA: f64 = TAU; // rad/s
const SEPARATION: f64 = 0.1; // m

struct Wave {
    decay: f64,
    phase: f64,
}

impl Wave {
    // In the half space, E varies as exp(i omega t - (decay + i phase) x).
    fn continuum() -> Self {
        let real = -OMEGA * OMEGA * EPSILON * MU;
        let imaginary = OMEGA * MU * SIGMA;
        let magnitude = real.hypot(imaginary);
        Self {
            decay: ((magnitude + real) / 2.0).sqrt(),
            phase: ((magnitude - real) / 2.0).sqrt(),
        }
    }

    fn relative_error(&self, reference: &Self) -> f64 {
        (self.decay - reference.decay).hypot(self.phase - reference.phase)
            / reference.decay.hypot(reference.phase)
    }
}

#[derive(Default)]
struct Probe {
    sine: f64,
    lag: f64,
}

impl Probe {
    // Uniform sampling over one full cycle. The common normalization cancels.
    fn sample(&mut self, time: f64, field: f64) {
        let (sine, cosine) = (OMEGA * time).sin_cos();
        self.sine += field * sine;
        self.lag -= field * cosine;
    }

    fn between(&self, far: &Self) -> Option<Wave> {
        let ratio = self.sine.hypot(self.lag) / far.sine.hypot(far.lag);
        let dot = self.sine * far.sine + self.lag * far.lag;
        let cross = self.sine * far.lag - self.lag * far.sine;
        // The probes are closer than half a wavelength in this conductor.
        let angle = cross.atan2(dot);
        (ratio.is_finite() && ratio > 1.0 && 0.0 < angle && angle < PI).then(|| Wave {
            decay: ratio.ln() / SEPARATION,
            phase: angle / SEPARATION,
        })
    }
}

/// Cumulative balance over the run, in joules.
struct Totals {
    before: f64,
    after: f64,
    heat: f64,
    outflow: f64,
    work: f64,
}

impl Totals {
    fn residual(&self) -> f64 {
        (self.after - self.before) + self.heat + self.outflow - self.work
    }
}

fn measure(
    scale: usize,
    mut observe: impl FnMut(StepReport, f64, [f64; 2]) -> io::Result<()>,
) -> Result<(Wave, Totals), Box<dyn std::error::Error>> {
    // One metre along x. Every refinement puts the probes on the same edges.
    let cells = 40 * scale;
    let period = 50 * scale;
    let setup = Setup::new(
        Domain::new([1.0, 1.0], [Ends::Open, Ends::Periodic]),
        [cells, 1],
        TimeStep::Fixed(1.0 / period as f64),
        64.0,
        Limits::new(320),
    )?;
    let left = Medium::new(EPSILON, MU)?;
    let right = left.with_conductivity(SIGMA)?;
    let mut solver = Maxwell::tm(
        &setup,
        |[x, _]| if x > 0.5 { right } else { left },
        Initial {
            electric: |_, _| 0.0,
            potential: |_, _| 0.0,
        },
    )?;
    let n = cells as f64;
    let sheet = solver.antenna(|_, [x, _]| if (x - 0.25).abs() < 0.25 / n { n } else { 0.0 })?;
    let mut budget = Totals {
        before: solver.energy(),
        after: solver.energy(),
        heat: 0.0,
        outflow: 0.0,
        work: 0.0,
    };
    let mut near = Probe::default();
    let mut far = Probe::default();
    for step in 0..10 * period {
        // Turn the sheet on over five cycles. Drive at the interval midpoint.
        let phase = OMEGA * (solver.time() + 0.5 * solver.dt());
        let current = (phase / 20.0).min(FRAC_PI_2).sin().powi(2) * phase.sin();
        let report = solver.drive(&sheet, current)?;
        let field = |index| {
            solver
                .electric(Axis::Z, [index * scale, 0])
                .ok_or("probe outside grid")
        };
        let fields = [field(21)?, field(25)?];
        if step >= 9 * period {
            near.sample(report.time(), fields[0]);
            far.sample(report.time(), fields[1]);
        }
        budget.after = report.energy().after();
        budget.heat += report.energy().heat();
        budget.outflow += report.energy().outflow();
        budget.work += report.energy().work();
        observe(report, current, fields)?;
    }
    let wave = near
        .between(&far)
        .ok_or("expected attenuation and a lag below half a cycle")?;
    Ok((wave, budget))
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let mut csv = io::BufWriter::new(io::stdout().lock());
    match (args.next(), args.next()) {
        (None, None) => {
            let reference = Wave::continuum();
            writeln!(
                csv,
                "cells,skin_m,reference_skin_m,phase_rad_per_m,reference_phase_rad_per_m,relative_error,energy_J,heat_J,outflow_J,work_J,residual_J"
            )?;
            for scale in [2, 4, 8] {
                let (wave, e) = measure(scale, |_, _, _| Ok(()))?;
                writeln!(
                    csv,
                    "{},{},{},{},{},{},{},{},{},{},{}",
                    40 * scale,
                    1.0 / wave.decay,
                    1.0 / reference.decay,
                    wave.phase,
                    reference.phase,
                    wave.relative_error(&reference),
                    e.after,
                    e.heat,
                    e.outflow,
                    e.work,
                    e.residual()
                )?;
            }
        }
        (Some(arg), None) if arg == "--trace" => {
            writeln!(
                csv,
                "step,time_s,sheet_mid_A_per_m,near_V_per_m,far_V_per_m,energy_J,heat_J,outflow_J,work_J,residual_J"
            )?;
            measure(8, |report, current, [near, far]| {
                let e = report.energy();
                writeln!(
                    csv,
                    "{},{},{current},{near},{far},{},{},{},{},{}",
                    report.step(),
                    report.time(),
                    e.after(),
                    e.heat(),
                    e.outflow(),
                    e.work(),
                    e.residual()
                )
            })?;
        }
        _ => return Err("usage: skin_depth [--trace]".into()),
    }
    csv.flush()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn phase_difference_crosses_the_angle_cut() {
        let mut near = Probe::default();
        let mut far = Probe::default();
        for k in 0..64 {
            let t = f64::from(k) / 64.0;
            near.sample(t, (OMEGA * t - 3.0).sin());
            far.sample(t, 0.5 * (OMEGA * t - 3.5).sin());
        }
        let wave = near.between(&far).unwrap();
        assert!((wave.phase * SEPARATION - 0.5).abs() < 1e-14);
        assert!((wave.decay * SEPARATION - 2.0_f64.ln()).abs() < 1e-14);
        assert!(far.between(&near).is_none());
        assert!(near.between(&Probe::default()).is_none());
    }

    #[test]
    fn fixed_probes_converge_and_the_trajectory_balances() {
        let reference = Wave::continuum();
        assert!(reference.phase * SEPARATION < PI);
        let errors = [2, 4, 8].map(|scale| {
            let mut before = 0.0;
            let mut count = 0;
            let (wave, total) = measure(scale, |report, _, fields| {
                count += 1;
                assert_eq!(report.step(), count);
                let e = report.energy();
                assert_eq!(e.before(), before);
                assert!(e.heat() >= 0.0 && e.outflow() >= 0.0);
                assert!(e.residual().abs() < 1e-11);
                assert!(fields.into_iter().all(f64::is_finite));
                before = e.after();
                Ok(())
            })
            .unwrap();
            assert_eq!(count, 500 * scale as u64);
            assert!(total.heat > 0.0 && total.outflow > 0.0);
            assert!(total.residual().abs() < 1e-10 * total.work);
            wave.relative_error(&reference)
        });
        for pair in errors.windows(2) {
            assert!((3.5..4.5).contains(&(pair[0] / pair[1])), "{errors:?}");
        }
        assert!(errors[2] < 0.002, "{errors:?}");
    }
}
