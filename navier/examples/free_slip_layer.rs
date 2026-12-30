//! A perturbed shear layer rolls up between two impermeable free-slip walls.
//! Follow a fixed probe and a passive dye. A prescribed flux injects dye at
//! the lower wall and removes the same amount at the upper wall. With
//! `io`, a four-thread restart repeats the second half bit for bit.
//!
//! `cargo run --release --example free_slip_layer > probe.csv`

use std::{
    error::Error,
    f64::consts::{PI, TAU},
    io::{self, Write},
};

use navier::flow::{
    Boundary, Domain, Ends, FieldAverager, Flow, Side, StepReport, TimeStep, Viscosity, Wall,
    diagnostics,
};

#[cfg(feature = "io")]
mod restart;

const WIDTH: f64 = 2.0;
const HALF_SPEED: f64 = 0.5;
const DYE_FLUX: f64 = 0.00025;
const STATION: [f64; 2] = [0.37, 0.54];
const INTERVAL: f64 = 0.0625;
const STEP: TimeStep = TimeStep::Cfl(0.65);

fn shear(y: f64) -> f64 {
    ((y - 0.5) / 0.06).tanh()
}

fn stream(x: f64, y: f64) -> f64 {
    if y <= 0.0 || y >= 1.0 {
        return 0.0;
    }
    0.012 * (TAU * x.rem_euclid(WIDTH)).sin() * (PI * y).sin()
}

fn layer(height: usize) -> Result<Flow<2>, Box<dyn Error>> {
    let slip = Ends::Mixed {
        lower: Boundary::FreeSlip,
        upper: Boundary::FreeSlip,
    };
    let channel = Domain::new([WIDTH, 1.0], [Ends::Periodic, slip])?;
    let h = 1.0 / height as f64;
    // Take a discrete curl from the two vertices of each staggered face.
    // Shared vertex contributions cancel in the cell divergence.
    let velocity = |axis, [x, y]: [f64; 2]| {
        if axis == 0 {
            let perturbation = (stream(x, y + h / 2.0) - stream(x, y - h / 2.0)) / h;
            HALF_SPEED * shear(y) + perturbation
        } else {
            (stream(x - h / 2.0, y) - stream(x + h / 2.0, y)) / h
        }
    };
    let dye = |_, wall| match wall {
        Wall::Lower => Side::Flux(DYE_FLUX),
        Wall::Upper => Side::Flux(-DYE_FLUX),
    };
    let flow = Flow::new(
        channel,
        [2 * height, height],
        Viscosity::new(0.0015)?,
        velocity,
    )?
    .with_scalar(0.002, dye, |[_, y]| 0.5 * (1.0 - shear(y)))?;
    Ok(flow)
}

#[derive(Default)]
struct Budget {
    dissipated: f64,
    energy_residual: f64,
    max_dye_residual: f64,
}

impl Budget {
    fn record(&mut self, report: &StepReport) {
        self.dissipated += report.energy.dissipated;
        self.energy_residual += report.energy.residual();
        let dye = report.scalar.expect("passive dye attached");
        self.max_dye_residual = self.max_dye_residual.max(dye.residual().abs());
    }
}

fn observe(
    flow: &mut Flow<2>,
    count: u32,
    mut out: impl Write,
) -> Result<(Budget, FieldAverager<2>), Box<dyn Error>> {
    let station = flow.probe(STATION)?;
    let mut dye = FieldAverager::new(flow.layout())?;
    let mut budget = Budget::default();
    let start = flow.time();
    #[cfg(feature = "io")]
    let mut resumed = None;
    writeln!(out, "time,u,v,dye,kinetic_energy,enstrophy")?;
    for frame in 0..=count {
        let time = start + f64::from(frame) * INTERVAL;
        flow.run_until(time, STEP, |_, step| budget.record(step))?;
        #[cfg(feature = "io")]
        if frame == count / 2 {
            resumed = Some(restart::resume(flow)?);
        } else if let Some(copy) = &mut resumed {
            copy.advance_to(time, STEP)?;
            restart::check_state(flow, copy)?;
        }
        let sample = station.sample_flow(flow)?;
        let [u, v] = sample.velocity;
        let concentration = sample.scalar.expect("passive dye attached");
        dye.record(flow.scalar().expect("passive dye attached"))?;
        writeln!(
            out,
            "{:.6},{u:.9e},{v:.9e},{concentration:.9e},{:.9e},{:.9e}",
            sample.time,
            flow.kinetic_energy(),
            diagnostics::enstrophy(flow.velocity())
        )?;
    }
    out.flush()?;
    Ok((budget, dye))
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut flow = layer(32)?;
    let (budget, dye) = observe(&mut flow, 48, io::stdout().lock())?;
    #[cfg(feature = "io")]
    eprintln!("mixed-wall restart matched through t = {}", flow.time());
    let station = flow.probe(STATION)?;
    // Average and interpolate the mean. For RMS, report a peak over cells
    // since the square root does not commute with interpolation.
    let mean = station.cells(dye.mean())?;
    let peak = dye.rms()?.values().iter().copied().fold(0.0, f64::max);
    eprintln!(
        "{} samples at {STATION:?}, mean dye = {mean:.6}, peak cell RMS = {peak:.6}",
        dye.samples(),
    );
    eprintln!(
        "viscous loss = {:.6}, accumulated energy residual = {:.3e}, max step dye residual = {:.3e}",
        budget.dissipated, budget.energy_residual, budget.max_dye_residual
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_walls_admit_tangential_motion_and_no_normal_motion() -> Result<(), Box<dyn Error>> {
        let flow = layer(16)?;
        for (wall, y, flux) in [(Wall::Lower, 0.0, DYE_FLUX), (Wall::Upper, 1.0, -DYE_FLUX)] {
            let probe = flow.probe([0.25, y])?;
            let sample = probe.sample_flow(&flow)?;
            assert_eq!(sample.velocity[1], 0.0);
            assert!(sample.velocity[0].abs() > 0.4);
            assert_eq!(flow.wall_shear(1, wall), Some([0.0; 2]));
            assert_eq!(flow.scalar_flux(1, wall), Some(flux));
        }
        assert!(flow.max_divergence()? < 1e-12);
        Ok(())
    }

    #[test]
    fn viscosity_takes_energy_while_the_equal_fluxes_conserve_dye() -> Result<(), Box<dyn Error>> {
        let mut flow = layer(16)?;
        let initial = flow.kinetic_energy();
        let (budget, dye) = observe(&mut flow, 16, io::sink())?;
        assert_eq!(dye.samples(), 17);
        assert_eq!(flow.time(), 1.0);
        assert!(budget.dissipated > 0.0);
        assert!(flow.kinetic_energy() < initial);
        let lost = initial - flow.kinetic_energy();
        assert!((lost - budget.dissipated + budget.energy_residual).abs() < 1e-13);
        assert!(budget.max_dye_residual < 1e-13);
        let cells = flow.scalar().unwrap();
        let total = cells.values().iter().sum::<f64>() * cells.layout().cell_volume();
        assert!((total - 1.0).abs() < 1e-13);
        assert!(dye.rms()?.values().iter().any(|&r| r > 0.01));
        Ok(())
    }
}
