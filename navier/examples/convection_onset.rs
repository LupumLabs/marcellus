//! Can nearly conductive heat transfer hide growing rolls?
//! Run `cargo run --release --example convection_onset`.

use std::{
    error::Error,
    io::{self, Write},
};

use navier::flow::{Case, TimeStep, diagnostics::Trace};

struct Reading {
    nu_at_50: f64,
    heat_flat_at_50: bool,
    energy_gain: Option<f64>,
    time: f64,
    mean_nu: f64,
    settled: bool,
}

fn measure(height: usize, rayleigh: f64, ripple: f64) -> Result<Reading, Box<dyn Error>> {
    let mut flow = Case::RayleighBenard {
        rayleigh,
        prandtl: 1.0,
        aspect: 2.0,
        perturbation: ripple,
    }
    .build([2 * height, height])?;

    let step = TimeStep::Cfl(0.9);
    flow.advance_to(40.0, step)?;
    let baseline = flow.kinetic_energy();
    let mut run = flow.sample_every(2.0, 80, step)?;
    let mut heat = Trace::new(run.remaining())?;
    let mut energy = Trace::new(run.remaining())?;
    let mut early = None;
    while let Some(state) = run.next_sample()? {
        let time = state.time();
        let nu = state
            .nusselt(1)
            .ok_or("expected two distinct held plates")?;
        heat.record(time, nu)?;
        energy.record(time, state.kinetic_energy())?;
        let Some(heat_flat) = heat.is_steady(5, 0.0, 1e-6)? else {
            continue;
        };
        if time == 50.0 {
            // In the unperturbed control the energy can be just solver roundoff.
            let gain = (ripple != 0.0).then(|| state.kinetic_energy() / baseline);
            if gain.is_some_and(|g| !g.is_finite()) {
                return Err("cannot resolve the initial roll energy".into());
            }
            early = Some((nu, heat_flat, gain));
        }
        let settled = heat_flat && energy.is_steady(5, 1e-24, 1e-4)? == Some(true);
        if settled || time == 200.0 {
            let (nu_at_50, heat_flat_at_50, energy_gain) = early.ok_or("missing t=50")?;
            return Ok(Reading {
                nu_at_50,
                heat_flat_at_50,
                energy_gain,
                time,
                mean_nu: heat.time_mean(5)?.ok_or("missing heat window")?,
                settled,
            });
        }
    }
    Err("missing final observation".into())
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut out = io::stdout().lock();
    writeln!(
        out,
        "ny,rayleigh,ripple,nu_50,heat_flat_50,energy_50_over_40,stop_time,mean_nu,settled"
    )?;
    for height in [8, 16] {
        for (ra, ripple) in [
            (2500, 0.0),
            (1200, 1e-6),
            (1600, 1e-6),
            (1750, 1e-6),
            (2500, 1e-6),
        ] {
            let r = measure(height, f64::from(ra), ripple)?;
            let gain = r.energy_gain.map(|g| format!("{g:.6}")).unwrap_or_default();
            writeln!(
                out,
                "{height},{ra},{ripple:.6},{:.9},{},{gain},{:.0},{:.7},{}",
                r.nu_at_50, r.heat_flat_at_50, r.time, r.mean_nu, r.settled
            )?;
        }
    }
    Ok(out.flush()?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_flat_heat_trace_can_hide_growing_rolls() {
        let control = measure(8, 2500.0, 0.0).unwrap();
        assert!(control.settled && control.energy_gain.is_none());
        assert!((control.mean_nu - 1.0).abs() < 1e-10);
        for n in [8, 16] {
            let seeded = measure(n, 2500.0, 1e-6).unwrap();
            assert!(seeded.heat_flat_at_50 && seeded.energy_gain.unwrap() > 10.0);
            assert!(seeded.settled && seeded.time > 50.0 && seeded.mean_nu > 1.4);
        }
    }

    #[test]
    fn the_sign_of_weak_roll_growth_can_change_with_resolution() {
        let coarse = measure(8, 1600.0, 1e-6).unwrap();
        let fine = measure(16, 1600.0, 1e-6).unwrap();
        assert!(coarse.energy_gain.unwrap() > 1.0 && fine.energy_gain.unwrap() < 1.0);
        for run in [coarse, fine] {
            assert!(!run.settled && run.time == 200.0);
        }
    }
}
