//! Heat transport between plates one metre apart at Ra = 10,000 and Pr = 0.71.
//! One CSV row per height. The summary on stderr compares the wall measurement
//! with the volume estimate from the velocity-temperature covariance.
//! With `io`, a four-thread restart repeats the measurement window bit for bit.
//!
//! `cargo run --release --example thermal_layers > layers.csv`

use std::{
    error::Error,
    io::{self, Write},
};

use navier::flow::{Case, Flow, ProfileAverager, TimeStep, Wall};

#[cfg(feature = "io")]
mod restart;

const SAMPLE_INTERVAL: f64 = 0.25;
const STEP: TimeStep = TimeStep::Cfl(0.75);

fn layer(height: usize, perturbation: f64) -> Result<Flow<2>, Box<dyn Error>> {
    let layer = Case::RayleighBenard {
        rayleigh: 1e4,
        prandtl: 0.71,
        aspect: 2.0,
        perturbation,
    };
    Ok(layer.build([2 * height, height])?)
}

struct Window {
    layers: ProfileAverager<2>,
    wall_nusselt: f64,
    bottom_in: f64,
    top_out: f64,
    max_mass_residual: f64,
}

impl Window {
    /// The mean vertical velocity vanishes in each plane by incompressibility.
    /// The integral of the conductive term is fixed by the plate temperatures.
    fn volume_nusselt(&self, diffusivity: f64) -> f64 {
        let flux = self
            .layers
            .mean_scalar_flux()
            .expect("temperature recorded");
        1.0 + flux.iter().sum::<f64>() / (flux.len() as f64 * diffusivity)
    }

    fn write_layers(&self, mut out: impl Write) -> Result<(), Box<dyn Error>> {
        let layers = &self.layers;
        let temperature = layers.mean_scalar().expect("temperature recorded");
        let flux = layers.mean_scalar_flux().expect("temperature recorded");
        let mut fluctuations = vec![0.0; temperature.len()];
        layers.temporal_rms_scalar_into(&mut fluctuations)?;
        writeln!(
            out,
            "y,mean_temperature,temporal_rms_of_layer_mean,vertical_rms_about_layer_mean,convective_flux"
        )?;
        for (i, y) in layers.positions().iter().enumerate() {
            let speed = layers.mean_variance_velocity()[i][1].sqrt();
            writeln!(
                out,
                "{y:.8},{:.9e},{:.9e},{speed:.9e},{:.9e}",
                temperature[i], fluctuations[i], flux[i]
            )?;
        }
        out.flush()?;
        Ok(())
    }
}

fn measure(flow: &mut Flow<2>, count: std::num::NonZeroU32) -> Result<Window, Box<dyn Error>> {
    #[cfg(feature = "io")]
    let mut resumed = restart::resume(flow)?;
    let mut layers = flow.profile_averager(1)?;
    let mut wall_nusselt = 0.0;
    let mut bottom_in = 0.0;
    let mut top_out = 0.0;
    let mut max_mass_residual = 0.0_f64;
    // Sampling every solver step would overweight the fastest parts of the run.
    let mut run = flow.sample_every(SAMPLE_INTERVAL, count.get(), STEP)?;
    while let Some(flow) = run.next_sample_with(|_, step| {
        let ledger = step.scalar.expect("temperature attached");
        max_mass_residual = max_mass_residual.max(ledger.residual().abs());
    })? {
        #[cfg(feature = "io")]
        {
            resumed.advance_to(flow.time(), STEP)?;
            restart::check_state(flow, &resumed)?;
        }
        layers.record_flow(flow)?;
        wall_nusselt += flow.nusselt(1).expect("two held temperatures");
        bottom_in += flow.scalar_flux(1, Wall::Lower).expect("bottom plate");
        top_out -= flow.scalar_flux(1, Wall::Upper).expect("top plate");
    }
    let n = f64::from(count.get());
    Ok(Window {
        layers,
        wall_nusselt: wall_nusselt / n,
        bottom_in: bottom_in / n,
        top_out: top_out / n,
        max_mass_residual,
    })
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut flow = layer(24, 0.01)?;
    flow.advance_to(32.0, STEP)?;
    let window = measure(&mut flow, 32.try_into()?)?;
    #[cfg(feature = "io")]
    eprintln!("buoyant restart matched through t = {}", flow.time());
    let kappa = flow.diffusivity().expect("temperature attached");
    // These estimates approach one another in a statistically steady flow.
    eprintln!(
        "{} samples through t = {:.2}, Nu(walls) = {:.5}, Nu(volume) = {:.5}",
        window.layers.samples(),
        flow.time(),
        window.wall_nusselt,
        window.volume_nusselt(kappa),
    );
    eprintln!(
        "mean flux in at bottom = {:.6}, out at top = {:.6}, max step residual = {:.3e}",
        window.bottom_in, window.top_out, window.max_mass_residual,
    );
    window.write_layers(io::stdout().lock())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn still_conduction_gives_unit_transport_at_the_plates_and_in_the_volume()
    -> Result<(), Box<dyn Error>> {
        let mut flow = layer(8, 0.0)?;
        let window = measure(&mut flow, 4.try_into()?)?;
        let kappa = flow.diffusivity().unwrap();
        assert_eq!(window.layers.samples(), 4);
        assert_eq!(flow.time(), 1.0);
        assert!((window.wall_nusselt - 1.0).abs() < 1e-12);
        assert!((window.volume_nusselt(kappa) - 1.0).abs() < 1e-12);
        for flux in [window.bottom_in, window.top_out] {
            assert!((flux - kappa).abs() < 1e-14);
        }
        let temperatures = window.layers.mean_scalar().unwrap();
        for (&y, &mean) in window.layers.positions().iter().zip(temperatures) {
            assert!((mean - (0.5 - y)).abs() < 1e-13);
        }
        Ok(())
    }

    #[test]
    fn rolls_carry_heat_upward() -> Result<(), Box<dyn Error>> {
        let mut flow = layer(12, 0.01)?;
        flow.advance_to(24.0, STEP)?;
        let window = measure(&mut flow, 8.try_into()?)?;
        assert!(window.wall_nusselt > 1.1);
        assert!(window.volume_nusselt(flow.diffusivity().unwrap()) > 1.1);
        assert!(window.max_mass_residual < 1e-12);
        let mut csv = Vec::new();
        window.write_layers(&mut csv)?;
        assert_eq!(std::str::from_utf8(&csv)?.lines().count(), 13);
        Ok(())
    }
}
