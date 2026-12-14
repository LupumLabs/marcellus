use std::f64::consts::TAU;

use navier::{
    hybrid::{DelayBudget, MassTolerance, Particle, Simulation},
    inventory::{InventoryBudget, InventoryPolicy},
    periodic::PeriodicTransport,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Dimensionless benchmark: these are illustrative, not measured salt data.
    let diffusion = PeriodicTransport::ambipolar(0.02, 0.04)?;
    let transport = PeriodicTransport::new(32, TAU, diffusion, 0.1)?;
    let initial = (0..32)
        .map(|j| 1.0 + 0.5 * (TAU * j as f64 / 32.0).cos())
        .collect();
    let mut sim = Simulation::new(
        transport,
        initial,
        Particle {
            position: TAU - 0.05,
            salt_amount: 2.0,
        },
        1,
        DelayBudget {
            attempts: 10,
            accepted: 10,
        },
        MassTolerance {
            absolute: 1e-11,
            relative: 1e-12,
        },
    )?;
    let inventory_policy = InventoryPolicy::new(32, 1, 100_000_000_000)?;
    let mut inventory_work = InventoryBudget::new(3);
    for horizon in [0.5, 1.0] {
        let (_, checked) =
            sim.advance_until_checked(horizon, inventory_policy, &mut inventory_work)?;
        let report = checked.measured;
        println!(
            "{:?}: total={:.12}, minimum={:.6}, drift={:.3e}",
            report.occurrence, report.total_salt, report.minimum_dissolved, report.mass_error
        );
    }
    let (_, report) = sim.prepare_release()?.commit();
    println!(
        "{:?}: total={:.12}, marking={:?}",
        report.occurrence,
        report.total_salt,
        sim.marking()
    );
    let (_, checked) = sim.advance_until_checked(2.0, inventory_policy, &mut inventory_work)?;
    let report = checked.measured;
    println!(
        "{:?}: total={:.12}, actions_remaining={}",
        report.occurrence,
        report.total_salt,
        sim.remaining_actions()
    );

    let comparison = PeriodicTransport::new(9, TAU, 1.0, 0.0)?;
    let mut pulse = vec![0.0; 9];
    pulse[0] = 1.0;
    for (name, values) in [
        (
            "Fourier-collocation heat",
            comparison.spectral_heat_diagnostic(&pulse, 0.01)?,
        ),
        (
            "FFT of conservative cell ODE",
            comparison.evolve(&pulse, 0.01)?,
        ),
    ] {
        println!(
            "{name}: min={:.9}, sum={:.12}",
            values.iter().copied().fold(f64::INFINITY, f64::min),
            values.iter().sum::<f64>()
        );
    }
    Ok(())
}
