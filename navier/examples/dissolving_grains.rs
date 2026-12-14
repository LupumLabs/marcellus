use std::f64::consts::{PI, TAU};

use navier::{
    hybrid::{DelayBudget, MassTolerance, suspension::*},
    periodic::PeriodicTransport,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Dimensionless illustration, not measured salt data. C_s = 3/(4π), so s = a³.
    let (density, step) = (2.35, (0.05, 0.5, 1e-12, 64));
    let stepping = Stepping {
        max_substep: step.0,
        max_cell_fraction: step.1,
        event_time_tolerance: step.2,
        max_event_iterations: step.3,
    };
    let transport = PeriodicTransport::new(64, 1.0, 2e-3, 0.05)?;
    let solid = Solid::new(density * 4.0 * PI / 3.0, density)?;
    let fluid = Fluid::new(1.0, 1.0, 1.0, 300.0)?;
    let model = Model::new(transport, 1.0, solid, fluid, 1e-4, stepping)?;
    let regime = Regime {
        max_particle_reynolds: 0.1,
        max_radius_ratio: 0.5,
        min_brownian_peclet: 10.0,
    };
    let field = (0..64).map(|j| (0.1 + 0.05 * (TAU * j as f64 / 64.0).cos()) / 64.0);
    let coupled = Kinetics::MassTransfer {
        diffusivity: 0.002,
        saturation: 1.0,
        surface_rate: Some(0.004),
        sherwood: Sherwood::CreepingFlow,
    };
    let mut grains = Vec::new();
    for (id, position, stock, kinetics) in [
        (0, 0.10, 0.02, Kinetics::FirstOrder { rate: 0.8 }),
        (1, 0.35, 0.02, Kinetics::SurfaceSink { flux: 0.0134 }),
        (2, 0.60, 0.002, coupled),
    ] {
        let id = GrainId::new(id).ok_or("grain id")?;
        grains.push((
            Grain {
                id,
                position,
                stock,
            },
            kinetics,
        ));
    }
    let budget = DelayBudget {
        attempts: 16,
        accepted: 16,
    };
    let tolerance = MassTolerance {
        absolute: 1e-12,
        relative: 1e-12,
    };
    let mut sim = Suspension::new(model, regime, field.collect(), grains, 3, budget, tolerance)?;
    let mut work = SubstepBudget::new(10_000);
    for target in [2.0, 4.0, 6.0, 8.0] {
        while sim.state().time() < target {
            let (_, receipt) = sim.prepare_until(target, &mut work)?.commit();
            let (steps, trials) = (receipt.substeps, receipt.event_trials);
            match receipt.arrival {
                Arrival::Horizon { at } => println!("arrival t={at}: {steps} sub-steps"),
                Arrival::Event {
                    grain, bracket: b, ..
                } => println!(
                    "event {grain}: bracket [{}, {}], stock {:e} > s_min >= {:e}, {trials} trials",
                    b.lo, b.hi, b.stock_lo, b.stock_hi
                ),
            }
            println!(
                "  total={:.15}, drift={:.1e}",
                receipt.total_salt, receipt.mass_error
            );
            while let Some(grain) = sim.pending().first() {
                let (_, reset) = sim.prepare_extinguish(grain)?.commit();
                println!(
                    "extinguish {grain} at t={}: {:e} to cells {:?} and {:?}, marking={:?}",
                    reset.at,
                    reset.residual,
                    reset.major,
                    reset.minor,
                    sim.marking()
                );
            }
        }
    }
    let total = sim.state().total_salt();
    println!("total={total:.15}, initial={:.15}", sim.initial_inventory());
    Ok(())
}
