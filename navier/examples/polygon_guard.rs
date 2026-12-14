//! A continuous two-slab guard at an owned episode's actual origin.

use navier::{
    hybrid::{DelayBudget, MassTolerance, Particle, Simulation},
    periodic::PeriodicTransport,
    reference::{
        duration::Duration,
        observation::Threshold,
        operations::FiniteBinary64,
        transport::periodic::{
            Periodic,
            audit::{
                CellGuardBudget,
                polygon::{PolygonBudget, PolygonSlab},
            },
        },
    },
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let episode = Simulation::new(
        PeriodicTransport::new(3, 3.0, 0.0, 1.0)?,
        vec![1.0, 0.0, 0.0],
        Particle {
            position: 0.0,
            salt_amount: 1.0,
        },
        1,
        DelayBudget {
            attempts: 1,
            accepted: 1,
        },
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )?
    .into_reference_episode()?;
    let finite = |value: f64| FiniteBinary64::from_bits(value.to_bits()).unwrap();
    let source: Vec<_> = episode
        .state()
        .dissolved()
        .iter()
        .copied()
        .map(finite)
        .collect();
    let [right, left] = episode.origin().rate_bits();
    let model = Periodic::new(
        &source,
        FiniteBinary64::from_bits(right).unwrap(),
        FiniteBinary64::from_bits(left).unwrap(),
    )
    .unwrap();
    let middle = [finite(7.0 / 8.0), finite(1.0 / 8.0), finite(0.0)];
    let last = [finite(49.0 / 64.0), finite(14.0 / 64.0), finite(1.0 / 64.0)];
    let h = Duration::from_bits((1.0_f64 / 8.0).to_bits()).unwrap();
    let slabs = [PolygonSlab::new(h, &middle), PolygonSlab::new(h, &last)];
    let mut paths = PolygonBudget::new(1);
    let bound = model.polygon(&slabs, episode.radius(), &mut paths)?;
    let mut guards = CellGuardBudget::new(2);
    for threshold in [1.0_f64 / 2.0, 141.0 / 512.0] {
        let reading =
            bound.check_cell_guard(1, Threshold::from_bits(threshold.to_bits())?, &mut guards)?;
        println!(
            "cell 1, all relative times [0, 0.25] s, threshold {threshold} mol: {:?}; unresolved slab: {:?}",
            reading.conclusion(),
            reading.unresolved_slab()
        );
    }
    println!("Local charges: 1/32 and 13/512 mol; terminal radius: 29/512 mol.");
    println!(
        "Path credits remaining: {}; guard credits remaining: {}",
        paths.remaining(),
        guards.remaining()
    );
    println!("The source is the actual episode origin, with zero inherited radius.");
    Ok(())
}
