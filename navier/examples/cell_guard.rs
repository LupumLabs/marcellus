//! A whole-interval amount guard at the actual origin of an owned episode.

use navier::{
    hybrid::{DelayBudget, MassTolerance, Particle, Simulation},
    periodic::PeriodicTransport,
    reference::{
        duration::Duration,
        observation::Threshold,
        operations::FiniteBinary64,
        rhs::AuditBudget,
        transport::periodic::{Periodic, audit::CellGuardBudget},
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
    let source: Vec<_> = episode
        .state()
        .dissolved()
        .iter()
        .map(|value| FiniteBinary64::from_bits(value.to_bits()).unwrap())
        .collect();
    let [right, left] = episode.origin().rate_bits();
    let model = Periodic::new(
        &source,
        FiniteBinary64::from_bits(right).unwrap(),
        FiniteBinary64::from_bits(left).unwrap(),
    )
    .unwrap();
    let mut rhs = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut rhs).unwrap();
    let affine = derivative.audit().affine(&mut rhs)?;
    let duration = Duration::from_bits((1.0_f64 / 8.0).to_bits()).unwrap();
    let bound = affine.bound(duration);
    let mut guards = CellGuardBudget::new(2);
    for threshold in [3.0_f64 / 16.0, 5.0 / 32.0] {
        let reading = bound.check_cell_guard(
            1,
            episode.radius(),
            Threshold::from_bits(threshold.to_bits())?,
            &mut guards,
        )?;
        println!(
            "cell 1, all relative times [0, 0.125] s, threshold {threshold} mol: {:?}",
            reading.conclusion()
        );
    }
    println!(
        "RHS credits remaining: {}; guard credits remaining: {}",
        rhs.remaining(),
        guards.remaining()
    );
    println!("Source: actual episode origin; inherited radius: zero; local radius: 0.03125 mol.");
    println!("The episode remains at its origin. No endpoint or event was installed.");
    Ok(())
}
