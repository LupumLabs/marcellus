use navier::{
    hybrid::{
        AmountThreshold, DelayBudget, MassTolerance, Particle, ReleaseTimeWindow, Simulation,
    },
    periodic::PeriodicTransport,
    reference::{
        release::audit::AuditBudget as ReleaseBudget,
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{EndpointBudget, EndpointLimit},
    },
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut episode = Simulation::new(
        PeriodicTransport::new(3, 3.0, 1.0, 0.0)?,
        vec![1.0; 3],
        Particle {
            position: 0.0,
            salt_amount: 1.0,
        },
        1,
        DelayBudget {
            attempts: 2,
            accepted: 2,
        },
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )?
    .into_reference_episode()?;
    let mut rhs = RhsBudget::new(4);
    let mut endpoint = EndpointBudget::new(2);
    let limit = EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap();
    episode.advance_until_audited(1.0 / 16.0, limit, &mut rhs, &mut endpoint)?;
    episode.release_audited(&mut ReleaseBudget::new(1))?;
    episode.advance_until_audited(1.0 / 8.0, limit, &mut rhs, &mut endpoint)?;
    let threshold = AmountThreshold::from_bits(1.95_f64.to_bits()).unwrap();
    let window =
        ReleaseTimeWindow::from_bits((3.0_f64 / 64.0).to_bits(), (5.0_f64 / 64.0).to_bits())?;
    println!("Stationary one-mole release into a three-cell ring with unit neighbor rates.");
    println!("Declared release-time family: [3/64, 5/64] seconds since the episode origin.");
    println!("Actual release: 1/16 seconds; reference observation: 1/8 seconds.");
    println!(
        "Nominal cell-zero decision: {:?}",
        episode.cell_amount(0, threshold)?.decision()
    );
    let reading = episode.cell_amount_for_release_window(0, threshold, window)?;
    println!(
        "Family decision: {:?}; additional exact field L1 bound: 1/16 mol.",
        reading.decision()
    );
    println!(
        "Installed cell-zero amount: {} mol; commit ordinal: {}.",
        f64::from_bits(reading.center_bits()),
        reading.ordinal()
    );
    Ok(())
}
