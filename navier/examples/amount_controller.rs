//! A fixed sharp schedule retains an established release through audit refusal.

use navier::{
    hybrid::{
        AmountSample, AmountThreshold, ControllerError, ControllerStep, DelayBudget, Horizon,
        MassTolerance, Particle, Simulation,
    },
    periodic::PeriodicTransport,
    reference::{
        release::audit::AuditBudget as ReleaseBudget,
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{EndpointBudget, EndpointLimit},
    },
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let episode = Simulation::new(
        PeriodicTransport::new(3, 3.0, 1.0, 0.1)?,
        vec![2.0, 1.0, 1.0],
        Particle {
            position: 2.99,
            salt_amount: 0.1,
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
    let limit = EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap();
    let samples = [0.0, 0.125].map(|time| AmountSample {
        horizon: Horizon::new(time).unwrap(),
        limit,
    });
    let threshold = AmountThreshold::from_bits(2.0_f64.to_bits())?;
    let mut controller = episode.into_amount_controller(0, threshold, &samples)?;
    let mut rhs = RhsBudget::new(2);
    let mut endpoint = EndpointBudget::new(1);
    let mut release = ReleaseBudget::new(0);

    println!("Cell zero: sharp threshold 2 mol at 0 and 0.125 s.");
    match controller.resume(&mut rhs, &mut endpoint, &mut release) {
        Err(ControllerError::Release(error)) => println!(
            "Release paused: {error}; retained decision {:?}, t={} s",
            controller.pending_decision(),
            controller.state().time(),
        ),
        Err(error) => return Err(error.into()),
        Ok(_) => return Err("expected release audit refusal".into()),
    }
    // This is an explicit new grant, not a refund of previously reached work.
    release = ReleaseBudget::new(1);
    for _ in 0..2 {
        match controller.resume(&mut rhs, &mut endpoint, &mut release)? {
            ControllerStep::SampleComplete {
                sample,
                decision,
                release,
                ..
            } => println!(
                "Sample {sample}: {decision:?}, release={}, t={} s, amounts={:?} mol",
                release.is_some(),
                controller.state().time(),
                controller.state().dissolved(),
            ),
            ControllerStep::Unresolved { sample, .. } => {
                println!(
                    "Sample {sample}: unresolved at t={} s",
                    controller.state().time()
                );
                {
                    let reading = controller.pending_reading().unwrap();
                    if let Some(highest) = reading.radius().numerator().highest_bit() {
                        let exponent =
                            (64 * highest.limb() + highest.bit() as usize + 1) as i32 - 4297;
                        println!("  cumulative amount radius < 2^{exponent} mol");
                    }
                }
                let _ = controller.resume(&mut rhs, &mut endpoint, &mut release)?;
                println!(
                    "  retained sample {}; t={} s; audit allowances: RHS={}, endpoint={}, release={}",
                    controller.sample_index(),
                    controller.state().time(),
                    rhs.remaining(),
                    endpoint.remaining(),
                    release.remaining(),
                );
                return Ok(());
            }
            ControllerStep::Completed => break,
        }
    }
    println!(
        "Complete={}; remaining audit allowances: RHS={}, endpoint={}, release={}",
        controller.is_complete(),
        rhs.remaining(),
        endpoint.remaining(),
        release.remaining(),
    );
    Ok(())
}
