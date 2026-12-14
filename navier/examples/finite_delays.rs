use navier::{
    hybrid::{
        DelayBudget, DelayObservation, Horizon, MassTolerance, Particle, Simulation,
        program::{Fuel, Instruction, Next, Owner, Program, Target, Termination},
    },
    inventory::{InventoryBudget, InventoryPolicy},
    periodic::PeriodicTransport,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let simulation = Simulation::new(
        PeriodicTransport::new(16, 1.0, 0.01, 0.1)?,
        vec![1.0; 16],
        Particle {
            position: 0.9,
            salt_amount: 2.0,
        },
        1,
        DelayBudget {
            attempts: 3,
            accepted: 3,
        },
        MassTolerance {
            absolute: 1e-12,
            relative: 1e-12,
        },
    )?;
    let program = Program::new(&[
        Instruction {
            horizon: Horizon::new(0.25).unwrap(),
            next: Next::Observe {
                observation: DelayObservation::ExactInventory,
                when_true: Target::Instruction(1),
                when_false: Target::Instruction(2),
            },
        },
        Instruction {
            horizon: Horizon::new(0.5).unwrap(),
            next: Next::Always(Target::Stop),
        },
        Instruction {
            horizon: Horizon::new(0.75).unwrap(),
            next: Next::Always(Target::Stop),
        },
    ])?;
    let checks = InventoryBudget::new(3);
    let fuel = Fuel::new(3);
    let dispatch = program.execute_then(
        Owner {
            simulation,
            checks,
            fuel,
        },
        InventoryPolicy::new(16, 1, 1_000_000_000)?,
        || false,
        |mut owner, _| {
            let release = owner
                .simulation
                .prepare_release()
                .map(|prepared| prepared.commit().1);
            (release, owner)
        },
    );
    let run = dispatch.execution?;
    let Owner {
        simulation, fuel, ..
    } = dispatch.owner;
    for step in run.steps {
        println!(
            "instruction {}: {:?}, readout={:?}",
            step.instruction, step.receipt.measured.occurrence, step.readout
        );
    }
    println!(
        "termination={:?}, evaluation_fuel={}",
        run.termination,
        fuel.remaining()
    );
    let release = match run.termination {
        Termination::Completed(release) => release?,
        Termination::Refused { error, .. } => return Err(error.into()),
        Termination::Cancelled { .. } | Termination::FuelExhausted { .. } => return Ok(()),
    };
    println!(
        "{:?}: marking={:?}, actions_remaining={}",
        release.occurrence,
        simulation.marking(),
        simulation.remaining_actions()
    );
    Ok(())
}
