//! One scheduled physical observation controls one audited stock release.
//! Each run continues its actual owner after reporting the scheduled outcome.

use navier::{
    hybrid::{
        AmountReleaseAction, AmountReleaseRequest, AmountThreshold, DelayBudget, Horizon,
        MassTolerance, Particle, Simulation,
    },
    periodic::PeriodicTransport,
    reference::{
        release::audit::AuditBudget as ReleaseBudget,
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{EndpointBudget, EndpointLimit, EndpointReport},
    },
};

const ARRIVAL: f64 = 1.0 / 16.0;
const NEXT: f64 = 1.0 / 8.0;

fn words(values: &[f64]) -> Vec<u64> {
    values.iter().map(|value| value.to_bits()).collect()
}

fn budgets(
    simulation: &Simulation,
    rhs: &RhsBudget,
    endpoint: &EndpointBudget,
    release: &ReleaseBudget,
) {
    println!(
        "  remaining: delays={:?}, rhs={}, endpoint={}, release={}, actions={}, marking={:?}",
        simulation.delay_budget(),
        rhs.remaining(),
        endpoint.remaining(),
        release.remaining(),
        simulation.remaining_actions(),
        simulation.marking(),
    );
}

fn radius(report: &EndpointReport) {
    print!("  radius numerator nonzero limbs (base 2^64):");
    for (index, limb) in report.numerator().limbs().iter().enumerate() {
        if *limb != 0 {
            print!(" [{index}]={limb:016x}");
        }
    }
    println!("; denominator=2^4297");
}

fn run(name: &str, threshold: f64) -> Result<u64, Box<dyn std::error::Error>> {
    let mut simulation = Simulation::new(
        PeriodicTransport::new(3, 3.0, 1.0, 0.0)?,
        vec![2.0, 1.0, 1.0],
        Particle {
            position: 0.0,
            salt_amount: 1.0,
        },
        2,
        DelayBudget {
            attempts: 4,
            accepted: 3,
        },
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )?;
    let limit = EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap();
    let mut rhs = RhsBudget::new(4);
    let mut endpoint = EndpointBudget::new(2);
    let mut release = ReleaseBudget::new(2);
    let request = AmountReleaseRequest {
        horizon: Horizon::new(ARRIVAL).unwrap(),
        limit,
        cell: 0,
        threshold: AmountThreshold::from_bits(threshold.to_bits()).unwrap(),
    };
    println!(
        "{name}: threshold={threshold} mol, bits={:016x}",
        request.threshold.to_bits()
    );
    budgets(&simulation, &rhs, &endpoint, &release);
    let outcome = simulation.advance_then_release_if_amount(
        request,
        &mut rhs,
        &mut endpoint,
        &mut release,
    )?;
    let report = outcome.assessment();
    let center = report.candidate()[request.cell];
    println!(
        "  physical decision={:?}, endpoint assessment={:?}",
        outcome.decision(),
        report.conclusion()
    );
    println!("  delay receipt={:?}", outcome.receipt());
    println!("  retired source={:?}", outcome.retired());
    println!("  source words={:016x?}", report.audit().words().source);
    println!("  delayed candidate words={:016x?}", report.candidate());
    println!(
        "  stored duration bits={:016x}, left rate bits={:016x}, right rate bits={:016x}",
        report.duration().to_bits(),
        report.audit().words().left_rate,
        report.audit().words().right_rate
    );
    radius(report);
    match outcome.action() {
        AmountReleaseAction::Below => println!("  Below: release skipped"),
        AmountReleaseAction::Unresolved => println!("  Unresolved: no release attempted"),
        AmountReleaseAction::Attempted(Err(error)) => {
            println!("  AtOrAbove: release refused: {error}")
        }
        AmountReleaseAction::Attempted(Ok((retired, receipt, audit))) => {
            println!("  AtOrAbove: release installed, receipt={receipt:?}");
            println!("  release retired state={retired:?}");
            println!("  release source words={:016x?}", audit.words().source);
            println!(
                "  release candidate words={:016x?}",
                audit.words().candidate
            );
            println!(
                "  release length/position/stock bits={:016x}/{:016x}/{:016x}, exact discrepancy numerator={:?}",
                audit.words().length,
                audit.words().position,
                audit.words().stock,
                audit.numerator().limbs()
            );
        }
    }
    println!("  installed state={:?}", simulation.state());
    budgets(&simulation, &rhs, &endpoint, &release);

    // This is an explicit next scheduled delay on the actual continuing owner.
    let (retired, receipt, report) =
        simulation.advance_until_audited(NEXT, limit, &mut rhs, &mut endpoint)?;
    assert_eq!(report.audit().words().source, words(retired.dissolved()));
    assert_eq!(report.candidate(), words(simulation.state().dissolved()));
    println!("  continuation receipt={receipt:?}, actual retired state={retired:?}");
    println!(
        "  continuation source words={:016x?}",
        report.audit().words().source
    );
    println!("  continuing installed state={:?}", simulation.state());
    budgets(&simulation, &rhs, &endpoint, &release);
    Ok(center)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    println!("Local reference: exp(h*A_stored) applied to each advance's captured native source.");
    println!("Each run starts with [2, 1, 1] mol and one unreleased 1 mol stock.");
    let center = run("below threshold", 2.25)?;
    run("at or above threshold", 1.5)?;
    // A prior center supplies only a scalar threshold. This fresh run performs
    // its own advance and classification rather than accepting an old decision.
    run("threshold equals native center", f64::from_bits(center))?;
    Ok(())
}
