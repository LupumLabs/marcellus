//! Two native delays, an accumulated physical decision, release and continuation.
//! Pass --exact to include the stored words and exact radius numerators.

use navier::{
    hybrid::{
        AmountReleaseRequest, AmountThreshold, DelayBudget, EpisodeAmountAction,
        EpisodePacketStatus, EpisodeSnapshot, Horizon, MassTolerance, Particle, Simulation,
    },
    periodic::PeriodicTransport,
    reference::{
        Register,
        release::audit::AuditBudget as ReleaseBudget,
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{EndpointBudget, EndpointLimit},
    },
};

fn numerator<const N: usize>(name: &str, register: &Register<N>) {
    print!("  {name}: nonzero numerator limbs (base 2^64)");
    for (index, value) in register.limbs().iter().enumerate() {
        if *value != 0 {
            print!(" [{index}]={value:016x}");
        }
    }
    println!();
}

fn uncertainty<const N: usize>(
    name: &str,
    register: &Register<N>,
    denominator_bits: i32,
    unit: &str,
    exact: bool,
) {
    match register.highest_bit() {
        None => println!("  {name}: 0 {unit}"),
        Some(highest) => {
            let exponent =
                (64 * highest.limb() + highest.bit() as usize + 1) as i32 - denominator_bits;
            println!("  {name}: < 2^{exponent} {unit}");
        }
    }
    if exact {
        numerator(name, register);
        println!("  denominator=2^{denominator_bits}");
    }
}

fn cut(name: &str, snapshot: &EpisodeSnapshot, exact: bool) {
    let field: [f64; 3] = std::array::from_fn(|cell| f64::from_bits(snapshot.field()[cell]));
    println!(
        "{name}: t={:.4} s, cell amounts={field:.9?} mol (ordinal {})",
        f64::from_bits(snapshot.time_bits()),
        snapshot.ordinal(),
    );
    match snapshot.packet_bits() {
        Some((position, stock)) => println!(
            "  packet: position={:.9} m, unreleased stock={:.9} mol",
            f64::from_bits(position),
            f64::from_bits(stock),
        ),
        None => println!("  packet: absent"),
    }
    uncertainty(
        "cumulative field uncertainty",
        snapshot.radius().numerator(),
        4297,
        "mol",
        exact,
    );
    match snapshot.packet_status() {
        EpisodePacketStatus::Present(radius) => uncertainty(
            "packet position uncertainty",
            radius.numerator(),
            2148,
            "m",
            exact,
        ),
        EpisodePacketStatus::Released { elapsed, ordinal } => {
            println!("  reference packet released at ordinal {ordinal}");
            if exact {
                numerator("exact release elapsed", elapsed.numerator());
                println!("  denominator=2^1074 s");
            }
        }
        EpisodePacketStatus::InitiallyAbsent => println!("  reference packet initially absent"),
    }
    let delays = snapshot.delay_budget();
    println!(
        "  owner credits at this cut: delay attempts={}, accepted={}, actions={}, stock marking={}",
        delays.attempts,
        delays.accepted,
        snapshot.remaining_actions(),
        snapshot.marking(),
    );
    if exact {
        println!(
            "  actual field words={:016x?}, packet words={:016x?}",
            snapshot.field(),
            snapshot.packet_bits(),
        );
        numerator("exact reference elapsed", snapshot.elapsed().numerator());
        println!("  denominator=2^1074 s");
    }
}

fn allowances(rhs: &RhsBudget, endpoint: &EndpointBudget, release: &ReleaseBudget) {
    println!(
        "  current audit allowances: RHS={}, endpoint={}, release={}",
        rhs.remaining(),
        endpoint.remaining(),
        release.remaining(),
    );
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let exact = std::env::args().any(|argument| argument == "--exact");
    let raw = Simulation::new(
        PeriodicTransport::new(3, 3.0, 1.0, 0.1)?,
        vec![2.0, 1.0, 1.0],
        Particle {
            position: 2.99,
            salt_amount: 0.1,
        },
        2,
        DelayBudget {
            attempts: 3,
            accepted: 3,
        },
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )?;
    let mut episode = raw.into_reference_episode()?;
    let mut rhs = RhsBudget::new(6);
    let mut endpoint = EndpointBudget::new(3);
    let mut release = ReleaseBudget::new(2);
    let limit = EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap();
    println!("One stored reference follows the actual committed delays and release.");
    println!("Ring: 3 m, 3 cells; carrier velocity: 0.1 m/s.");
    if exact {
        println!(
            "Origin clock={:016x}, field={:016x?}, rates={:016x?}, velocity={:016x}, length={:016x}, packet={:016x?}",
            episode.origin().time_bits(),
            episode.origin().field(),
            episode.origin().rate_bits(),
            episode.origin().velocity_bits(),
            episode.origin().length_bits(),
            episode.origin().packet_bits(),
        );
    }
    cut("Origin", &episode.snapshot(), exact);
    allowances(&rhs, &endpoint, &release);

    let first = episode.advance_until_audited(1.0 / 16.0, limit, &mut rhs, &mut endpoint)?;
    cut("After first delay", first.snapshot(), exact);
    allowances(&rhs, &endpoint, &release);

    let request = AmountReleaseRequest {
        horizon: Horizon::new(1.0 / 8.0).unwrap(),
        limit,
        cell: 0,
        threshold: AmountThreshold::from_bits(1.5_f64.to_bits()).unwrap(),
    };
    let outcome =
        episode.advance_then_release_if_amount(request, &mut rhs, &mut endpoint, &mut release)?;
    cut("Scheduled observation", outcome.delay().snapshot(), exact);
    println!(
        "  query: cell {}, threshold={} mol, cumulative decision={:?}",
        outcome.request().cell,
        f64::from_bits(outcome.request().threshold.to_bits()),
        outcome.decision(),
    );
    match outcome.action() {
        EpisodeAmountAction::Below => println!("  release skipped: Below"),
        EpisodeAmountAction::Unresolved => println!("  release skipped: Unresolved"),
        EpisodeAmountAction::Attempted(Err(error)) => println!("  release refused: {error}"),
        EpisodeAmountAction::Attempted(Ok(released)) => {
            cut("After actual release", released.snapshot(), exact);
            if exact {
                println!(
                    "  release source/candidate words={:016x?}/{:016x?}",
                    released.audit().words().source,
                    released.audit().words().candidate,
                );
                numerator(
                    "native deposition discrepancy",
                    released.audit().numerator(),
                );
                println!("  denominator=2^1074 * scaled length");
            }
        }
    }
    allowances(&rhs, &endpoint, &release);

    let following = episode.advance_until_audited(3.0 / 16.0, limit, &mut rhs, &mut endpoint)?;
    cut("Continued actual owner", following.snapshot(), exact);
    allowances(&rhs, &endpoint, &release);
    let published = episode.close();
    println!(
        "Closed at t={:.4} s (ordinal {}); the final snapshot is historical.",
        f64::from_bits(published.time_bits()),
        published.ordinal(),
    );
    Ok(())
}
