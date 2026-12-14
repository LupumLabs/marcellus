//! A checked interval followed by a refused advance on the same live owner.

use navier::{
    hybrid::{
        CellDelayBoundary, DelayBudget, GuardedDelayBudgets, GuardedDelayError, GuardedEpisode,
        MassTolerance, Particle, Simulation,
    },
    periodic::PeriodicTransport,
    reference::{
        duration::Duration,
        observation::Threshold,
        operations::FiniteBinary64,
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{
            CellGuardBudget, EndpointBudget, EndpointLimit,
            polygon::{PolygonBudget, PolygonSlab},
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
            attempts: 2,
            accepted: 2,
        },
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )?
    .into_reference_episode()?;
    let policy = [CellDelayBoundary::new(
        1,
        Threshold::from_bits(0.5_f64.to_bits())?,
    )];
    let mut owner = GuardedEpisode::new(episode, &policy)?;
    let finite = |value: f64| FiniteBinary64::from_bits(value.to_bits()).unwrap();
    let middle = [finite(7.0 / 8.0), finite(1.0 / 8.0), finite(0.0)];
    let last = [finite(49.0 / 64.0), finite(14.0 / 64.0), finite(1.0 / 64.0)];
    let h = Duration::from_bits(0.125_f64.to_bits()).unwrap();
    let slabs = [PolygonSlab::new(h, &middle), PolygonSlab::new(h, &last)];
    let mut rhs = RhsBudget::new(4);
    let mut endpoint = EndpointBudget::new(2);
    let mut polygon = PolygonBudget::new(2);
    let mut guards = CellGuardBudget::new(2);
    let limit = EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap();
    let accepted = owner.advance_until_guarded(
        0.25,
        limit,
        &slabs,
        &mut GuardedDelayBudgets::new(&mut rhs, &mut endpoint, &mut polygon, &mut guards),
    )?;
    println!(
        "Accepted [0, 0.25] s: all declared boundaries remain strictly below their thresholds."
    );
    println!(
        "Installed candidate: {:?}; independent analysis endpoint: {:?}",
        owner.episode().state().dissolved(),
        last.map(|word| f64::from_bits(word.to_bits()))
    );
    assert_eq!(accepted.delay().snapshot(), &owner.episode().snapshot());

    let unsafe_node = [finite(0.0), finite(1.0), finite(0.0)];
    let refused_slabs = [PolygonSlab::new(
        Duration::from_bits(0.25_f64.to_bits()).unwrap(),
        &unsafe_node,
    )];
    match owner.advance_until_guarded(
        0.5,
        limit,
        &refused_slabs,
        &mut GuardedDelayBudgets::new(&mut rhs, &mut endpoint, &mut polygon, &mut guards),
    ) {
        Err(GuardedDelayError::Unresolved { entry, slab }) => println!(
            "Advance refused at boundary {entry}, analysis slab {slab}; no crossing time inferred."
        ),
        Err(error) => return Err(error.into()),
        Ok(_) => return Err("expected an unresolved boundary".into()),
    }
    println!(
        "Retained physical time: {} s; accepted ordinal: {}; remaining delay allowance: {:?}",
        owner.episode().state().time(),
        owner.episode().ordinal(),
        owner.episode().delay_budget()
    );
    println!(
        "Remaining audit credits: rhs={}, endpoint={}, polygon={}, guards={}",
        rhs.remaining(),
        endpoint.remaining(),
        polygon.remaining(),
        guards.remaining()
    );
    Ok(())
}
