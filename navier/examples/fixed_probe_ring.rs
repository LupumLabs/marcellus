//! One fixed physical tent and one scheduled release on the native periodic ring.

use navier::{
    hybrid::{AmountThreshold, DelayBudget, MassTolerance, Particle, ReferenceEpisode, Simulation},
    periodic::PeriodicTransport,
    reference::{
        release::audit::AuditBudget as ReleaseBudget,
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{EndpointBudget, EndpointLimit},
    },
};
use std::fmt::Write;

fn print_cut(episode: &ReferenceEpisode) -> Result<(), Box<dyn std::error::Error>> {
    for threshold in [0.1_f64, 0.25, 0.3] {
        let reading = episode.seam_tent(AmountThreshold::from_bits(threshold.to_bits())?)?;
        let budget = reading.budget();
        let mut numerical = String::new();
        for limb in reading
            .numerical_radius()
            .numerator()
            .limbs()
            .iter()
            .rev()
            .skip_while(|limb| **limb == 0)
        {
            write!(&mut numerical, "{limb:016x}")?;
        }
        if numerical.is_empty() {
            numerical.push('0');
        }
        println!(
            "{:.9},{:.6},{:.12},{:.6e},{:.6e},{},{:.6e},{:.6e},{:.6e},{:?}",
            episode.state().time(),
            threshold,
            f64::from_bits(reading.value_bits()),
            f64::from_bits(budget.evaluation_bits()),
            f64::from_bits(budget.coefficients_bits()),
            numerical,
            f64::from_bits(budget.stored_operator_bits()),
            f64::from_bits(budget.initial_spatial_bits()),
            f64::from_bits(budget.release_spatial_bits()),
            reading.decision()
        );
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    const CELLS: usize = 32;
    let mut episode = Simulation::new(
        PeriodicTransport::new(CELLS, 1.0, 1.0 / 64.0, 1.0 / 16.0)?,
        vec![0.5 / CELLS as f64; CELLS],
        Particle {
            position: 0.0,
            salt_amount: 0.125,
        },
        1,
        DelayBudget {
            attempts: 3,
            accepted: 3,
        },
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )?
    .into_reference_episode()?;
    let limit = EndpointLimit::from_bits(1.0_f64.to_bits()).expect("finite nonnegative limit");
    let mut rhs = RhsBudget::new(6);
    let mut endpoints = EndpointBudget::new(3);
    let mut releases = ReleaseBudget::new(1);
    println!(
        "installed_time_s,threshold_mol,reading_mol,evaluation_mol,coefficient_mol,numerical_radius_hex_at_2pow_minus4297_mol,stored_operator_mol,initial_spatial_mol,release_spatial_mol,decision"
    );
    print_cut(&episode)?;
    episode.advance_until_audited(1.0 / 64.0, limit, &mut rhs, &mut endpoints)?;
    episode.release_audited(&mut releases)?;
    print_cut(&episode)?;
    episode.advance_until_audited(65.0 / 4096.0, limit, &mut rhs, &mut endpoints)?;
    print_cut(&episode)?;
    episode.advance_until_audited(1.0 / 32.0, limit, &mut rhs, &mut endpoints)?;
    print_cut(&episode)?;
    Ok(())
}
