//! Fixed unit cube and one circularly polarized wave. Compare sufficient
//! uniqueness tests on the same candidate, without installing the step.

#![allow(clippy::disallowed_methods)]

use mhd::hall_ct::{
    HallCtBudget, HallCtControl, HallCtGridLimits, HallCtLimits, HallCtSpec, HallCtState,
    HallCtWorkspace,
    certify::{FrozenCriterion, FrozenError},
};
use std::{f64::consts::TAU, num::NonZeroU32};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    println!(
        "n,iterations,products,peak_test,coercivity_lower,correction_upper,residual_l2_t,endpoint_l2_t"
    );
    for n in [4, 8, 16, 32] {
        let spacing = 1.0 / n as f64;
        let area = spacing * spacing;
        let cap = HallCtGridLimits {
            max_sites: n * n * n,
        };
        let model = HallCtSpec::uniform([n; 3], [spacing; 3], 1.0, 0.0, cap)?.build(cap)?;
        let flux = (0..model.site_count())
            .map(|i| {
                let phase = TAU * (i / (n * n)) as f64 * spacing;
                [area * phase.cos() / 8.0, area * phase.sin() / 8.0, area]
            })
            .collect();
        let mut workspace = HallCtWorkspace::for_model_with_newton(&model, 4)?;
        let mut state = HallCtState::new(model, flux, 0.0, 0.0)?;
        let mut budget = HallCtBudget::new(100_000_000);
        let limits = HallCtLimits {
            max_iterations: NonZeroU32::new(8).unwrap(),
            faraday_residual: area * 1e-11,
            divergence: area * 1e-11,
            energy_balance: 1e-11,
            relaxation: 1.0,
        };
        let step = state.prepare(
            1.0,
            HallCtControl::default(),
            limits,
            &mut workspace,
            &mut budget,
        )?;
        let (step, proof) = step.certify_directional(&mut budget)?;
        let iters = step.receipt().iterations();
        let peak = match step.certify_frozen(FrozenCriterion::MidpointCurrent, &mut budget) {
            Ok((_, c)) => c.contraction_upper,
            Err(FrozenError::NotContractive { upper }) => upper,
            Err(e) => return Err(e.into()),
        };
        println!(
            "{n},{iters},{},{peak:e},{:e},{:e},{:e},{:e}",
            workspace.jacobian_products(),
            proof.coercivity_lower,
            proof.contraction_upper,
            proof.residual_l2_tesla,
            proof.endpoint_l2_error_tesla
        );
    }
    Ok(())
}
