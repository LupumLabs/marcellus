//! Compare proposal engines on the same broadband, guide-dominated midpoint equation.
//! Times exclude setup. A discrete solve says nothing about temporal resolution.

#![allow(clippy::disallowed_methods)]

use std::{num::NonZeroU32, sync::Arc, time::Instant};

use mhd::hall_ct::{
    HallCtBudget, HallCtControl, HallCtError, HallCtGridLimits, HallCtLimits, HallCtSpec,
    HallCtState, HallCtWorkspace, certify::FrozenCriterion,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    println!(
        "n,method,outcome,iterations,jacobian_products,solve_credits,solve_ms,faraday_wb,branch_q,branch_error_t,current_q,current_error_t,checks_ms"
    );
    for n in [4, 8, 16] {
        let cap = HallCtGridLimits {
            max_sites: n * n * n,
        };
        let model = HallCtSpec::uniform([n; 3], [1.0; 3], 1.0, 0.0, cap)?.build(cap)?;
        let a: Vec<_> = (0..model.site_count())
            .map(|i| std::array::from_fn(|j| 1e-5 * ((i * 31 + j * 17) as f64).sin()))
            .collect();
        let initial = model.flux_from_potential(&a, [1.0, -2.0, 4.0])?;
        let limits = HallCtLimits {
            max_iterations: NonZeroU32::new(12).unwrap(),
            faraday_residual: 1e-12,
            divergence: 1e-12,
            energy_balance: 1e-9,
            relaxation: 1.0,
        };
        for method in ["picard", "anderson8", "newton8"] {
            let mut state =
                HallCtState::new(Arc::clone(&model), initial.clone(), 0.0, limits.divergence)?;
            let mut workspace = match method {
                "picard" => HallCtWorkspace::for_model(&model)?,
                "anderson8" => HallCtWorkspace::for_model_with_anderson(&model, 8)?,
                _ => HallCtWorkspace::for_model_with_newton(&model, 8)?,
            };
            let mut budget = HallCtBudget::new(100_000_000);
            let start = Instant::now();
            let result = state.prepare(
                1.0,
                HallCtControl::default(),
                limits,
                &mut workspace,
                &mut budget,
            );
            let elapsed = start.elapsed().as_secs_f64() * 1e3;
            let solve_credits = budget.spent();
            let (outcome, iters, residual, bounds) = match result {
                Ok(step) => {
                    let start = Instant::now();
                    let (step, branch) =
                        step.certify_frozen(FrozenCriterion::InitialFluctuation, &mut budget)?;
                    let (step, current) =
                        step.certify_frozen(FrozenCriterion::MidpointCurrent, &mut budget)?;
                    let checks = start.elapsed().as_secs_f64() * 1e3;
                    let receipt = step.commit();
                    let bounds = format!(
                        "{:e},{:e},{:e},{:e},{checks:.3}",
                        branch.contraction_upper,
                        branch.endpoint_l2_error_tesla,
                        current.contraction_upper,
                        current.endpoint_l2_error_tesla
                    );
                    (
                        "accepted",
                        receipt.iterations(),
                        receipt.max_faraday_residual(),
                        bounds,
                    )
                }
                Err(HallCtError::DidNotConverge {
                    iterations,
                    residual,
                }) => {
                    let reason = if iterations == limits.max_iterations.get() {
                        "iteration_limit"
                    } else {
                        "stalled"
                    };
                    (reason, iterations, residual, ",,,,".to_owned())
                }
                Err(e) => return Err(e.into()),
            };
            println!(
                "{n},{method},{outcome},{iters},{},{solve_credits},{elapsed:.3},{residual:e},{bounds}",
                workspace.jacobian_products()
            );
        }
    }
    Ok(())
}
