//! Residual, phase error and a certified local time bound for a whistler.
//! Each row starts from the same four-site state. The angular frequency
//! of this mode for the continuous-time grid equation is exactly one.

#![allow(clippy::disallowed_methods)]

use mhd::hall_ct::{
    HallCtBudget, HallCtControl, HallCtGridLimits, HallCtLimits, HallCtSpec, HallCtState,
    HallCtWorkspace,
};
use std::num::NonZeroU32;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let cap = HallCtGridLimits { max_sites: 4 };
    let model = HallCtSpec::uniform([1, 1, 4], [1.0; 3], 1.0, 0.0, cap)?.build(cap)?;
    let mut workspace = HallCtWorkspace::for_model_with_newton(&model, 2)?;
    let a = 1.0 / 32.0;
    let initial = [[a, 0.0], [0.0, a], [-a, 0.0], [0.0, -a]];
    let flux = initial.map(|[x, y]| [x, y, 1.0]).to_vec();
    let mut state = HallCtState::new(model, flux, 0.0, 0.0)?;
    let mut budget = HallCtBudget::new(100_000);
    let limits = HallCtLimits {
        max_iterations: NonZeroU32::new(6).unwrap(),
        faraday_residual: 1e-14,
        divergence: 0.0,
        energy_balance: 1e-13,
        relaxation: 1.0,
    };
    println!("dt,faraday_l2_t,growth,ode_error_l2_t,certified_l2_t");
    for dt in [2.0, 1.0, 0.5, 0.25, 0.125, 0.0625, 0.03125] {
        let step = state.prepare(
            dt,
            HallCtControl::default(),
            limits,
            &mut workspace,
            &mut budget,
        )?;
        let (step, cert) = step.certify_temporal(f64::MAX, &mut budget)?;
        let (s, c) = dt.sin_cos();
        let error = step
            .candidate_flux()
            .iter()
            .zip(initial)
            .map(|(row, [x, y])| {
                (row[0] - (x * c - y * s)).powi(2)
                    + (row[1] - (x * s + y * c)).powi(2)
                    + (row[2] - 1.0).powi(2)
            })
            .sum::<f64>()
            .sqrt();
        println!(
            "{dt},{:e},{:e},{error:e},{:e}",
            cert.faraday_l2_tesla, cert.growth_upper, cert.endpoint_l2_error_tesla
        );
        step.cancel();
    }
    Ok(())
}
