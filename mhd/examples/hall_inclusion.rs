//! A localized EMF pulse in a uniform field with one signed material inclusion.
//! Use identical residual gates and a single three-direction Newton correction.

use mhd::hall_ct::{
    HallCtBudget, HallCtControl, HallCtError, HallCtGridLimits, HallCtLimits, HallCtSpec,
    HallCtState, HallCtWorkspace,
};
use std::{num::NonZeroU32, sync::Arc};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    println!("n,inclusion,reference,products,credits,accepted,faraday");
    for n in [4, 8, 16] {
        let sites = n * n * n;
        let cap = HallCtGridLimits { max_sites: sites };
        for inclusion in [-1023.0, 1025.0] {
            let mut spec = HallCtSpec::uniform([n; 3], [1.0; 3], 1.0, 0.0, cap)?;
            spec.hall_coefficient[0] = inclusion;
            let model = spec.build(cap)?;
            let limits = HallCtLimits {
                max_iterations: NonZeroU32::new(2).unwrap(),
                faraday_residual: 1e-11,
                divergence: 1e-12,
                energy_balance: 1e-10,
                relaxation: 1.0,
            };
            let mut emf = vec![[0.0; 3]; sites];
            emf[0] = [1e-7, -2e-7, 3e-7];
            let control = HallCtControl {
                external_emf: Some(&emf),
            };
            for background in [None, Some(1.0)] {
                let (reference, mut ws) = match background {
                    None => ("mean", HallCtWorkspace::for_model_with_newton(&model, 3)?),
                    Some(k) => (
                        "background",
                        HallCtWorkspace::for_model_with_newton_background(&model, 3, k)?,
                    ),
                };
                let mut state =
                    HallCtState::new(Arc::clone(&model), vec![[1.0, -2.0, 4.0]; sites], 0.0, 0.0)?;
                let mut budget = HallCtBudget::new(100_000_000);
                let (accepted, residual) =
                    match state.advance(1.0, control, limits, &mut ws, &mut budget) {
                        Ok(receipt) => (true, receipt.max_faraday_residual()),
                        Err(HallCtError::DidNotConverge { residual, .. }) => (false, residual),
                        Err(e) => return Err(e.into()),
                    };
                println!(
                    "{n},{inclusion},{reference},{},{},{accepted},{residual:e}",
                    ws.jacobian_products(),
                    budget.spent()
                );
            }
        }
    }
    Ok(())
}
