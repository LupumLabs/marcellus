//! Exercise the library as linked by a simulation, with and without replay history.

use mhd::hall_ct::{
    HallCtBudget, HallCtControl, HallCtGridLimits, HallCtLimits, HallCtSpec, HallCtState,
    HallCtWorkspace,
};
use std::num::NonZeroU32;

#[test]
fn cancelled_whistler_retries_at_the_midpoint_phase() {
    let cap = HallCtGridLimits { max_sites: 4 };
    let model = HallCtSpec::uniform([1, 1, 4], [1.0; 3], 1.0, 0.0, cap)
        .unwrap()
        .build(cap)
        .unwrap();
    let mut workspace = HallCtWorkspace::for_model_with_newton(&model, 2).unwrap();
    let a = 1.0 / 32.0;
    let flux = [[a, 0.0], [0.0, a], [-a, 0.0], [0.0, -a]].map(|[x, y]| [x, y, 1.0]);
    let mut state = HallCtState::new(model, flux.to_vec(), 0.0, 0.0).unwrap();
    let limits = HallCtLimits {
        max_iterations: NonZeroU32::new(6).unwrap(),
        faraday_residual: 1e-14,
        divergence: 0.0,
        energy_balance: 1e-13,
        relaxation: 1.0,
    };
    let mut budget = HallCtBudget::new(100_000);
    let before = budget.remaining();
    let control = HallCtControl::default();
    let trial = state
        .prepare(0.25, control, limits, &mut workspace, &mut budget)
        .unwrap();
    let predicted = *trial.receipt();
    let endpoint = trial.candidate_flux().to_vec();
    trial.cancel();
    assert!(budget.remaining() < before);
    assert_eq!((state.step(), state.time()), (0, 0.0));
    assert_eq!(state.flux(), flux);

    let accepted = state
        .advance(0.25, control, limits, &mut workspace, &mut budget)
        .unwrap();
    assert_eq!(accepted, predicted);
    assert_eq!((state.step(), state.time()), (1, 0.25));
    assert_eq!(state.flux(), endpoint);
    // Unit grid frequency. Midpoint at dt = 1/4 rotates by (63 + 16i) / 65.
    for ([x, y, _], &[u, v, guide]) in flux.into_iter().zip(state.flux()) {
        assert!((u - (63.0 * x - 16.0 * y) / 65.0).abs() <= 2e-14);
        assert!((v - (16.0 * x + 63.0 * y) / 65.0).abs() <= 2e-14);
        assert_eq!(guide, 1.0);
    }
}
