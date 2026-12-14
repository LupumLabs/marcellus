#![cfg(feature = "simulation")]
//! Standalone harness for the canonical shutoff pilot and independent reference.
//! Only frozen fixture helpers are repeated; numerical algorithms remain shared.
use navier::free_surface::response::*;

#[path = "free_surface_response/reference.rs"]
#[allow(
    dead_code,
    reason = "shared reference has phase-trace methods used only by the smooth benchmark"
)]
mod reference;
#[path = "free_surface_response/shutoff.rs"]
mod shutoff;

fn parameters() -> Parameters {
    Parameters::new([1.0, 1.0, 0.1, 1.0, 0.2, 0.7]).unwrap()
}

fn operator(order: usize) -> Operator {
    Operator::new(parameters(), VerticalOrder::new(order, order).unwrap()).unwrap()
}

fn budget() -> Budget {
    Budget::new(100_000_000)
}

fn close(a: f64, b: f64, tolerance: f64) {
    assert!(
        (a - b).abs() <= tolerance * (1.0 + a.abs() + b.abs()),
        "{a:.17e} vs {b:.17e}"
    );
}
