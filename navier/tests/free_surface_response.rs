#![cfg(feature = "simulation")]
use navier::free_surface::response::*;

#[path = "free_surface_response/evolution.rs"]
mod evolution;
#[path = "free_surface_response/footprint.rs"]
mod footprint;
#[path = "free_surface_response/lifecycle.rs"]
mod lifecycle;
#[path = "free_surface_response/oracle.rs"]
mod oracle;
#[path = "free_surface_response/physics.rs"]
mod physics;
#[path = "free_surface_response/refinement.rs"]
mod refinement;
use refinement::reference;
#[path = "free_surface_response/residual.rs"]
mod residual;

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

#[path = "free_surface_response/riesz.rs"]
mod riesz;

#[path = "free_surface_response/pressure.rs"]
mod pressure;

#[path = "free_surface_response/detail_transfer.rs"]
mod detail_transfer;

#[path = "free_surface_response/shutoff.rs"]
mod shutoff;

#[path = "free_surface_response/observation_bounds.rs"]
mod observation_bounds;

#[path = "free_surface_response/probes.rs"]
mod probes;

#[path = "free_surface_response/piecewise.rs"]
mod piecewise;

#[path = "free_surface_response/surface_normal.rs"]
mod surface_normal;

#[path = "free_surface_response/catalogue_observation.rs"]
mod catalogue_observation;

#[path = "free_surface_response/piecewise_flow.rs"]
mod piecewise_flow;

#[path = "free_surface_response/continuum_tube.rs"]
mod continuum_tube;
#[path = "free_surface_response/curl.rs"]
mod curl;
#[path = "free_surface_response/enclosure_tube.rs"]
mod enclosure_tube;

#[path = "free_surface_response/exposure_covariance.rs"]
mod exposure_covariance;

#[path = "free_surface_response/exposure_moments.rs"]
mod exposure_moments;

#[path = "free_surface_response/exposure_calibration.rs"]
mod exposure_calibration;

#[path = "free_surface_response/vertical_enstrophy.rs"]
mod vertical_enstrophy;
