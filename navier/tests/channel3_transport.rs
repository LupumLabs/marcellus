#![cfg(feature = "simulation")]
use navier::cartesian::*;

#[path = "channel3_transport/analytic.rs"]
mod analytic;
#[path = "channel3_transport/campaign.rs"]
mod campaign;
#[path = "channel3_transport/capture_diagnosis.rs"]
mod capture_diagnosis;
#[path = "channel3_transport/coordinates.rs"]
mod coordinates;
#[path = "channel3_transport/dense.rs"]
mod dense;
#[path = "channel3_transport/exact.rs"]
mod exact;
#[path = "channel3_transport/lifecycle.rs"]
mod lifecycle;
#[path = "channel3_transport/observer.rs"]
mod observer;
#[path = "channel3_transport/resources.rs"]
mod resources;

fn operator(shape: [usize; 3], lengths: [f64; 3], nu: f64) -> ChannelStokes3 {
    ChannelStokes3::new(
        shape,
        lengths,
        nu,
        GridLimits {
            cells: shape.into_iter().product(),
            faces: usize::MAX,
        },
    )
    .unwrap()
}

fn policy(op: &ChannelStokes3, momentum: f64) -> ChannelTransportLimits3 {
    ChannelTransportLimits3 {
        flow: ChannelLimits3 {
            workspace_values: 96 * op.cells() + 1024 * op.shape()[1] + 32768,
            source_divergence: 1e-9,
            momentum,
            divergence: 1e-9,
            velocity_imaginary: 1e-9,
            pressure_imaginary: 1e-8,
            clock_error: 1e-14,
            residual_work: 1e-7,
            pressure_work: 1e-7,
            external_work: 1e6,
            temporal_loss: 1e6,
            viscous_loss: 1e6,
            wall_momentum: 1e6,
            momentum_balance: 1e-8,
            work_balance: 1e-8,
            reconstruction: 1e-10,
            derivative_rounding: 1e-9,
        },
        max_iterations: 12,
        outgoing_cfl: 0.25,
        divergence_inheritance: 1e-11,
        absolute_divergence_work: 1e-7,
        convection_pairing: 1e-8,
        cut_balance: 1e-8,
        residual_rounding: 1e-9,
    }
}

fn stages(method: ChannelMethod3) -> usize {
    if method == ChannelMethod3::BackwardEuler {
        1
    } else {
        2
    }
}
fn close(actual: f64, expected: f64, tolerance: f64) {
    assert!(actual.is_finite() && expected.is_finite());
    assert!(
        (actual - expected).abs() <= tolerance * (1.0 + expected.abs()),
        "actual {actual:.17e}, expected {expected:.17e}, delta {:.4e}",
        actual - expected
    );
}
fn maximum(a: &[f64]) -> f64 {
    a.iter().fold(0.0_f64, |a, b| a.max(b.abs()))
}
