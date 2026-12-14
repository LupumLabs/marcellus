#![cfg(feature = "simulation")]
use navier::cartesian::*;

#[path = "channel3/lifecycle.rs"]
mod lifecycle;
#[path = "channel3/oracle.rs"]
mod oracle;
#[path = "channel3/refinement.rs"]
mod refinement;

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
fn policy(op: &ChannelStokes3) -> ChannelLimits3 {
    ChannelLimits3 {
        workspace_values: 96 * op.cells() + 1024 * op.shape()[1] + 32768,
        source_divergence: 1e-9,
        momentum: 1e-8,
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
    }
}
fn close(actual: f64, expected: f64, tolerance: f64) {
    assert!(
        (actual - expected).abs() <= tolerance * (1.0 + expected.abs()),
        "actual {actual:.17e}, expected {expected:.17e}, delta {:.4e}",
        actual - expected
    );
}
fn rms(a: &[f64], b: &[f64]) -> f64 {
    assert_eq!(a.len(), b.len());
    (a.iter().zip(b).map(|(a, b)| (a - b).powi(2)).sum::<f64>() / a.len() as f64).sqrt()
}
