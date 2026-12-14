//! Run with `cargo run --example vortex_stretching3`.
//!
//! Point-sample the periodic divergence-free field
//! `(sin y, sin z, sin x + cos x sin y)` in m/s on its staggered faces
//! over a `(2π m)³` torus. The initial continuum mean stretching is
//! `-1/4 s⁻³`. On these cubic grids the exact initial MAC mean is
//! `-sinc(h)³/4`, with `h` the phase spacing. After one unforced donor-cell
//! momentum step with an implicit viscous solve, read the same diagnostic
//! from the original and committed velocity fields.
//!
//! Pass `--budget` to measure the signed enstrophy rates of the actual
//! source, donor-cell predictor and committed pair for both velocity signs.
//! Pass `--fidelity` to compare committed enstrophy changes from matched
//! donor-cell and centered backward-Euler steps.
//! Pass `--triad` to compare instantaneous inviscid production and
//! stretching on a fixed periodic Fourier field.

use std::error::Error;
use std::f64::consts::TAU;
use std::io;

use navier::cartesian::{
    Axis3, Grid3, GridLimits, MomentumTransport3Limits, PeriodicStokes3, Stokes3Budget,
    Stokes3Limits,
};

#[path = "vortex_stretching3/budget.rs"]
mod budget;
#[path = "vortex_stretching3/fidelity.rs"]
mod fidelity;
#[path = "vortex_stretching3/triad.rs"]
mod triad;

const STEP_SECONDS: f64 = 1.0 / 128.0;
const VISCOSITY: f64 = 0.05;
const ENSTROPHY_VISCOSITY: f64 = 0.025;
const CONTINUUM_INITIAL: f64 = -0.25;
const CONTINUUM_DERIVATIVES: [f64; 2] = [
    CONTINUUM_INITIAL - 2.5 * ENSTROPHY_VISCOSITY,
    -CONTINUUM_INITIAL - 2.5 * ENSTROPHY_VISCOSITY,
];
const WORK_CREDITS: u64 = 100_000_000;
const RATE_TOLERANCE: f64 = 1e-10;

fn initial_velocity(grid: &Grid3) -> Vec<f64> {
    grid.faces()
        .map(|face| {
            let [x, y, z] = grid
                .face_center(face.tail(), face.axis())
                .expect("grid face");
            match face.axis() {
                Axis3::X => y.sin(),
                Axis3::Y => z.sin(),
                Axis3::Z => x.sin() + x.cos() * y.sin(),
            }
        })
        .collect()
}

fn signed_source(operator: &PeriodicStokes3) -> [Vec<f64>; 2] {
    let u = initial_velocity(operator.grid());
    let reversed = u.iter().map(|value| -value).collect();
    [u, reversed]
}

fn sinc(phase: f64) -> f64 {
    phase.sin() / phase
}

fn initial_diffusion_rate(side: usize) -> f64 {
    // The centered curl contributes sinc(h)² to the mean square. The stored
    // diffusion stencil's forward jumps add sinc(h/2)².
    let h = TAU / side as f64;
    -ENSTROPHY_VISCOSITY * 2.5 * sinc(h).powi(2) * sinc(h / 2.0).powi(2)
}

fn operator(side: usize, viscosity: f64) -> Result<PeriodicStokes3, Box<dyn Error>> {
    let cells = side.pow(3);
    let grid = Grid3::new(
        [side; 3],
        [TAU; 3],
        GridLimits {
            cells,
            faces: 3 * cells,
        },
    )?;
    Ok(PeriodicStokes3::new(grid, viscosity)?)
}

fn transport_limits(cells: usize) -> MomentumTransport3Limits {
    MomentumTransport3Limits {
        linear: Stokes3Limits {
            workspace_values: 64 * cells + 16_384,
            momentum: 1e-8,
            divergence: 1e-10,
            velocity_imaginary: 1e-10,
            pressure_imaginary: 1e-10,
            work_balance: 1e-8,
        },
        cfl: 0.5,
        source_divergence: 1e-10,
        divergence_inheritance: 1e-12,
        predictor_residual: 1e-10,
        momentum_drift: 1e-9,
        advection_energy_growth: 1e-10,
        advection_energy_loss: 10.0,
    }
}

fn run_level(side: usize) -> Result<f64, Box<dyn Error>> {
    let operator = operator(side, VISCOSITY)?;
    let grid = operator.grid();
    let cells = grid.cells();
    let mut state = operator.state(initial_velocity(grid), vec![0.0; cells], 0.0)?;
    let force = operator.force(vec![0.0; grid.face_count()])?;
    let outcome = state
        .prepare_momentum_transport(
            force,
            STEP_SECONDS,
            transport_limits(cells),
            &mut Stokes3Budget::new(WORK_CREDITS),
        )?
        .commit();
    let source = outcome.previous();
    let endpoint = outcome.committed();
    let initial = source.velocity().mean_vortex_stretching()?;
    let committed = endpoint.velocity().mean_vortex_stretching()?;
    let h = TAU / side as f64;
    let exact_initial = CONTINUUM_INITIAL * sinc(h).powi(3);

    if (initial - exact_initial).abs() > 1e-13 || initial >= 0.0 || committed >= 0.0 {
        return Err(io::Error::other(format!(
            "{side}³ grid failed the initial analytic check or the negative-stretching check"
        ))
        .into());
    }

    println!(
        "{side:>2}³   {:>12.9}   {initial:>+17.10}   {:>15.9}   {committed:>+19.10}",
        source.time(),
        endpoint.time(),
    );
    Ok((initial - CONTINUUM_INITIAL).abs())
}

fn stretching() -> Result<(), Box<dyn Error>> {
    println!("Grid    Source t [s]   Source [s^-3]     Committed t [s]   Committed [s^-3]");
    let coarse = run_level(8)?;
    let fine = run_level(16)?;
    if fine >= coarse {
        return Err(
            io::Error::other("refinement did not reduce the initial continuum error").into(),
        );
    }
    println!("Initial error against -0.25 s^-3   {coarse:.10} -> {fine:.10} s^-3");
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut arguments = std::env::args_os().skip(1);
    match (arguments.next(), arguments.next()) {
        (None, None) => stretching(),
        (Some(flag), None) if flag == "--budget" => budget::run(),
        (Some(flag), None) if flag == "--fidelity" => fidelity::run(),
        (Some(flag), None) if flag == "--triad" => triad::run(),
        _ => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "usage: cargo run --example vortex_stretching3 -- [--budget | --fidelity | --triad]",
        )
        .into()),
    }
}
