//! Instantaneous inviscid production for a fixed periodic Fourier family.

use std::{error::Error, f64::consts::TAU, io};

use navier::cartesian::{Grid3, GridLimits, PeriodicStokes3};

use super::RATE_TOLERANCE;

const PERIOD_METRES: f64 = 6.0;
const THETA: f64 = TAU / PERIOD_METRES;
const PROFILE: [f64; 6] = [1.0, -1.0, -2.0, -1.0, 1.0, 2.0];
const SAMPLE_TOLERANCE: f64 = 1e-12;

fn combine([l, m, n]: [f64; 3], b: i32) -> [f64; 3] {
    let b = f64::from(b);
    [(1.0 + b) * l + m + n, -l - m, -b * l]
}

fn continuum([x, y, z]: [f64; 3], b: i32) -> [f64; 3] {
    let profiles =
        [x + y + z - 1.0, x + y - 0.5, z + 0.5].map(|coordinate| 2.0 * (THETA * coordinate).cos());
    combine(profiles, b)
}

fn sample_faces(grid: &Grid3, b: i32) -> Result<Vec<f64>, io::Error> {
    let mut values = Vec::with_capacity(grid.face_count());
    for face in grid.faces() {
        let component = face.axis().index();
        let coordinate = grid
            .face_center(face.tail(), face.axis())
            .expect("grid face");
        let sampled = continuum(coordinate, b)[component];
        if grid.shape()[0] == PROFILE.len() {
            let [x, y, z] = grid.coordinates(face.tail()).expect("grid cell");
            let profiles = [x + y + z, x + y, z].map(|phase| PROFILE[phase % PROFILE.len()]);
            let exact = combine(profiles, b)[component];
            if (sampled - exact).abs() > SAMPLE_TOLERANCE {
                return Err(io::Error::other(
                    "positive-face sampling failed the exact profile check",
                ));
            }
            values.push(exact);
        } else {
            values.push(sampled);
        }
    }
    Ok(values)
}

fn reference_rates(h: f64, b: i32) -> [f64; 2] {
    let phase_step = THETA * h;
    let slope = phase_step.sin() / h;
    let sine_square = (phase_step / 2.0).sin().powi(2);
    let scale = 2.0 * slope.powi(3) * THETA.sin();
    let b = f64::from(b);
    [
        2.0 * scale * (1.0 + 2.0 * b * sine_square),
        scale * (2.0 + (b - 2.0) * sine_square),
    ]
}

pub(super) fn run() -> Result<(), Box<dyn Error>> {
    println!("Inviscid instantaneous enstrophy production on the periodic 6 m cube");
    println!("The L-wave polarization is (1+b, -1, -b).");
    println!(
        "For both polarizations, continuum stretching is {:+.9} s^-3.",
        4.0 * THETA.powi(3) * THETA.sin()
    );
    println!("S_h is MAC stretching. A_h is centered-flux production.");
    println!("The sign of 4 A_h - S_h equals the continuum sign for this Fourier family.");
    println!("Grid    b              S_h              A_h          4 A_h - S_h");
    for b in [-3, -7] {
        for side in [6_usize, 8, 12, 24] {
            let cells = side.pow(3);
            let grid = Grid3::new(
                [side; 3],
                [PERIOD_METRES; 3],
                GridLimits {
                    cells,
                    faces: 3 * cells,
                },
            )?;
            // Construction requires positive viscosity. The observers use
            // only velocity and grid coefficients.
            let operator = PeriodicStokes3::new(grid, 1.0)?;
            let grid = operator.grid();
            let velocity = operator.velocity(sample_faces(grid, b)?)?;
            if operator
                .divergence(&velocity)?
                .iter()
                .any(|value| value.abs() > SAMPLE_TOLERANCE)
            {
                return Err(io::Error::other(format!(
                    "{side}³ grid failed the divergence check for b={b}"
                ))
                .into());
            }
            let stretching = velocity.mean_vortex_stretching()?;
            let advection = velocity.mean_centered_enstrophy_advection()?;
            let reference = reference_rates(grid.spacing()[0], b);
            if [stretching, advection]
                .into_iter()
                .zip(reference)
                .any(|(actual, expected)| (actual - expected).abs() > RATE_TOLERANCE)
            {
                return Err(io::Error::other(format!(
                    "{side}³ grid failed the Fourier rate check for b={b}"
                ))
                .into());
            }
            let corrected = 4.0 * advection - stretching;
            println!(
                "{side:>2}³  {b:>3}   {stretching:+14.9}   {advection:+14.9}   {corrected:+16.9}"
            );
        }
    }
    println!(
        "The 6³ rows use exact profile samples. Finer rows resample the same field at their positive-face centers."
    );
    println!("All tabulated rates are binary64 readouts in s^-3.");
    Ok(())
}
