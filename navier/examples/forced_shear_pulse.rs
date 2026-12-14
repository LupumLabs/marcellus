//! A finite trajectory observer over the existing periodic Stokes solver.
//! Outputs bounded CSV tables. This is a shear-specific experiment, not a particle API.

use std::{
    error::Error,
    f64::consts::{PI, TAU},
    fs,
    io::Write,
    path::Path,
    time::Instant,
};

use navier::cartesian::{Axis3, Grid3, GridLimits, PeriodicStokes3, Stokes3Budget, Stokes3Limits};

#[derive(Clone, Copy)]
struct Pulse {
    displacement: f64,
}

impl Pulse {
    /// One period of a smooth sinusoidal pulse; B(1/2) is displacement.
    fn values(self, time: f64) -> [f64; 3] {
        if time == 0.0 || time == 1.0 || self.displacement == 0.0 {
            return [0.0; 3];
        }
        let (sin, cos) = (PI * time).sin_cos();
        [
            self.displacement * sin.powi(4),
            4.0 * PI * self.displacement * sin.powi(3) * cos,
            4.0 * PI.powi(2) * self.displacement * (3.0 * sin.powi(2) * cos.powi(2) - sin.powi(4)),
        ]
    }
}

#[derive(Clone, Copy, Debug)]
enum Forcing {
    Continuum,
    Discrete,
    WrongSign,
    WrongViscosity,
}

struct Trace {
    time: f64,
    x: f64,
    exact_x: f64,
    velocity_error: f64,
    path_error: f64,
    analytic_quadrature_error: f64,
}

struct ResultRow {
    label: String,
    ny: usize,
    steps: usize,
    amplitude: f64,
    velocity_error: f64,
    path_error: f64,
    analytic_quadrature_error: f64,
    final_path_error: f64,
    momentum: f64,
    divergence: f64,
    pressure: f64,
    mean: f64,
    work: f64,
    seconds: f64,
    intermediate: bool,
    endpoints: bool,
    exact_intermediate: bool,
    cut_velocity: Vec<f64>,
    cut_x: f64,
    trace: Vec<Trace>,
}

const VISCOSITY: f64 = 0.2;
const INITIAL_X: f64 = TAU - 0.05;

fn maximum(values: impl IntoIterator<Item = f64>) -> f64 {
    values.into_iter().fold(0.0, |a, b| a.max(b.abs()))
}

fn in_fixed_observer(x: f64) -> bool {
    let wrapped = x.rem_euclid(TAU);
    0.04 < wrapped && wrapped < 0.10
}

/// For these sub-period pulses the open observer is reached iff the peak exceeds 0.09 m.
fn analytic_observer_entry(amplitude: f64, y: f64) -> bool {
    amplitude * y.sin() > 0.09
}

/// Reference membership in displacement coordinates avoids wrapping a rounded absolute sum.
fn in_analytic_observer(displacement: f64) -> bool {
    0.09 < displacement && displacement < 0.15
}

/// None means this representation cannot express the scaled open region.
fn scaled_observation(row: &ResultRow) -> Option<bool> {
    let lower = INITIAL_X + 0.45 * row.amplitude;
    let upper = INITIAL_X + 0.75 * row.amplitude;
    (lower > INITIAL_X && upper > lower)
        .then(|| row.trace.iter().any(|t| lower < t.x && t.x < upper))
}

fn operator(ny: usize) -> Result<PeriodicStokes3, Box<dyn Error>> {
    let shape = [3, ny, 4];
    let n = shape.into_iter().product();
    Ok(PeriodicStokes3::new(
        Grid3::new(
            shape,
            [TAU; 3],
            GridLimits {
                cells: n,
                faces: 3 * n,
            },
        )?,
        VISCOSITY,
    )?)
}

fn limits(op: &PeriodicStokes3) -> Stokes3Limits {
    Stokes3Limits {
        workspace_values: 32 * op.grid().cells() + 4096,
        momentum: 1e-8,
        divergence: 1e-10,
        velocity_imaginary: 1e-10,
        pressure_imaginary: 1e-10,
        work_balance: 1e-8,
    }
}

fn face_mode(grid: &Grid3) -> Vec<f64> {
    let half = grid.spacing()[1] / 2.0;
    let average = half.sin() / half;
    grid.faces()
        .map(|face| match face.axis() {
            Axis3::X => average * grid.face_center(face.tail(), Axis3::X).unwrap()[1].sin(),
            Axis3::Y | Axis3::Z => 0.0,
        })
        .collect()
}

/// Linear reconstruction of X-face averages along Y, including the periodic seam.
/// The admitted shear is constant along X and Z; this is not a general MAC transfer.
fn sample_shear(grid: &Grid3, values: &[f64], y: f64) -> f64 {
    let coordinate = y.rem_euclid(grid.lengths()[1]) / grid.spacing()[1] - 0.5;
    let left = coordinate.floor();
    let fraction = coordinate - left;
    let ny = grid.shape()[1] as i64;
    let at = |row: i64| {
        let cell = grid
            .cell_index([0, row.rem_euclid(ny) as usize, 0])
            .unwrap();
        values[grid.face_index(cell, Axis3::X).unwrap()]
    };
    (1.0 - fraction) * at(left as i64) + fraction * at(left as i64 + 1)
}

fn modal_control(ny: usize) -> Result<(f64, f64), Box<dyn Error>> {
    let op = operator(ny)?;
    let mode = face_mode(op.grid());
    let viscous = op.viscous(&op.velocity(mode.clone())?)?;
    let h = op.grid().spacing()[1];
    let eigenvalue = 4.0 * VISCOSITY / (h * h) * (TAU / (2.0 * ny as f64)).sin().powi(2);
    let defect = maximum(viscous.iter().zip(&mode).map(|(a, m)| a + eigenvalue * m));
    Ok((eigenvalue, defect))
}

fn mean_control() -> Result<(f64, f64, f64), Box<dyn Error>> {
    let op = operator(7)?;
    let old = [0.2, -0.3, 0.4];
    let acceleration = [0.5, -0.25, 0.125];
    let dt = 0.125;
    let velocities = op.grid().faces().map(|f| old[f.axis().index()]).collect();
    let force = op
        .grid()
        .faces()
        .map(|f| acceleration[f.axis().index()])
        .collect();
    let mut state = op.state(velocities, vec![0.0; op.grid().cells()], 0.0)?;
    let mut budget = Stokes3Budget::new(1_000_000);
    let outcome = state
        .prepare(op.force(force)?, dt, limits(&op), &mut budget)?
        .commit();
    let error = maximum(
        op.grid()
            .faces()
            .zip(outcome.committed().velocity().as_slice())
            .map(|(f, u)| u - (old[f.axis().index()] + dt * acceleration[f.axis().index()])),
    );
    Ok((
        error,
        outcome.receipt().diagnostics().maximum_momentum(),
        maximum(outcome.committed().pressure().as_slice().iter().copied()),
    ))
}

fn run_case(
    label: &str,
    ny: usize,
    steps: usize,
    amplitude: f64,
    y: f64,
    forcing: Forcing,
) -> Result<ResultRow, Box<dyn Error>> {
    let started = Instant::now();
    let op = operator(ny)?;
    let grid = op.grid();
    let mode = face_mode(grid);
    let pulse = Pulse {
        displacement: amplitude,
    };
    let dt = 1.0 / steps as f64;
    let mut state = op.state(vec![0.0; grid.face_count()], vec![0.0; grid.cells()], 0.0)?;
    let mut row = ResultRow {
        label: label.into(),
        ny,
        steps,
        amplitude,
        velocity_error: 0.0,
        path_error: 0.0,
        analytic_quadrature_error: 0.0,
        final_path_error: 0.0,
        momentum: 0.0,
        divergence: 0.0,
        pressure: 0.0,
        mean: 0.0,
        work: 0.0,
        seconds: 0.0,
        intermediate: false,
        endpoints: in_fixed_observer(INITIAL_X),
        exact_intermediate: false,
        cut_velocity: Vec::new(),
        cut_x: INITIAL_X,
        trace: Vec::with_capacity(steps),
    };
    let mut x = INITIAL_X;
    let mut analytic_x = INITIAL_X;
    for step in 1..=steps {
        let old_time = state.current().time();
        let endpoint = old_time + dt;
        let [_, old_a, _] = pulse.values(old_time);
        let [b, a, derivative] = pulse.values(endpoint);
        let old_speed = sample_shear(grid, state.current().velocity().as_slice(), y);
        let target: Vec<_> = mode.iter().map(|m| a * m).collect();
        let values = match forcing {
            Forcing::Discrete => {
                let viscous = op.viscous(&op.velocity(target.clone())?)?;
                target
                    .iter()
                    .zip(&mode)
                    .zip(viscous)
                    .map(|((u, m), laplacian)| (u - old_a * m) / dt - laplacian)
                    .collect()
            }
            Forcing::Continuum | Forcing::WrongSign | Forcing::WrongViscosity => {
                let viscosity = if matches!(forcing, Forcing::WrongViscosity) {
                    2.0 * VISCOSITY
                } else {
                    VISCOSITY
                };
                let sign = if matches!(forcing, Forcing::WrongSign) {
                    -1.0
                } else {
                    1.0
                };
                mode.iter()
                    .map(|m| sign * (derivative + viscosity * a) * m)
                    .collect()
            }
        };
        let mut budget = Stokes3Budget::new(1_000_000);
        let outcome = state
            .prepare(op.force(values)?, dt, limits(&op), &mut budget)?
            .commit();
        let diagnostic = outcome.receipt().diagnostics();
        row.momentum = row.momentum.max(diagnostic.maximum_momentum());
        row.divergence = row.divergence.max(diagnostic.maximum_divergence());
        row.mean = row.mean.max(maximum(diagnostic.mean_velocity()));
        row.work = row.work.max(diagnostic.work().defect.abs());
        row.pressure = row.pressure.max(maximum(
            outcome.committed().pressure().as_slice().iter().copied(),
        ));
        let actual = outcome.committed().velocity().as_slice();
        let velocity_error = maximum(actual.iter().zip(&target).map(|(u, v)| u - v));
        let speed = sample_shear(grid, actual, y);
        x += 0.5 * dt * (old_speed + speed);
        analytic_x += 0.5 * dt * (old_a + a) * y.sin();
        let exact_x = INITIAL_X + b * y.sin();
        let path_error = (x - exact_x).abs();
        let analytic_error = (analytic_x - exact_x).abs();
        row.velocity_error = row.velocity_error.max(velocity_error);
        row.path_error = row.path_error.max(path_error);
        row.analytic_quadrature_error = row.analytic_quadrature_error.max(analytic_error);
        row.intermediate |= in_fixed_observer(x);
        row.exact_intermediate |= in_analytic_observer(b * y.sin());
        if step == steps / 2 {
            row.cut_velocity = actual.to_vec();
            row.cut_x = x;
        }
        row.trace.push(Trace {
            time: endpoint,
            x,
            exact_x,
            velocity_error,
            path_error,
            analytic_quadrature_error: analytic_error,
        });
    }
    row.endpoints |= in_fixed_observer(x);
    row.final_path_error = (x - INITIAL_X).abs();
    row.seconds = started.elapsed().as_secs_f64();
    Ok(row)
}

fn write_row(output: &mut impl Write, row: &ResultRow) -> std::io::Result<()> {
    writeln!(
        output,
        "{},{},{},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.6},{},{},{}",
        row.label,
        row.ny,
        row.steps,
        row.amplitude,
        row.velocity_error,
        row.path_error,
        row.analytic_quadrature_error,
        row.final_path_error,
        row.momentum,
        row.divergence,
        row.pressure,
        row.mean,
        row.work,
        row.seconds,
        row.intermediate,
        row.endpoints,
        row.exact_intermediate
    )
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if args.len() != 1 {
        return Err("expected one output directory".into());
    }
    let directory = Path::new(&args[0]);
    fs::create_dir(directory)?;
    let mut summary = fs::File::create(directory.join("summary.csv"))?;
    writeln!(
        summary,
        "case,ny,steps,amplitude_m,max_velocity_error_m_s,max_path_error_m,analytic_trapezoid_error_m,final_path_error_m,momentum_m_s2,divergence_s_inv,pressure_m2_s2,mean_m_s,work_defect,seconds,sampled_intermediate_observed,endpoints_observed,analytic_sampled_intermediate_observed"
    )?;
    let mut controls = fs::File::create(directory.join("controls.csv"))?;
    writeln!(
        controls,
        "case,ny,discrete_viscous_eigenvalue_s_inv,eigenmode_defect_m_s2,mean_velocity_error_m_s,momentum_m_s2,pressure_m2_s2"
    )?;
    for ny in [7, 8, 15, 16, 32, 64, 128] {
        let (eigenvalue, defect) = modal_control(ny)?;
        writeln!(controls, "mode,{ny},{eigenvalue:.17e},{defect:.17e},0,0,0")?;
    }
    let (mean, momentum, pressure) = mean_control()?;
    writeln!(
        controls,
        "forced_mean,7,0,0,{mean:.17e},{momentum:.17e},{pressure:.17e}"
    )?;
    for steps in [32, 64, 128, 256, 512, 1024] {
        let row = run_case("temporal", 128, steps, 0.2, TAU / 4.0, Forcing::Continuum)?;
        write_row(&mut summary, &row)?;
        if steps == 256 {
            let mut trace = fs::File::create(directory.join("trajectory.csv"))?;
            writeln!(
                trace,
                "time_s,unwrapped_x_m,analytic_x_m,velocity_error_m_s,path_error_m,analytic_trapezoid_error_m"
            )?;
            for t in &row.trace {
                writeln!(
                    trace,
                    "{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e}",
                    t.time,
                    t.x,
                    t.exact_x,
                    t.velocity_error,
                    t.path_error,
                    t.analytic_quadrature_error
                )?;
            }
        }
    }
    let mut spatial = fs::File::create(directory.join("spatial.csv"))?;
    writeln!(
        spatial,
        "ny,coarse_steps,fine_steps,richardson_cut_velocity_error_m_s,richardson_cut_path_error_m"
    )?;
    for ny in [8, 16, 32, 64] {
        let coarse = run_case(
            "spatial_coarse",
            ny,
            1024,
            0.2,
            TAU / 4.0,
            Forcing::Continuum,
        )?;
        let fine = run_case("spatial_fine", ny, 2048, 0.2, TAU / 4.0, Forcing::Continuum)?;
        let error = maximum(
            fine.cut_velocity
                .iter()
                .zip(&coarse.cut_velocity)
                .map(|(a, b)| 2.0 * a - b),
        );
        let path = (2.0 * fine.cut_x - coarse.cut_x - (INITIAL_X + 0.2)).abs();
        writeln!(spatial, "{ny},1024,2048,{error:.17e},{path:.17e}")?;
        write_row(&mut summary, &coarse)?;
        write_row(&mut summary, &fine)?;
        if ny == 64 {
            let finer = run_case(
                "spatial_check",
                ny,
                4096,
                0.2,
                TAU / 4.0,
                Forcing::Continuum,
            )?;
            let mut check = fs::File::create(directory.join("spatial_time_check.csv"))?;
            writeln!(
                check,
                "ny,finer_steps,richardson_velocity_error_m_s,richardson_path_error_m,extrapolation_velocity_change_m_s,extrapolation_path_change_m"
            )?;
            let finer_error = maximum(
                finer
                    .cut_velocity
                    .iter()
                    .zip(&fine.cut_velocity)
                    .map(|(a, b)| 2.0 * a - b),
            );
            let finer_path = (2.0 * finer.cut_x - fine.cut_x - (INITIAL_X + 0.2)).abs();
            let change = maximum(
                finer
                    .cut_velocity
                    .iter()
                    .zip(&fine.cut_velocity)
                    .zip(&coarse.cut_velocity)
                    .map(|((a, b), c)| 2.0 * a - 3.0 * b + c),
            );
            let path_change = (2.0 * finer.cut_x - 3.0 * fine.cut_x + coarse.cut_x).abs();
            writeln!(
                check,
                "{ny},4096,{finer_error:.17e},{finer_path:.17e},{change:.17e},{path_change:.17e}"
            )?;
            write_row(&mut summary, &finer)?;
        }
    }
    for (label, ny, amplitude, y, forcing) in [
        ("zero", 16, 0.0, TAU / 4.0, Forcing::Continuum),
        ("discrete_odd", 15, 0.2, TAU / 4.0, Forcing::Discrete),
        ("discrete_even", 16, 0.2, TAU / 4.0, Forcing::Discrete),
        ("seam", 32, 0.2, TAU - 0.1 * TAU / 32.0, Forcing::Continuum),
        ("wrong_sign", 32, 0.2, TAU / 4.0, Forcing::WrongSign),
        (
            "wrong_viscosity",
            32,
            0.2,
            TAU / 4.0,
            Forcing::WrongViscosity,
        ),
    ] {
        write_row(
            &mut summary,
            &run_case(label, ny, 128, amplitude, y, forcing)?,
        )?;
    }
    let mut detection = fs::File::create(directory.join("detection.csv"))?;
    writeln!(
        detection,
        "amplitude_m,max_displacement_m,scaled_lower_m,scaled_upper_m,region_representable,scaled_sampled_intermediate_observed,fixed_sampled_intermediate_observed,analytic_fixed_continuous_entry,max_path_error_m"
    )?;
    for amplitude in [
        0.2, 0.1, 0.09001, 0.09, 0.08999, 0.05, 1e-6, 1e-10, 1e-12, 1e-13, 1e-14, 1e-15, 1e-16,
    ] {
        let row = run_case(
            "detection",
            32,
            128,
            amplitude,
            TAU / 4.0,
            Forcing::Continuum,
        )?;
        let lower = INITIAL_X + 0.45 * amplitude;
        let upper = INITIAL_X + 0.75 * amplitude;
        let observation = scaled_observation(&row);
        let representable = observation.is_some();
        let observed = observation.unwrap_or(false);
        let displacement = maximum(row.trace.iter().map(|t| t.x - INITIAL_X));
        writeln!(
            detection,
            "{amplitude:.17e},{displacement:.17e},{lower:.17e},{upper:.17e},{representable},{observed},{},{},{:.17e}",
            row.intermediate,
            analytic_observer_entry(amplitude, TAU / 4.0),
            row.path_error
        )?;
        write_row(&mut summary, &row)?;
    }
    println!("wrote bounded shear experiment to {}", directory.display());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pulse_has_zero_endpoints_and_independent_derivative_checks() {
        let pulse = Pulse { displacement: 0.2 };
        assert_eq!(pulse.values(0.0), [0.0; 3]);
        assert_eq!(pulse.values(1.0), [0.0; 3]);
        let peak = pulse.values(0.5);
        assert_eq!(peak[0], 0.2);
        assert!(peak[1].abs() < 1e-15);
        assert!((peak[2] + 0.8 * PI.powi(2)).abs() < 1e-14);
        for t in [0.2, 0.35, 0.65, 0.8] {
            let h = 1e-6;
            let [_, a, da] = pulse.values(t);
            assert!(
                ((pulse.values(t + h)[0] - pulse.values(t - h)[0]) / (2.0 * h) - a).abs() < 1e-8
            );
            assert!(
                ((pulse.values(t + h)[1] - pulse.values(t - h)[1]) / (2.0 * h) - da).abs() < 1e-7
            );
        }
    }

    #[test]
    fn zero_pulse_and_discrete_targets_remain_distinct_checks() {
        let zero = run_case("zero", 8, 32, 0.0, TAU / 4.0, Forcing::Continuum).unwrap();
        assert_eq!(zero.velocity_error, 0.0);
        assert_eq!(zero.path_error, 0.0);
        let exact = run_case("discrete", 7, 32, 0.2, TAU / 4.0, Forcing::Discrete).unwrap();
        assert!(exact.velocity_error < 1e-12);
        assert!(exact.path_error > 1e-3);
    }

    #[test]
    fn intermediate_detection_survives_endpoint_agreement() {
        let row = run_case("pulse", 32, 256, 0.2, TAU / 4.0, Forcing::Continuum).unwrap();
        assert!(row.intermediate && row.exact_intermediate);
        assert!(!row.endpoints);
        assert!(row.final_path_error < 0.01);
    }

    #[test]
    fn analytic_boundary_touch_is_not_an_open_observer_entry() {
        assert!(!in_analytic_observer(0.09));
        assert!(!in_analytic_observer(0.15));
        let touch = run_case("touch", 8, 32, 0.09, TAU / 4.0, Forcing::Continuum).unwrap();
        assert!(!touch.exact_intermediate);
        let entry = run_case("entry", 8, 32, 0.09001, TAU / 4.0, Forcing::Continuum).unwrap();
        assert!(entry.exact_intermediate);
    }

    #[test]
    fn coarse_numerical_path_can_miss_a_true_near_threshold_entry() {
        let row = run_case(
            "near_threshold",
            32,
            128,
            0.09001,
            TAU / 4.0,
            Forcing::Continuum,
        )
        .unwrap();
        assert!(analytic_observer_entry(row.amplitude, TAU / 4.0));
        assert!(row.exact_intermediate);
        assert!(!row.intermediate);
        assert!(row.path_error > 1e-3);
    }

    #[test]
    fn tiny_signal_loss_and_unrepresentable_region_are_distinct() {
        let tiny = run_case("tiny", 32, 128, 1e-14, TAU / 4.0, Forcing::Continuum).unwrap();
        assert!(tiny.trace.iter().all(|t| t.x == INITIAL_X));
        assert_eq!(scaled_observation(&tiny), Some(false));
        let collapsed =
            run_case("collapsed", 32, 128, 1e-15, TAU / 4.0, Forcing::Continuum).unwrap();
        assert_eq!(scaled_observation(&collapsed), None);
    }

    #[test]
    fn mismatched_equations_pass_solver_residuals_but_fail_target_accuracy() {
        for forcing in [Forcing::WrongSign, Forcing::WrongViscosity] {
            let row = run_case("wrong", 16, 128, 0.2, TAU / 4.0, forcing).unwrap();
            assert!(row.momentum < 1e-8);
            assert!(row.velocity_error > 1e-3);
        }
    }

    #[test]
    fn shear_reconstruction_is_periodic_across_the_seam() {
        let op = operator(7).unwrap();
        let mode = face_mode(op.grid());
        for y in [-0.05, 0.0, 0.05] {
            assert!(
                (sample_shear(op.grid(), &mode, y) - sample_shear(op.grid(), &mode, y + TAU)).abs()
                    < 1e-14
            );
        }
    }

    #[test]
    fn discrete_modal_operator_and_forced_mean_match_their_contracts() {
        for ny in [7, 8, 15, 16] {
            let (eigenvalue, defect) = modal_control(ny).unwrap();
            assert!(eigenvalue > 0.0);
            assert!(defect < 1e-12);
        }
        let (mean, momentum, pressure) = mean_control().unwrap();
        assert!(mean < 1e-14 && momentum < 1e-12 && pressure < 1e-14);
        assert!(!analytic_observer_entry(0.09, TAU / 4.0));
        assert!(analytic_observer_entry(0.09001, TAU / 4.0));
    }
}
