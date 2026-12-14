//! Bounded continuum-forced periodic Stokes example, with CSV physical fields.
//! Run with no arguments, or: nx ny nz steps dt_seconds output.csv.

use std::{
    error::Error,
    f64::consts::TAU,
    fs::OpenOptions,
    io::{BufWriter, Write},
    path::PathBuf,
};

use navier::cartesian::{
    Axis3, Grid3, GridLimits, PeriodicStokes3, Stokes3Budget, Stokes3Diagnostics, Stokes3Limits,
    StokesFrame3,
};

const VISCOSITY: f64 = 0.2;
const MAX_CELLS: usize = 65_536;
const MAX_ROWS: usize = 2_000_000;

struct Options {
    shape: [usize; 3],
    steps: usize,
    timestep: f64,
    output: PathBuf,
}

impl Options {
    fn parse(arguments: &[String]) -> Result<Self, Box<dyn Error>> {
        let options = if arguments.is_empty() {
            Self {
                shape: [8; 3],
                steps: 8,
                timestep: 0.025,
                output: "periodic-stokes3.csv".into(),
            }
        } else if arguments.len() == 6 {
            Self {
                shape: [
                    arguments[0].parse()?,
                    arguments[1].parse()?,
                    arguments[2].parse()?,
                ],
                steps: arguments[3].parse()?,
                timestep: arguments[4].parse()?,
                output: (&arguments[5]).into(),
            }
        } else {
            return Err(
                "expected either no arguments or: nx ny nz steps dt_seconds output.csv".into(),
            );
        };
        if options.shape.iter().any(|n| !(3..=64).contains(n)) {
            return Err("each periodic axis requires 3..=64 cells".into());
        }
        if !(1..=128).contains(&options.steps) {
            return Err("steps must be in 1..=128".into());
        }
        if !options.timestep.is_finite() || !(1e-6..=1.0).contains(&options.timestep) {
            return Err("dt_seconds must be finite and in 1e-6..=1".into());
        }
        let cells = options.shape.into_iter().product::<usize>();
        if cells > MAX_CELLS {
            return Err("the grid exceeds the 65,536-cell storage limit".into());
        }
        if 4 * cells * (options.steps + 1) > MAX_ROWS {
            return Err("the requested snapshots exceed the 2,000,000-row output limit".into());
        }
        Ok(options)
    }
}

fn sinc(value: f64) -> f64 {
    if value == 0.0 {
        1.0
    } else {
        value.sin() / value
    }
}

/// Analytic continuum averages, with f=u_t-nu*Delta(u)+grad(p).
/// u=e^-t(2sin(2y)cos(x)sin(z), sin²(y)sin(x)sin(z), -sin(2y)sin(x)cos(z)).
/// p=e^-t cos(x)cos(y)cos(z), stored as cell averages with cell-zero gauge.
fn fields(grid: &Grid3, time: f64) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let h = grid.spacing();
    let s1 = h.map(|h| sinc(h / 2.0));
    let s2y = sinc(h[1]);
    let decay = (-time).exp();
    let mut velocity = Vec::with_capacity(grid.face_count());
    let mut forcing = Vec::with_capacity(grid.face_count());
    for face in grid.faces() {
        let [x, y, z] = grid.face_center(face.tail(), face.axis()).unwrap();
        let (u, force) = match face.axis() {
            Axis3::X => {
                let u = 2.0 * (2.0 * y).sin() * s2y * x.cos() * z.sin() * s1[2];
                let gradient = -x.sin() * y.cos() * s1[1] * z.cos() * s1[2];
                (u, (6.0 * VISCOSITY - 1.0) * u + gradient)
            }
            Axis3::Y => {
                let along = x.sin() * s1[0] * z.sin() * s1[2];
                let u = y.sin().powi(2) * along;
                let gradient = -x.cos() * s1[0] * y.sin() * z.cos() * s1[2];
                let force = ((VISCOSITY - 0.5) + (0.5 - 3.0 * VISCOSITY) * (2.0 * y).cos()) * along
                    + gradient;
                (u, force)
            }
            Axis3::Z => {
                let u = -(2.0 * y).sin() * s2y * x.sin() * s1[0] * z.cos();
                let gradient = -x.cos() * s1[0] * y.cos() * s1[1] * z.sin();
                (u, (6.0 * VISCOSITY - 1.0) * u + gradient)
            }
        };
        velocity.push(decay * u);
        forcing.push(decay * force);
    }
    let average = s1.into_iter().product::<f64>();
    let mut pressure: Vec<_> = (0..grid.cells())
        .map(|cell| {
            let [x, y, z] = grid.cell_center(cell).unwrap();
            decay * average * x.cos() * y.cos() * z.cos()
        })
        .collect();
    let gauge = pressure[0];
    for value in &mut pressure {
        *value -= gauge;
    }
    (velocity, pressure, forcing)
}

fn snapshot(
    output: &mut impl Write,
    grid: &Grid3,
    frame: &StokesFrame3<'_>,
) -> Result<(), Box<dyn Error>> {
    for (face, value) in grid.faces().zip(frame.velocity().as_slice()) {
        let [x, y, z] = grid.face_center(face.tail(), face.axis()).unwrap();
        let component = ["u", "v", "w"][face.axis().index()];
        writeln!(
            output,
            "face,{},{:.17e},{},{},{:.17e},{:.17e},{:.17e},{:.17e},m/s",
            frame.step(),
            frame.time(),
            component,
            face.tail(),
            x,
            y,
            z,
            value
        )?;
    }
    for (cell, value) in frame.pressure().as_slice().iter().enumerate() {
        let [x, y, z] = grid.cell_center(cell).unwrap();
        writeln!(
            output,
            "cell,{},{:.17e},p,{},{:.17e},{:.17e},{:.17e},{:.17e},m2/s2",
            frame.step(),
            frame.time(),
            cell,
            x,
            y,
            z,
            value
        )?;
    }
    Ok(())
}

fn diagnostics(
    output: &mut impl Write,
    frame: &StokesFrame3<'_>,
    diagnostic: &Stokes3Diagnostics,
) -> Result<(), Box<dyn Error>> {
    let work = diagnostic.work();
    for (quantity, value, unit) in [
        ("momentum_max", diagnostic.maximum_momentum(), "m/s2"),
        ("divergence_max", diagnostic.maximum_divergence(), "1/s"),
        ("velocity_imaginary", diagnostic.velocity_imaginary(), "m/s"),
        (
            "pressure_imaginary",
            diagnostic.pressure_imaginary(),
            "m2/s2",
        ),
        ("mean_u", diagnostic.mean_velocity()[0], "m/s"),
        ("mean_v", diagnostic.mean_velocity()[1], "m/s"),
        ("mean_w", diagnostic.mean_velocity()[2], "m/s"),
        ("pressure_mean", diagnostic.pressure_mean(), "m2/s2"),
        ("old_energy_per_density", work.old_energy, "m5/s2"),
        ("energy_per_density", work.energy, "m5/s2"),
        (
            "temporal_dissipation_per_density",
            work.temporal_dissipation,
            "m5/s2",
        ),
        (
            "viscous_dissipation_rate_per_density",
            work.viscous_dissipation,
            "m5/s3",
        ),
        ("force_work_per_density", work.force_work, "m5/s2"),
        ("residual_work_per_density", work.residual_work, "m5/s2"),
        ("pressure_work_per_density", work.pressure_work, "m5/s2"),
        ("work_defect_per_density", work.defect, "m5/s2"),
    ] {
        writeln!(
            output,
            "diagnostic,{},{:.17e},{},,,,,{:.17e},{}",
            frame.step(),
            frame.time(),
            quantity,
            value,
            unit
        )?;
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let arguments: Vec<_> = std::env::args().skip(1).collect();
    if arguments.len() == 1 && matches!(arguments[0].as_str(), "--help" | "-h") {
        println!(
            "periodic_stokes3 [nx ny nz steps dt_seconds output.csv]\nDefaults: 8 8 8 8 0.025 periodic-stokes3.csv\nDomain: (2π m)^3, viscosity: 0.2 m²/s. Each axis: 3..64; steps: 1..128; dt: 1e-6..1 s.\nBounds: 65,536 cells and 2,000,000 snapshot rows. Output must be a new file."
        );
        return Ok(());
    }
    let options = Options::parse(&arguments)?;
    let grid = Grid3::new(
        options.shape,
        [TAU; 3],
        GridLimits {
            cells: MAX_CELLS,
            faces: 3 * MAX_CELLS,
        },
    )?;
    let op = PeriodicStokes3::new(grid, VISCOSITY)?;
    let limits = Stokes3Limits {
        workspace_values: 32 * op.grid().cells() + 4096,
        momentum: 1e-8,
        divergence: 1e-10,
        velocity_imaginary: 1e-10,
        pressure_imaginary: 1e-10,
        work_balance: 1e-8,
    };
    let mut allowance = Stokes3Budget::new(100_000_000);
    let (velocity, pressure, _) = fields(op.grid(), 0.0);
    let mut state = op.state(velocity, pressure, 0.0)?;
    let file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&options.output)?;
    let mut output = BufWriter::new(file);
    writeln!(
        output,
        "kind,step,time_s,quantity,cell,x_m,y_m,z_m,value,unit"
    )?;
    snapshot(&mut output, op.grid(), state.current())?;
    for _ in 0..options.steps {
        let endpoint = state.current().time() + options.timestep;
        let (_, _, force) = fields(op.grid(), endpoint);
        let outcome = state
            .prepare(op.force(force)?, options.timestep, limits, &mut allowance)?
            .commit();
        snapshot(&mut output, op.grid(), outcome.committed())?;
        diagnostics(
            &mut output,
            outcome.committed(),
            outcome.receipt().diagnostics(),
        )?;
    }
    output.flush()?;
    println!(
        "Wrote {} steps on {}×{}×{} cells to {} (final time {:.6} s).",
        state.current().step(),
        options.shape[0],
        options.shape[1],
        options.shape[2],
        options.output.display(),
        state.current().time()
    );
    Ok(())
}
