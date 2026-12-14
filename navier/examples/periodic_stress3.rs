//! Bounded joint field/stress refinement for periodic 3D linear Stokes.
//! Errors are floating numerical evidence, not certified bounds or boundary traction.

use navier::cartesian::{
    Grid3, GridLimits, PeriodicStokes3, Stokes3Budget, Stokes3Limits, StokesFrame3,
};
use std::{
    error::Error,
    f64::consts::TAU,
    fs::OpenOptions,
    io::{BufWriter, Write},
    path::PathBuf,
};

#[path = "periodic_stress3/observation.rs"]
pub(crate) mod observation;
#[path = "periodic_stress3/reference.rs"]
pub(crate) mod reference;

type Result<T> = std::result::Result<T, Box<dyn Error>>;
const MAX_CELLS: usize = reference::MAX_SIDE * reference::MAX_SIDE * reference::MAX_SIDE;
const WORK: u64 = 100_000_000;
pub(crate) const SIZES: [usize; 3] = [12, 16, 24];
pub(crate) const BASE_STEPS: usize = 64;
pub(crate) const MINIMUM_ORDER: f64 = 1.7;
pub(crate) const TIME_FRACTION: f64 = 0.02;

#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct Norm {
    pub(crate) rms: f64,
    pub(crate) maximum: f64,
}

#[derive(Clone, Copy, Default)]
struct Accumulator {
    square: f64,
    maximum: f64,
    count: usize,
}
impl Accumulator {
    fn add(&mut self, error: f64) -> Result<()> {
        self.square += error * error;
        self.maximum = self.maximum.max(error.abs());
        self.count += 1;
        if !error.is_finite() || !self.square.is_finite() {
            return Err("nonfinite fidelity error".into());
        }
        Ok(())
    }
    fn finish(self) -> Norm {
        Norm {
            rms: (self.square / self.count as f64).sqrt(),
            maximum: self.maximum,
        }
    }
}

pub(crate) struct Run {
    pub(crate) size: usize,
    pub(crate) steps: usize,
    pub(crate) time: f64,
    pub(crate) dt: f64,
    pub(crate) errors: [Norm; 10],
    pub(crate) solve_errors: [Norm; 10],
    pub(crate) momentum: f64,
    pub(crate) divergence: f64,
    pub(crate) operations: u64,
    pub(crate) workspace: usize,
    velocity: Vec<f64>,
    pressure: Vec<f64>,
}

fn copied(values: &[f64]) -> Result<Vec<f64>> {
    let mut result = Vec::new();
    result.try_reserve_exact(values.len())?;
    result.extend_from_slice(values);
    Ok(result)
}

pub(crate) fn operator(size: usize) -> Result<PeriodicStokes3> {
    if !(3..=reference::MAX_SIDE).contains(&size) {
        return Err("fidelity grid requires 3..=24 cells per axis".into());
    }
    Ok(PeriodicStokes3::new(
        Grid3::new(
            [size; 3],
            [TAU; 3],
            GridLimits {
                cells: MAX_CELLS,
                faces: 3 * MAX_CELLS,
            },
        )?,
        reference::VISCOSITY,
    )?)
}

fn errors(frame: &StokesFrame3<'_>) -> Result<[Norm; 10]> {
    let grid = frame.velocity().operator().grid();
    let shape = grid.shape();
    let n = grid.cells();
    let exact = reference::fields(shape, frame.time())?;
    let pm = observation::mean(frame.pressure().as_slice())?;
    let em = observation::mean(&exact.pressure)?;
    let mut sums = [Accumulator::default(); 10];
    for cell in 0..n {
        for (a, sum) in sums.iter_mut().take(3).enumerate() {
            sum.add(frame.velocity().as_slice()[a * n + cell] - exact.velocity[a * n + cell])?;
        }
        sums[3].add((frame.pressure().as_slice()[cell] - pm) - (exact.pressure[cell] - em))?;
        let observed = observation::tensor(frame, cell, pm)?;
        let exact = reference::stress(shape, cell, frame.time())?;
        for a in 0..6 {
            sums[4 + a].add(observed[a] - exact[a])?;
        }
    }
    Ok(sums.map(Accumulator::finish))
}

fn difference(left: &StokesFrame3<'_>, right: &StokesFrame3<'_>) -> Result<[Norm; 10]> {
    let n = left.velocity().operator().grid().cells();
    if !std::ptr::eq(left.velocity().operator(), right.velocity().operator()) {
        return Err("different fidelity observation owners".into());
    }
    let lm = observation::mean(left.pressure().as_slice())?;
    let rm = observation::mean(right.pressure().as_slice())?;
    let mut sums = [Accumulator::default(); 10];
    for cell in 0..n {
        for (a, sum) in sums.iter_mut().take(3).enumerate() {
            sum.add(
                left.velocity().as_slice()[a * n + cell]
                    - right.velocity().as_slice()[a * n + cell],
            )?;
        }
        sums[3].add(
            (left.pressure().as_slice()[cell] - lm) - (right.pressure().as_slice()[cell] - rm),
        )?;
        let ls = observation::tensor(left, cell, lm)?;
        let rs = observation::tensor(right, cell, rm)?;
        for a in 0..6 {
            sums[4 + a].add(ls[a] - rs[a])?;
        }
    }
    Ok(sums.map(Accumulator::finish))
}

pub(crate) fn run(size: usize, steps: usize, budget: &mut Stokes3Budget) -> Result<Run> {
    if !(1..=128).contains(&steps) {
        return Err("fidelity run requires 1..=128 steps".into());
    }
    let op = operator(size)?;
    let n = op.grid().cells();
    let dt = reference::FINAL_TIME / steps as f64;
    let initial = reference::fields([size; 3], 0.0)?;
    let mut state = op.state(initial.velocity, initial.pressure, 0.0)?;
    let limits = Stokes3Limits {
        workspace_values: 32 * n + 4096,
        momentum: 1e-8,
        divergence: 1e-10,
        velocity_imaginary: 1e-10,
        pressure_imaginary: 1e-10,
        work_balance: 1e-8,
    };
    let mut momentum = 0.0_f64;
    let mut divergence = 0.0_f64;
    let mut workspace = 0;
    let start = budget.remaining();
    for _ in 0..steps {
        let endpoint = state.current().time() + dt;
        let force = reference::fields([size; 3], endpoint)?.force;
        let outcome = state
            .prepare(op.force(force)?, dt, limits, budget)?
            .commit();
        momentum = momentum.max(outcome.receipt().diagnostics().maximum_momentum());
        divergence = divergence.max(outcome.receipt().diagnostics().maximum_divergence());
        workspace = workspace.max(outcome.receipt().workspace_values());
    }
    let measured = errors(state.current())?;
    let (u, p) = reference::discrete_endpoint(size, steps, dt)?;
    let discrete = op.state(u, p, state.current().time())?;
    let solve_errors = difference(state.current(), discrete.current())?;
    Ok(Run {
        size,
        steps,
        dt,
        time: state.current().time(),
        errors: measured,
        solve_errors,
        momentum,
        divergence,
        operations: start - budget.remaining(),
        workspace,
        velocity: copied(state.current().velocity().as_slice())?,
        pressure: copied(state.current().pressure().as_slice())?,
    })
}

pub(crate) fn time_difference(base: &Run, refined: &Run) -> Result<[Norm; 10]> {
    if base.size != refined.size || base.time != refined.time {
        return Err("time comparison requires identical grid and endpoint".into());
    }
    let op = operator(base.size)?;
    let left = op.state(copied(&base.velocity)?, copied(&base.pressure)?, base.time)?;
    let right = op.state(
        copied(&refined.velocity)?,
        copied(&refined.pressure)?,
        refined.time,
    )?;
    difference(left.current(), right.current())
}

pub(crate) fn order(coarse: &Run, fine: &Run, quantity: usize) -> f64 {
    (coarse.errors[quantity].rms / fine.errors[quantity].rms).ln()
        / (fine.size as f64 / coarse.size as f64).ln()
}

pub(crate) fn qualify(rows: &[Run], half: &Run) -> Result<[Norm; 10]> {
    if rows.len() != 3
        || rows.iter().map(|r| r.size).collect::<Vec<_>>() != SIZES
        || rows.iter().any(|r| r.steps != BASE_STEPS)
        || half.size != SIZES[2]
        || half.steps != 2 * BASE_STEPS
    {
        return Err("unexpected bounded fidelity matrix".into());
    }
    for row in rows.iter().chain([half]) {
        for q in 0..10 {
            if row.errors[q].rms <= 0.0 || row.solve_errors[q].rms >= 0.01 * row.errors[q].rms {
                return Err(format!("solve contamination at n={} quantity={q}", row.size).into());
            }
        }
    }
    for pair in rows.windows(2) {
        for q in 0..10 {
            let value = order(&pair[0], &pair[1], q);
            if !value.is_finite() || value < MINIMUM_ORDER {
                return Err(format!("spatial order {value} for quantity {q}").into());
            }
        }
    }
    let change = time_difference(&rows[2], half)?;
    for (q, change) in change.iter().enumerate() {
        if change.rms > TIME_FRACTION * rows[2].errors[q].rms {
            return Err(format!("time contamination exceeds 2% for quantity {q}").into());
        }
    }
    Ok(change)
}

fn names() -> [&'static str; 10] {
    let mut names = ["u", "v", "w", "p_mean_zero", "", "", "", "", "", ""];
    names[4..].copy_from_slice(&observation::STRESS_NAMES);
    names
}

fn main() -> Result<()> {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    if arguments.len() == 1 && (arguments[0] == "--help" || arguments[0] == "-h") {
        println!(
            "periodic_stress3 [new-output.csv]\nFixed periodic Stokes matrix: 12^3,16^3,24^3, T=1/32 s, nu=0.2 m2/s, 64 steps; 24^3 time control uses 128.\n40 summary rows, at most 13824 cells, 100000000 numerical work credits. Stress is mean-zero-gauge kinematic stress, not absolute boundary traction or a certified bound."
        );
        return Ok(());
    }
    if arguments.len() > 1 {
        return Err("expected at most one new output path".into());
    }
    let output = arguments
        .first()
        .map(PathBuf::from)
        .unwrap_or_else(|| "periodic-stress3-fidelity.csv".into());
    if output.try_exists()? {
        return Err("output must be a new file".into());
    }
    let mut budget = Stokes3Budget::new(WORK);
    let rows: Vec<_> = SIZES
        .into_iter()
        .map(|n| run(n, BASE_STEPS, &mut budget))
        .collect::<Result<_>>()?;
    let half = run(SIZES[2], 2 * BASE_STEPS, &mut budget)?;
    let change = qualify(&rows, &half)?;
    let file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&output)?;
    let mut writer = BufWriter::new(file);
    writeln!(
        writer,
        "kind,n,steps,time_s,dt_s,nu_m2_s,quantity,rms_error,max_error,unit,order_from_previous,solve_rms,temporal_change_rms,temporal_fraction,momentum_max_m_s2,divergence_max_per_s,operations,workspace_slots"
    )?;
    for (index, row) in rows.iter().chain([&half]).enumerate() {
        for (q, name) in names().into_iter().enumerate() {
            let spatial_order = if index > 0 && index < 3 {
                format!("{:.9}", order(&rows[index - 1], row, q))
            } else {
                String::new()
            };
            let (temporal, fraction) = if index == 2 {
                (
                    format!("{:.17e}", change[q].rms),
                    format!("{:.17e}", change[q].rms / row.errors[q].rms),
                )
            } else {
                (String::new(), String::new())
            };
            writeln!(
                writer,
                "{},{},{},{:.17e},{:.17e},{:.17e},{},{:.17e},{:.17e},{},{},{:.17e},{},{},{:.17e},{:.17e},{},{}",
                if index < 3 { "spatial" } else { "time_control" },
                row.size,
                row.steps,
                row.time,
                row.dt,
                reference::VISCOSITY,
                name,
                row.errors[q].rms,
                row.errors[q].maximum,
                if q < 3 { "m/s" } else { "m2/s2" },
                spatial_order,
                row.solve_errors[q].rms,
                temporal,
                fraction,
                row.momentum,
                row.divergence,
                row.operations,
                row.workspace
            )?;
        }
    }
    writer.flush()?;
    println!(
        "Wrote 40 joint field/stress error rows to {}; work credits spent {}. Spatial orders >= {MINIMUM_ORDER}, time contamination <= 2%.",
        output.display(),
        WORK - budget.remaining()
    );
    Ok(())
}
