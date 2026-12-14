use navier::cartesian::{
    Grid3, Grid3Error, GridLimits, MomentumTransport3Error, MomentumTransport3Limits,
    MomentumTransport3Outcome, PeriodicStokes3, Stokes3Budget, Stokes3Cancellation, Stokes3Error,
    Stokes3Limits, StokesState3,
};
use std::{fmt::Write as _, io::Write, time::Instant};

#[path = "ledger.rs"]
pub(crate) mod ledger;
#[path = "observation.rs"]
pub(crate) mod observation;

pub(crate) const VISCOSITY: f64 = 0.15;
pub(crate) const MAX_CELLS: usize = 24 * 24 * 24;
const MAX_CSV_ROW: usize = 4096;

#[derive(Debug, thiserror::Error)]
pub(crate) enum Error {
    #[error(transparent)]
    Grid(#[from] Grid3Error),
    #[error(transparent)]
    Stokes(#[from] Stokes3Error),
    #[error(transparent)]
    Transport(#[from] MomentumTransport3Error),
    #[error(transparent)]
    Centered(#[from] navier::cartesian::CenteredTransport3Error),
    #[error(transparent)]
    Radau(#[from] navier::cartesian::RadauTransport3Error),
    #[error("allocation refused")]
    Allocation,
    #[error("invalid bounded decay case")]
    Case,
    #[error("invalid trajectory limits")]
    Limits,
    #[error("invalid initial discrete energy")]
    InitialEnergy,
    #[error("nonfinite native arithmetic in {0}")]
    Arithmetic(&'static str),
    #[error("trajectory identity overflow")]
    Count,
    #[error("trajectory continuity failed: {0}")]
    Continuity(&'static str),
    #[error("autonomous experiment requires zero supplied acceleration and work")]
    ExternalForce,
    #[error("trajectory {quantity}: {actual} exceeds {limit}")]
    LedgerLimit {
        quantity: &'static str,
        actual: f64,
        limit: f64,
    },
    #[error("native Hodge discrepancy {gap} exceeds relative limit for scale {scale}")]
    ObservationHodge { gap: f64, scale: f64 },
    #[error("observation work allowance exhausted")]
    ObservationWork,
    #[error("observation cancelled")]
    ObservationCancelled,
    #[error("bounded CSV output allowance exhausted")]
    OutputLimit,
    #[error("bounded CSV row formatting failed")]
    OutputFormat,
    #[error("CSV write failed after any already accepted steps: {0}")]
    Io(#[from] std::io::Error),
    #[error("an experiment may be run only from its original step zero")]
    AlreadyRun,
}

pub(crate) fn finite(x: f64, stage: &'static str) -> Result<f64, Error> {
    if x.is_finite() {
        Ok(x)
    } else {
        Err(Error::Arithmetic(stage))
    }
}
pub(crate) fn maximum(values: &[f64]) -> f64 {
    values.iter().fold(0.0_f64, |a, b| a.max(b.abs()))
}

pub(crate) fn zeros(n: usize) -> Result<Vec<f64>, Error> {
    let mut v = Vec::new();
    v.try_reserve_exact(n).map_err(|_| Error::Allocation)?;
    v.resize(n, 0.0);
    Ok(v)
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct Case {
    pub(crate) label: &'static str,
    pub(crate) shape: [usize; 3],
    pub(crate) steps: usize,
    pub(crate) timestep: f64,
    pub(crate) stride: usize,
}
impl Case {
    pub(crate) fn validate(self) -> Result<(), Error> {
        if self.shape.into_iter().any(|n| !(3..=24).contains(&n))
            || self.shape.into_iter().product::<usize>() > MAX_CELLS
            || !(1..=64).contains(&self.steps)
            || !(1..=64).contains(&self.stride)
            || !self.timestep.is_finite()
            || self.timestep <= 0.0
            || self.timestep * self.steps as f64 > 0.25
            || ![
                "single",
                "space16",
                "space24",
                "time24_half",
                "time24_quarter",
                "test",
            ]
            .contains(&self.label)
        {
            Err(Error::Case)
        } else {
            Ok(())
        }
    }
}

pub(crate) struct Resources {
    pub(crate) numerical: Stokes3Budget,
    observation_remaining: u64,
    pub(crate) observation_spent: u64,
    rows_remaining: usize,
    bytes_remaining: usize,
    pub(crate) rows_spent: usize,
    pub(crate) bytes_spent: usize,
    cancellation: Option<Stokes3Cancellation>,
}
impl Resources {
    pub(crate) fn new() -> Self {
        Self::bounded(150_000_000, 5_000_000, 512, 2 * 1024 * 1024, None)
    }
    pub(crate) fn bounded(
        operations: u64,
        observations: u64,
        rows: usize,
        bytes: usize,
        cancellation: Option<Stokes3Cancellation>,
    ) -> Self {
        let numerical = match &cancellation {
            Some(c) => Stokes3Budget::with_cancellation(operations, c.clone()),
            None => Stokes3Budget::new(operations),
        };
        Self {
            numerical,
            observation_remaining: observations,
            observation_spent: 0,
            rows_remaining: rows,
            bytes_remaining: bytes,
            rows_spent: 0,
            bytes_spent: 0,
            cancellation,
        }
    }
    fn observe_cell(&mut self) -> Result<(), Error> {
        if self
            .cancellation
            .as_ref()
            .is_some_and(Stokes3Cancellation::is_cancelled)
        {
            return Err(Error::ObservationCancelled);
        }
        self.observation_remaining = self
            .observation_remaining
            .checked_sub(1)
            .ok_or(Error::ObservationWork)?;
        self.observation_spent += 1;
        Ok(())
    }
    pub(crate) fn output(&mut self, writer: &mut impl Write, bytes: &[u8]) -> Result<(), Error> {
        let rows = self
            .rows_remaining
            .checked_sub(1)
            .ok_or(Error::OutputLimit)?;
        let remaining = self
            .bytes_remaining
            .checked_sub(bytes.len())
            .ok_or(Error::OutputLimit)?;
        self.rows_remaining = rows;
        self.bytes_remaining = remaining;
        self.rows_spent += 1;
        self.bytes_spent += bytes.len();
        writer.write_all(bytes)?;
        Ok(())
    }
}

pub(crate) fn operator(shape: [usize; 3]) -> Result<PeriodicStokes3, Error> {
    Ok(PeriodicStokes3::new(
        Grid3::new(
            shape,
            [std::f64::consts::TAU; 3],
            GridLimits {
                cells: MAX_CELLS,
                faces: 3 * MAX_CELLS,
            },
        )?,
        VISCOSITY,
    )?)
}

/// Analytic initial transverse face averages; no manufactured forcing or
/// exponential continuation is used by the autonomous experiment.
pub(crate) fn initial_velocity(grid: &Grid3) -> Result<Vec<f64>, Error> {
    let h = grid.spacing();
    let sinc = |x: f64| if x == 0.0 { 1.0 } else { x.sin() / x };
    let s = h.map(|h| sinc(h / 2.0));
    let s2y = sinc(h[1]);
    let n = grid.cells();
    let mut u = zeros(3 * n)?;
    for face in grid.faces() {
        let [x, y, z] = grid
            .face_center(face.tail(), face.axis())
            .expect("admitted face");
        u[face.axis().index() * n + face.tail()] = match face.axis() {
            navier::cartesian::Axis3::X => 2.0 * (2.0 * y).sin() * s2y * x.cos() * z.sin() * s[2],
            navier::cartesian::Axis3::Y => y.sin().powi(2) * x.sin() * s[0] * z.sin() * s[2],
            navier::cartesian::Axis3::Z => -(2.0 * y).sin() * s2y * x.sin() * s[0] * z.cos(),
        };
    }
    Ok(u)
}

pub(crate) fn policy(op: &PeriodicStokes3, energy: f64) -> MomentumTransport3Limits {
    MomentumTransport3Limits {
        linear: Stokes3Limits {
            workspace_values: 64 * op.grid().cells() + 16384,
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
        advection_energy_growth: 1e-10 * energy,
        advection_energy_loss: 0.05 * energy,
    }
}

pub(crate) fn advance<'s, 'a>(
    state: &'s mut StokesState3<'a>,
    ledger: &mut ledger::Ledger,
    limits: MomentumTransport3Limits,
    cumulative: ledger::Limits,
    dt: f64,
    resources: &mut Resources,
) -> Result<MomentumTransport3Outcome<'s, 'a>, Error> {
    let op = state.current().velocity().operator();
    let force = op.force(zeros(op.grid().face_count())?)?;
    let prepared = state.prepare_momentum_transport(force, dt, limits, &mut resources.numerical)?;
    let prospective = ledger.append(prepared.receipt(), cumulative)?;
    let outcome = prepared.commit();
    *ledger = prospective;
    Ok(outcome)
}

pub(crate) struct Experiment<'a> {
    pub(crate) state: StokesState3<'a>,
    pub(crate) ledger: ledger::Ledger,
    pub(crate) case: Case,
    pub(crate) limits: MomentumTransport3Limits,
    pub(crate) cumulative: ledger::Limits,
    initial: observation::Observation,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct Summary {
    pub(crate) case: Case,
    pub(crate) ledger: ledger::Ledger,
    pub(crate) observation: observation::Observation,
    pub(crate) seconds: f64,
    pub(crate) observation_operations: u64,
}

impl<'a> Experiment<'a> {
    pub(crate) fn new(
        op: &'a PeriodicStokes3,
        case: Case,
        resources: &mut Resources,
    ) -> Result<Self, Error> {
        case.validate()?;
        if op.grid().shape() != case.shape {
            return Err(Error::Case);
        }
        let state = op.state(initial_velocity(op.grid())?, zeros(op.grid().cells())?, 0.0)?;
        let initial = observation::measure(op, state.current().velocity(), resources)?;
        let ledger = ledger::Ledger::new(initial.energy)?;
        Ok(Self {
            state,
            ledger,
            case,
            limits: policy(op, initial.energy),
            cumulative: ledger::Limits::from_energy(initial.energy),
            initial,
        })
    }
    pub(crate) fn run(
        &mut self,
        resources: &mut Resources,
        writer: &mut impl Write,
    ) -> Result<Summary, Error> {
        if self.state.current().step() != 0 {
            return Err(Error::AlreadyRun);
        }
        let started = Instant::now();
        let observation_start = resources.observation_spent;
        let op = self.state.current().velocity().operator();
        write_observation(
            writer,
            resources,
            self.case,
            &self.ledger,
            self.initial,
            None,
        )?;
        let mut final_observation = self.initial;
        for step in 1..=self.case.steps {
            advance(
                &mut self.state,
                &mut self.ledger,
                self.limits,
                self.cumulative,
                self.case.timestep,
                resources,
            )?;
            if step % self.case.stride == 0 || step == self.case.steps {
                final_observation =
                    observation::measure(op, self.state.current().velocity(), resources)?;
                let rate_gap = finite(
                    self.ledger.last_work.viscous_dissipation / op.viscosity()
                        - 2.0 * final_observation.enstrophy
                        - final_observation.divergence_square,
                    "receipt Hodge gap",
                )?;
                let scale = final_observation
                    .gradient_square
                    .max(self.ledger.last_work.viscous_dissipation / op.viscosity());
                if rate_gap.abs() > 1e-10 * scale {
                    return Err(Error::ObservationHodge {
                        gap: rate_gap,
                        scale,
                    });
                }
                write_observation(
                    writer,
                    resources,
                    self.case,
                    &self.ledger,
                    final_observation,
                    Some(rate_gap),
                )?;
            }
        }
        Ok(Summary {
            case: self.case,
            ledger: self.ledger,
            observation: final_observation,
            seconds: started.elapsed().as_secs_f64(),
            observation_operations: resources.observation_spent - observation_start
                + op.grid().cells() as u64,
        })
    }
}

pub(crate) struct Row {
    bytes: [u8; MAX_CSV_ROW],
    len: usize,
}
impl Row {
    pub(crate) fn new() -> Self {
        Self {
            bytes: [0; MAX_CSV_ROW],
            len: 0,
        }
    }
    pub(crate) fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}
impl std::fmt::Write for Row {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        let end = self
            .len
            .checked_add(s.len())
            .filter(|end| *end <= MAX_CSV_ROW)
            .ok_or(std::fmt::Error)?;
        self.bytes[self.len..end].copy_from_slice(s.as_bytes());
        self.len = end;
        Ok(())
    }
}

pub(crate) fn write_header(
    writer: &mut impl Write,
    resources: &mut Resources,
) -> Result<(), Error> {
    resources.output(writer,b"case,nx,ny,nz,step,time_s,dt_s,nu_m2_s,stride,E0_m5_s2,E_m5_s2,E_over_E0,U_m5_s2,F_m5_s2,B_m5_s2,N_m5_s2,P_m5_s2,Q_m5_s2,S_m5_s2,Wr_m5_s2,Wp_m5_s2,Wf_m5_s2,correction_m5_s2,defect_m5_s2,abs_defect_m5_s2,abs_correction_m5_s2,closure_m5_s2,Z_m3_s2,divnorm_m3_s2,gradnorm_m3_s2,hodge_m3_s2,receipt_hodge_m3_s2,observer_E_m5_s2,observer_L_m5_s3,observer_divmax_s,cfl_max,momentum_max_m_s2,divergence_max_s,momentum_drift_m4_s,numerical_operations,workspace_slots\n")
}
fn write_observation(
    writer: &mut impl Write,
    resources: &mut Resources,
    case: Case,
    ledger: &ledger::Ledger,
    o: observation::Observation,
    rate_gap: Option<f64>,
) -> Result<(), Error> {
    let mut row = Row::new();
    write!(
        &mut row,
        "{},{},{},{},{},{:.17e},{:.17e},{:.17e},{}",
        case.label,
        case.shape[0],
        case.shape[1],
        case.shape[2],
        ledger.steps,
        ledger.time,
        case.timestep,
        VISCOSITY,
        case.stride
    )
    .map_err(|_| Error::OutputFormat)?;
    let t = ledger.totals;
    for x in [
        ledger.initial_energy,
        ledger.energy,
        ledger.energy / ledger.initial_energy,
        t.upwind,
        t.forward_euler,
        t.backward_euler,
        t.numerical,
        t.physical,
        t.divergence,
        t.predictor_residual,
        t.stokes_residual,
        t.pressure,
        t.external,
        t.correction,
        t.defect,
        t.absolute_defect,
        t.absolute_correction,
        t.closure,
        o.enstrophy,
        o.divergence_square,
        o.gradient_square,
        o.hodge_gap,
    ] {
        write!(&mut row, ",{x:.17e}").map_err(|_| Error::OutputFormat)?;
    }
    write!(&mut row, ",").map_err(|_| Error::OutputFormat)?;
    if let Some(gap) = rate_gap {
        write!(&mut row, "{gap:.17e}").map_err(|_| Error::OutputFormat)?;
    }
    for x in [
        o.energy,
        o.viscous_rate,
        o.maximum_divergence,
        ledger.maximum_cfl,
        ledger.maximum_momentum,
        ledger.maximum_divergence,
        ledger.maximum_drift,
    ] {
        write!(&mut row, ",{x:.17e}").map_err(|_| Error::OutputFormat)?;
    }
    writeln!(&mut row, ",{},{}", ledger.operations, ledger.peak_workspace)
        .map_err(|_| Error::OutputFormat)?;
    resources.output(writer, row.as_bytes())
}
