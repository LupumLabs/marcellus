//! Bounded observation and CSV presentation of the unchanged prescribed experiment.
use super::{CELLS, Schedule, WORK, advance_cell, experiment_operator};
use navier::free_surface::{
    phase::TurnCoordinate,
    response::{
        self, Budget, BulkReadout, DEFECT_WORK_BOUND, Operator, PointCandidateNormal, PointHeight,
        PointNormalStress, PointPressure, PointRestoring, PointSlope, PointSurfaceNormalStress,
        PointSurfaceShear, Radius, RateCell, Receipt, ResponseTube, SurfaceLoadReadout,
        TUBE_EXTEND_WORK, TubeRefusal, TubeStart, TubeWindow, VerticalOrder, WAVES,
    },
};
use std::{
    ffi::OsString,
    fmt,
    fs::OpenOptions,
    io::{self, BufWriter, Write},
    path::PathBuf,
};

pub(super) const HELP: &str = "prescribed_surface_response\n\
  No arguments: original 32-row normalized-area summary on stdout.\n\
  --detail surface|slab --output FILE [--traction step|ramp]: create one\n\
  new observation CSV; the traction defaults to step.\n\
  --help: show this help.\n\
Surface: 6144 rows; slab: 24576 rows. Both use 8x8 exact dyadic turns and\n\
theta=0,1/2,1 per receipt; slab depths r=0,1/4,1/2,1. Order6/6, three waves,\n\
Radau IIA, dt=1/32 s, rest at t=0, original traction shutoff at t=1/2 s,\n\
or with ramp the same traction raised over [0, 1/8] s and lowered over\n\
[1/2, 5/8] s, continuous at every join, which binds pressure and stress;\n\
vertical detail refined to order 8/8 at t=3/4 s with the same probes.\n\
The CSV has #metadata, one data header, and a final #complete marker.\n\
Readouts are numerical observations of a fixed linear water slab under\n\
prescribed exterior traction. Each value has a radius column and a tier:\n\
finite_model_theorem, certified_computation (continuum tube) or diagnostic;\n\
a value without a bound has the radius marker unbounded. Radii bound the\n\
continuum solution minus the exact reference, not binary64 readout rounding.";

const SIDE: usize = 8;
const THETAS: [f64; 3] = [0.0, 0.5, 1.0];
const SURFACE_DEPTHS: [f64; 1] = [1.0];
const SLAB_DEPTHS: [f64; 4] = [0.0, 0.25, 0.5, 1.0];
const FORMAT: &str = "navier_prescribed_surface_response";
const VERSION: usize = 2;
const SWITCH: usize = 24;
const DETAIL: [usize; 2] = [8, 8];
const TUBE_WORK: u64 = CELLS as u64 * (DEFECT_WORK_BOUND + TUBE_EXTEND_WORK);
const UNBOUNDED: &str = "unbounded";
/// A value column, in header order; each gains a radius and a tier column.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Column {
    Height,
    SlopeX,
    SlopeY,
    GraphNormalX,
    GraphNormalY,
    GraphNormalZ,
    VelocityX,
    VelocityY,
    VelocityZ,
    Pressure,
    NormalStress,
    ShearX,
    ShearY,
    NormalViscous,
    MomentumX,
    MomentumY,
    MomentumZ,
    Restoring,
    AppliedX,
    AppliedY,
    AppliedNormal,
    CandidateX,
    CandidateY,
    CandidateNormal,
    ResidualX,
    ResidualY,
    ResidualNormal,
    KinematicResidual,
}

impl Column {
    const ALL: [Self; 28] = [
        Self::Height,
        Self::SlopeX,
        Self::SlopeY,
        Self::GraphNormalX,
        Self::GraphNormalY,
        Self::GraphNormalZ,
        Self::VelocityX,
        Self::VelocityY,
        Self::VelocityZ,
        Self::Pressure,
        Self::NormalStress,
        Self::ShearX,
        Self::ShearY,
        Self::NormalViscous,
        Self::MomentumX,
        Self::MomentumY,
        Self::MomentumZ,
        Self::Restoring,
        Self::AppliedX,
        Self::AppliedY,
        Self::AppliedNormal,
        Self::CandidateX,
        Self::CandidateY,
        Self::CandidateNormal,
        Self::ResidualX,
        Self::ResidualY,
        Self::ResidualNormal,
        Self::KinematicResidual,
    ];

    const fn name(self) -> &'static str {
        match self {
            Self::Height => "height_m",
            Self::SlopeX => "slope_x",
            Self::SlopeY => "slope_y",
            Self::GraphNormalX => "graph_normal_x",
            Self::GraphNormalY => "graph_normal_y",
            Self::GraphNormalZ => "graph_normal_z",
            Self::VelocityX => "u_x_m_s",
            Self::VelocityY => "u_y_m_s",
            Self::VelocityZ => "u_z_m_s",
            Self::Pressure => "p_dynamic_Pa",
            Self::NormalStress => "T_zz_Pa",
            Self::ShearX => "T_xz_Pa",
            Self::ShearY => "T_yz_Pa",
            Self::NormalViscous => "normal_viscous_Pa",
            Self::MomentumX => "momentum_x_N_m3",
            Self::MomentumY => "momentum_y_N_m3",
            Self::MomentumZ => "momentum_z_N_m3",
            Self::Restoring => "surface_restoring_Pa",
            Self::AppliedX => "surface_applied_x_Pa",
            Self::AppliedY => "surface_applied_y_Pa",
            Self::AppliedNormal => "surface_applied_normal_Pa",
            Self::CandidateX => "surface_candidate_x_Pa",
            Self::CandidateY => "surface_candidate_y_Pa",
            Self::CandidateNormal => "surface_candidate_normal_Pa",
            Self::ResidualX => "surface_residual_x_Pa",
            Self::ResidualY => "surface_residual_y_Pa",
            Self::ResidualNormal => "surface_residual_normal_Pa",
            Self::KinematicResidual => "surface_kinematic_residual_m_s",
        }
    }

    /// Blank at interior depths.
    fn surface_only(self) -> bool {
        self as usize >= Self::Restoring as usize
    }
}

/// The value column names, in header order.
const VALUES: [&str; 28] = {
    let mut names = [""; 28];
    let mut i = 0;
    while i < names.len() {
        names[i] = Column::ALL[i].name();
        i += 1;
    }
    names
};

/// The columns one tube output bounds. A radius reaches only these, only on
/// the row of its window, and a surface output only on the surface row.
trait Output {
    const COLUMNS: &'static [Column];
    const SURFACE: bool;
}

impl Output for PointHeight {
    const COLUMNS: &'static [Column] = &[Column::Height];
    const SURFACE: bool = false;
}

impl Output for PointSlope {
    const COLUMNS: &'static [Column] = &[Column::SlopeX, Column::SlopeY];
    const SURFACE: bool = false;
}

impl Output for PointPressure {
    const COLUMNS: &'static [Column] = &[Column::Pressure];
    const SURFACE: bool = false;
}

impl Output for PointNormalStress {
    const COLUMNS: &'static [Column] = &[Column::NormalStress];
    const SURFACE: bool = false;
}

impl Output for PointSurfaceNormalStress {
    const COLUMNS: &'static [Column] = &[Column::NormalStress];
    const SURFACE: bool = true;
}

/// The candidate's tangential error is the shear stress error: the
/// continuum's surface shear is the applied one.
impl Output for PointSurfaceShear {
    const COLUMNS: &'static [Column] = &[
        Column::ShearX,
        Column::ShearY,
        Column::CandidateX,
        Column::CandidateY,
    ];
    const SURFACE: bool = true;
}

impl Output for PointRestoring {
    const COLUMNS: &'static [Column] = &[Column::Restoring];
    const SURFACE: bool = true;
}

impl Output for PointCandidateNormal {
    const COLUMNS: &'static [Column] = &[Column::CandidateNormal];
    const SURFACE: bool = true;
}

const HEADER: &str = concat!(
    "cell_index,start_bits_hex,duration_bits_hex,theta,r,z_m,x_turn_word,y_turn_word,time_s,",
    "height_m,slope_x,slope_y,graph_normal_x,graph_normal_y,graph_normal_z,",
    "u_x_m_s,u_y_m_s,u_z_m_s,p_dynamic_Pa,T_zz_Pa,T_xz_Pa,T_yz_Pa,normal_viscous_Pa,",
    "momentum_x_N_m3,momentum_y_N_m3,momentum_z_N_m3,",
    "surface_restoring_Pa,surface_applied_x_Pa,surface_applied_y_Pa,surface_applied_normal_Pa,",
    "surface_candidate_x_Pa,surface_candidate_y_Pa,surface_candidate_normal_Pa,",
    "surface_residual_x_Pa,surface_residual_y_Pa,surface_residual_normal_Pa,",
    "surface_kinematic_residual_m_s,",
    "poloidal_order,transverse_order,state_envelope_sqrt_J_m2,rate_envelope_sqrt_J_m2_per_s,",
    "height_m_radius,height_m_tier,slope_x_radius,slope_x_tier,slope_y_radius,slope_y_tier,",
    "graph_normal_x_radius,graph_normal_x_tier,graph_normal_y_radius,graph_normal_y_tier,",
    "graph_normal_z_radius,graph_normal_z_tier,",
    "u_x_m_s_radius,u_x_m_s_tier,u_y_m_s_radius,u_y_m_s_tier,u_z_m_s_radius,u_z_m_s_tier,",
    "p_dynamic_Pa_radius,p_dynamic_Pa_tier,T_zz_Pa_radius,T_zz_Pa_tier,",
    "T_xz_Pa_radius,T_xz_Pa_tier,T_yz_Pa_radius,T_yz_Pa_tier,",
    "normal_viscous_Pa_radius,normal_viscous_Pa_tier,",
    "momentum_x_N_m3_radius,momentum_x_N_m3_tier,momentum_y_N_m3_radius,momentum_y_N_m3_tier,",
    "momentum_z_N_m3_radius,momentum_z_N_m3_tier,",
    "surface_restoring_Pa_radius,surface_restoring_Pa_tier,",
    "surface_applied_x_Pa_radius,surface_applied_x_Pa_tier,",
    "surface_applied_y_Pa_radius,surface_applied_y_Pa_tier,",
    "surface_applied_normal_Pa_radius,surface_applied_normal_Pa_tier,",
    "surface_candidate_x_Pa_radius,surface_candidate_x_Pa_tier,",
    "surface_candidate_y_Pa_radius,surface_candidate_y_Pa_tier,",
    "surface_candidate_normal_Pa_radius,surface_candidate_normal_Pa_tier,",
    "surface_residual_x_Pa_radius,surface_residual_x_Pa_tier,",
    "surface_residual_y_Pa_radius,surface_residual_y_Pa_tier,",
    "surface_residual_normal_Pa_radius,surface_residual_normal_Pa_tier,",
    "surface_kinematic_residual_m_s_radius,surface_kinematic_residual_m_s_tier"
);

/// A presented value's bound: zero by the finite model's construction, an
/// exact tube radius rounded up to binary64, or none.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Bound {
    Theorem,
    Certified(f64),
    Unbounded,
}

impl Bound {
    fn write(self, writer: &mut impl Write) -> io::Result<()> {
        match self {
            Self::Theorem => write!(writer, ",0,finite_model_theorem"),
            // One step up keeps the 18-digit decimal above the exact radius.
            Self::Certified(radius) => {
                write!(writer, ",{:.17e},certified_computation", radius.next_up())
            }
            Self::Unbounded => write!(writer, ",{UNBOUNDED},diagnostic"),
        }
    }
}

/// One data row's place in the tube: its cell, instant and depth words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RowKey {
    cell: usize,
    theta: u64,
    depth: u64,
}

impl RowKey {
    fn surface(self) -> bool {
        f64::from_bits(self.depth) == 1.0
    }

    /// Whether a radius of this window holds on this row.
    fn holds(self, window: TubeWindow) -> bool {
        let Self { cell, theta, depth } = self;
        window == TubeWindow::Instant { cell, theta }
            || window == TubeWindow::Depth { cell, theta, depth }
    }
}

/// The tube's radii at one instant and depth of one receipt.
#[derive(Clone, Debug)]
struct RowBounds {
    order: [usize; 2],
    state: f64,
    rate: Option<f64>,
    /// Indexed by [`Column`].
    values: [Bound; VALUES.len()],
}

impl RowBounds {
    fn read(tube: &ResponseTube, cell: usize, theta: f64, depth: f64) -> Result<Self, TubeRefusal> {
        let row = RowKey {
            cell,
            theta: theta.to_bits(),
            depth: depth.to_bits(),
        };
        let record = tube.cells().get(cell).ok_or(TubeRefusal::Cell)?;
        let state = record.state().envelope();
        if state.window() != TubeWindow::Cell(cell) {
            return Err(TubeRefusal::Key);
        }
        let rate = match record.rate() {
            RateCell::Bounded(rate) if rate.envelope().window() == state.window() => {
                Some(rate.envelope().upper_f64())
            }
            RateCell::Bounded(_) => return Err(TubeRefusal::Key),
            RateCell::Unbounded(_) => None,
        };
        let mut bounds = Self {
            order: record.defect().order(),
            state: state.upper_f64(),
            rate,
            values: [Bound::Unbounded; VALUES.len()],
        };
        bounds.theorem(&[Column::AppliedX, Column::AppliedY, Column::AppliedNormal]);
        if depth == 0.0 {
            bounds.theorem(&[Column::VelocityX, Column::VelocityY, Column::VelocityZ]);
        }
        let point = tube.point_radii(cell, row.theta)?;
        bounds.place(row, point.height())?;
        bounds.place(row, point.slope())?;
        if row.surface() {
            bounds.place(row, point.restoring())?;
            bounds.place(row, point.candidate_normal())?;
            bounds.place(row, point.surface_normal_stress())?;
            bounds.place(row, point.surface_shear())?;
        }
        match tube.point_stress(cell, row.theta, row.depth) {
            Ok(stress) => {
                bounds.place(row, stress.pressure())?;
                bounds.place(row, stress.normal_stress())?;
            }
            Err(TubeRefusal::Rate(_)) => {}
            Err(refusal) => return Err(refusal),
        }
        Ok(bounds)
    }

    /// Zero by the finite model's construction.
    fn theorem(&mut self, columns: &[Column]) {
        for &column in columns {
            self.values[column as usize] = Bound::Theorem;
        }
    }

    /// Writes `radius` into its output's columns, keeping the smaller of two
    /// radii of one column; refuses another row's window, a surface output
    /// off the surface, or a theorem column.
    fn place<O: Output>(&mut self, row: RowKey, radius: &Radius<O>) -> Result<(), TubeRefusal> {
        if !row.holds(radius.window()) || (O::SURFACE && !row.surface()) {
            return Err(TubeRefusal::Key);
        }
        let upper = radius.upper_f64();
        for &column in O::COLUMNS {
            let slot = &mut self.values[column as usize];
            *slot = match *slot {
                Bound::Unbounded => Bound::Certified(upper),
                Bound::Certified(other) => Bound::Certified(other.min(upper)),
                Bound::Theorem => return Err(TubeRefusal::Key),
            };
        }
        Ok(())
    }

    fn write(&self, writer: &mut impl Write, depth: f64) -> io::Result<()> {
        write!(
            writer,
            ",{},{},{:.17e}",
            self.order[0],
            self.order[1],
            self.state.next_up()
        )?;
        match self.rate {
            Some(rate) => write!(writer, ",{:.17e}", rate.next_up())?,
            None => write!(writer, ",{UNBOUNDED}")?,
        }
        for column in Column::ALL {
            if column.surface_only() && depth < 1.0 {
                write!(writer, ",,")?;
            } else {
                self.values[column as usize].write(writer)?;
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum DetailLevel {
    Surface,
    Slab,
}

impl DetailLevel {
    fn name(self) -> &'static str {
        match self {
            Self::Surface => "surface",
            Self::Slab => "slab",
        }
    }

    fn depths(self) -> &'static [f64] {
        match self {
            Self::Surface => &SURFACE_DEPTHS,
            Self::Slab => &SLAB_DEPTHS,
        }
    }

    fn rows(self) -> usize {
        match self {
            Self::Surface => 6_144,
            Self::Slab => 24_576,
        }
    }
}

#[derive(Debug)]
pub(super) struct ExportPlan {
    detail: DetailLevel,
    schedule: Schedule,
    output: PathBuf,
}

#[derive(Debug)]
pub(super) enum Command {
    Summary,
    Help,
    Export(ExportPlan),
}

impl Command {
    pub(super) fn parse(arguments: &[OsString]) -> Result<Self, ExportError> {
        if arguments.is_empty() {
            return Ok(Self::Summary);
        }
        if arguments.len() == 1 && arguments[0] == "--help" {
            return Ok(Self::Help);
        }
        if arguments.len() != 4 && arguments.len() != 6 {
            return Err(ExportError::Arguments(
                "expected --detail surface|slab --output FILE [--traction step|ramp]",
            ));
        }
        let mut detail = None;
        let mut schedule = None;
        let mut output = None;
        for pair in arguments.as_chunks::<2>().0 {
            if pair[0] == "--detail" {
                if detail.is_some() {
                    return Err(ExportError::Arguments("duplicate --detail"));
                }
                detail = Some(if pair[1] == "surface" {
                    DetailLevel::Surface
                } else if pair[1] == "slab" {
                    DetailLevel::Slab
                } else {
                    return Err(ExportError::Arguments("detail must be surface or slab"));
                });
            } else if pair[0] == "--traction" {
                if schedule.is_some() {
                    return Err(ExportError::Arguments("duplicate --traction"));
                }
                schedule = Some(if pair[1] == "step" {
                    Schedule::Step
                } else if pair[1] == "ramp" {
                    Schedule::Ramp
                } else {
                    return Err(ExportError::Arguments("traction must be step or ramp"));
                });
            } else if pair[0] == "--output" {
                if output.is_some() {
                    return Err(ExportError::Arguments("duplicate --output"));
                }
                if pair[1].is_empty()
                    || pair[1]
                        .to_str()
                        .is_some_and(|value| value.starts_with("--"))
                {
                    return Err(ExportError::Arguments("--output requires a file path"));
                }
                output = Some(PathBuf::from(&pair[1]));
            } else {
                return Err(ExportError::Arguments(
                    "unsupported option or conflicting --help",
                ));
            }
        }
        Ok(Self::Export(ExportPlan {
            detail: detail.ok_or(ExportError::Arguments("missing --detail"))?,
            schedule: schedule.unwrap_or(Schedule::Step),
            output: output.ok_or(ExportError::Arguments("missing --output"))?,
        }))
    }
}

pub(super) enum ExportError {
    Arguments(&'static str),
    Open {
        path: PathBuf,
        source: io::Error,
    },
    Write {
        section: &'static str,
        source: io::Error,
    },
    Response {
        operation: &'static str,
        cell: Option<usize>,
        source: response::Error,
    },
    Readout {
        cell: usize,
        theta: f64,
        depth: f64,
        source: response::Error,
    },
    RowCount {
        expected: usize,
        actual: usize,
    },
    Tube {
        cell: usize,
        refusal: TubeRefusal,
    },
}

impl fmt::Display for ExportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Arguments(reason) => write!(f, "invalid arguments: {reason}; use --help"),
            Self::Open { path, source } => {
                write!(f, "cannot create new output {}: {source}", path.display())
            }
            Self::Write { section, source } => write!(
                f,
                "incomplete observation output while writing {section}: {source}"
            ),
            Self::Response {
                operation,
                cell,
                source,
            } => {
                write!(f, "observation experiment {operation}")?;
                if let Some(cell) = cell {
                    write!(f, " at cell {cell}")?;
                }
                write!(f, ": {source}")
            }
            Self::Readout {
                cell,
                theta,
                depth,
                source,
            } => write!(
                f,
                "observation readout at cell {cell}, theta={theta}, r={depth}: {source}"
            ),
            Self::RowCount { expected, actual } => write!(
                f,
                "incomplete observation output: expected {expected} rows, produced {actual}"
            ),
            Self::Tube { cell, refusal } => {
                write!(f, "continuum tube refused cell {cell}: {refusal:?}")
            }
        }
    }
}

impl fmt::Debug for ExportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl std::error::Error for ExportError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Open { source, .. } | Self::Write { source, .. } => Some(source),
            Self::Response { source, .. } | Self::Readout { source, .. } => Some(source),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Query {
    cell: usize,
    theta: f64,
    depth: f64,
    point: [TurnCoordinate; 2],
}

enum Observation {
    Interior(BulkReadout),
    Surface(SurfaceLoadReadout),
}

struct Row {
    query: Query,
    start_bits: u64,
    duration_bits: u64,
    time: f64,
    physical_depth: f64,
    observation: Observation,
}

impl Row {
    fn read(receipt: &Receipt<'_>, query: Query) -> Result<Self, ExportError> {
        let readout = if query.depth == 1.0 {
            receipt
                .surface_load_readout(query.theta, query.point)
                .map(Observation::Surface)
        } else {
            receipt
                .bulk_readout(query.theta, query.point, query.depth)
                .map(Observation::Interior)
        };
        let observation = readout.map_err(|source| ExportError::Readout {
            cell: query.cell,
            theta: query.theta,
            depth: query.depth,
            source,
        })?;
        Ok(Self {
            query,
            start_bits: receipt.start().to_bits(),
            duration_bits: receipt.duration().to_bits(),
            time: receipt.start() + query.theta * receipt.duration(),
            physical_depth: receipt.operator().parameters().values()[0] * (query.depth - 1.0),
            observation,
        })
    }

    fn bulk(&self) -> &BulkReadout {
        match &self.observation {
            Observation::Interior(bulk) => bulk,
            Observation::Surface(surface) => &surface.bulk,
        }
    }

    fn write(&self, writer: &mut impl Write, bounds: &RowBounds) -> io::Result<()> {
        let bulk = self.bulk();
        let spatial = bulk.spatial;
        write!(
            writer,
            "{},0x{:016x},0x{:016x},{:.17e},{:.17e},{:.17e},{},{},{:.17e}",
            self.query.cell,
            self.start_bits,
            self.duration_bits,
            self.query.theta,
            self.query.depth,
            self.physical_depth,
            self.query.point[0].word(),
            self.query.point[1].word(),
            self.time
        )?;
        for value in [
            spatial.height,
            spatial.gradient[0],
            spatial.gradient[1],
            spatial.graph_normal[0],
            spatial.graph_normal[1],
            spatial.graph_normal[2],
            spatial.velocity[0],
            spatial.velocity[1],
            spatial.velocity[2],
            bulk.dynamic_pressure,
            bulk.normal_traction,
            spatial.tangential_viscous_stress[0],
            spatial.tangential_viscous_stress[1],
            spatial.normal_viscous_stress,
            bulk.momentum_residual[0],
            bulk.momentum_residual[1],
            bulk.momentum_residual[2],
        ] {
            write!(writer, ",{value:.17e}")?;
        }
        match &self.observation {
            Observation::Surface(surface) => {
                for value in [
                    surface.restoring_normal_traction,
                    surface.applied_traction[0],
                    surface.applied_traction[1],
                    surface.applied_traction[2],
                    surface.exterior_traction_candidate[0],
                    surface.exterior_traction_candidate[1],
                    surface.exterior_traction_candidate[2],
                    surface.traction_residual[0],
                    surface.traction_residual[1],
                    surface.traction_residual[2],
                    surface.kinematic_residual,
                ] {
                    write!(writer, ",{value:.17e}")?;
                }
            }
            Observation::Interior(_) => {
                for _ in 0..11 {
                    write!(writer, ",")?;
                }
            }
        }
        bounds.write(writer, self.query.depth)?;
        writeln!(writer)
    }
}

fn write_metadata(
    writer: &mut impl Write,
    detail: DetailLevel,
    schedule: Schedule,
    operator: &Operator,
    time: f64,
) -> io::Result<()> {
    writeln!(writer, "#format,{FORMAT},{VERSION}")?;
    writeln!(
        writer,
        "#completion_contract,incomplete_without_final_complete_marker"
    )?;
    writeln!(
        writer,
        "#model,fixed_linear_reference_slab,prescribed_exterior_traction"
    )?;
    writeln!(
        writer,
        "#scope,uncertified_numerical_observations,no_continuum_or_optical_certificate"
    )?;
    writeln!(
        writer,
        "#pressure,hydrostatic_subtracted,three_nonzero_modes_only,no_absolute_level"
    )?;
    writeln!(
        writer,
        "#stress,upward_reference_plane_components,not_full_stress_tensor"
    )?;
    writeln!(
        writer,
        "#phase,sqrt2_cos_sqrt2_sin,physical_period_2pi_over_k0,turn_word_denominator_2pow64"
    )?;
    writeln!(
        writer,
        "#coordinates,r_equals_z_plus_h_over_h,z_m_is_reference_depth,time_s_is_rounded_readout"
    )?;
    writeln!(
        writer,
        "#geometry,bulk_samples_at_reference_depth,eta_and_graph_normal_are_separate_surface_observations"
    )?;
    writeln!(
        writer,
        "#initial,rest,time_bits_hex,0x{:016x}",
        time.to_bits()
    )?;
    for ((name, unit), bits) in [
        ("h", "m"),
        ("rho", "kg_m3"),
        ("mu", "Pa_s"),
        ("g", "m_s2"),
        ("gamma", "N_m"),
        ("k0", "inv_m"),
    ]
    .into_iter()
    .zip(operator.parameters().bits())
    {
        writeln!(writer, "#parameter,{name},{unit},0x{bits:016x}")?;
    }
    writeln!(
        writer,
        "#solver,RadauIIA,poloidal_order,{},transverse_order,{},cells,{CELLS},solver_work_credits,{WORK}",
        operator.order().poloidal(),
        operator.order().transverse()
    )?;
    writeln!(
        writer,
        "#detail_switch,cell,{SWITCH},poloidal_order,{},transverse_order,{},probes_and_units_unchanged",
        DETAIL[0], DETAIL[1]
    )?;
    writeln!(
        writer,
        "#traction,{},affine_per_cell,scene_data_not_model_physics",
        match schedule {
            Schedule::Step => "step,on_at_0_s,off_at_0.5_s,load_words_jump",
            Schedule::Ramp =>
                "ramp,smoothstep_join_values,up_0_to_0.125_s,down_0.5_to_0.625_s,continuous_at_joins",
        }
    )?;
    writeln!(
        writer,
        "#tube,continuum_linear_slab,written_derivation,start,rest,work_credits,{TUBE_WORK}"
    )?;
    writeln!(
        writer,
        "#bounds,radius_bounds_continuum_minus_exact_reference_at_the_point,binary64_readout_rounding_separate"
    )?;
    writeln!(
        writer,
        "#bound_tiers,finite_model_theorem|certified_computation|diagnostic,unbounded_marker,{UNBOUNDED}"
    )?;
    writeln!(
        writer,
        "#bound_scope,pressure_and_interior_stress_need_a_bounded_rate_channel,traction_steps_unbound_it"
    )?;
    writeln!(
        writer,
        "#sampling,{},turns_per_axis,{SIDE},theta,0|0.5|1,maximum_data_rows,{}",
        detail.name(),
        detail.rows()
    )?;
    writeln!(
        writer,
        "#depths,r,{}",
        if detail == DetailLevel::Surface {
            "1"
        } else {
            "0|0.25|0.5|1"
        }
    )?;
    writeln!(
        writer,
        "#sampling_scope,observation_density_is_separate_from_polynomial_order_bandwidth_and_timestep"
    )?;
    writeln!(writer, "#joins,receipt_sides_retained,pressure_may_jump")?;
    writeln!(writer, "#surface_fields,blank_at_interior_depths")?;
    writeln!(
        writer,
        "#summary_energy_and_work,normalized_patch_area,J_m2,work_is_per_cell_stage_account"
    )?;
    writeln!(writer, "#wave_fields,mode,nx,ny")?;
    for (mode, wave) in WAVES.into_iter().enumerate() {
        writeln!(writer, "#wave,{mode},{},{}", wave[0], wave[1])?;
    }
    writeln!(
        writer,
        "#receipt_fields,cell_index,start_bits_hex,duration_bits_hex"
    )?;
    writeln!(
        writer,
        "#load_fields,cell_index,endpoint,mode,normal_cos_bits,normal_sin_bits,shear_x_cos_bits,shear_x_sin_bits,shear_y_cos_bits,shear_y_sin_bits"
    )
}

fn write_receipt(writer: &mut impl Write, receipt: &Receipt<'_>, cell: usize) -> io::Result<()> {
    writeln!(
        writer,
        "#receipt,{cell},0x{:016x},0x{:016x}",
        receipt.start().to_bits(),
        receipt.duration().to_bits()
    )?;
    for (endpoint, loads) in [("start", receipt.start_load()), ("end", receipt.end_load())] {
        for (mode, load) in loads.iter().enumerate() {
            writeln!(
                writer,
                "#load,{cell},{endpoint},{mode},0x{:016x},0x{:016x},0x{:016x},0x{:016x},0x{:016x},0x{:016x}",
                load.normal[0].to_bits(),
                load.normal[1].to_bits(),
                load.shear[0][0].to_bits(),
                load.shear[0][1].to_bits(),
                load.shear[1][0].to_bits(),
                load.shear[1][1].to_bits()
            )?;
        }
    }
    Ok(())
}

fn write_samples(
    writer: &mut impl Write,
    receipt: &Receipt<'_>,
    cell: usize,
    detail: DetailLevel,
    tube: &ResponseTube,
) -> Result<usize, ExportError> {
    let mut count = 0;
    for theta in THETAS {
        for &depth in detail.depths() {
            let bounds = RowBounds::read(tube, cell, theta, depth)
                .map_err(|refusal| ExportError::Tube { cell, refusal })?;
            for x in 0..SIDE {
                for y in 0..SIDE {
                    let query = Query {
                        cell,
                        theta,
                        depth,
                        point: [
                            TurnCoordinate::from_word((x as u64) << 61),
                            TurnCoordinate::from_word((y as u64) << 61),
                        ],
                    };
                    Row::read(receipt, query)?
                        .write(writer, &bounds)
                        .map_err(|source| ExportError::Write {
                            section: "observation data row",
                            source,
                        })?;
                    count += 1;
                }
            }
        }
    }
    Ok(count)
}

fn advance<'o>(
    state: &mut response::State<'o>,
    cell: usize,
    schedule: Schedule,
    budget: &mut Budget,
) -> Result<Receipt<'o>, ExportError> {
    advance_cell(state, cell, schedule, budget).map_err(|source| ExportError::Response {
        operation: "advance",
        cell: Some(cell),
        source,
    })
}

/// Extends the tube with the receipt, then writes its inputs and samples.
fn record(
    writer: &mut impl Write,
    tube: &mut ResponseTube,
    budget: &mut Budget,
    receipt: &Receipt<'_>,
    cell: usize,
    detail: DetailLevel,
) -> Result<usize, ExportError> {
    let defect = receipt
        .continuum_defect(budget)
        .map_err(|refusal| ExportError::Tube {
            cell,
            refusal: TubeRefusal::Defect(refusal),
        })?;
    tube.extend(defect, budget)
        .map_err(|refusal| ExportError::Tube { cell, refusal })?;
    write_receipt(writer, receipt, cell).map_err(|source| ExportError::Write {
        section: "original receipt inputs",
        source,
    })?;
    write_samples(writer, receipt, cell, detail, tube)
}

#[derive(Debug)]
struct ExportStats {
    rows: usize,
    cells: usize,
    budget_remaining: u64,
    #[cfg_attr(not(test), allow(dead_code))] // Read by the tests only.
    tube: ResponseTube,
}

// The final writer is unbuffered in production (File). Buffer only the body
// here, flush it before completion, then send the marker directly to that writer.
// There is no later fallible flush that could return an error after a full marker.
fn export_with_writer(
    writer: &mut impl Write,
    detail: DetailLevel,
    schedule: Schedule,
) -> Result<ExportStats, ExportError> {
    let operator = experiment_operator().map_err(|source| ExportError::Response {
        operation: "setup",
        cell: None,
        source,
    })?;
    let mut state = operator.rest(0.0).map_err(|source| ExportError::Response {
        operation: "initialization",
        cell: None,
        source,
    })?;
    let mut budget = Budget::new(WORK);
    let mut buffered = BufWriter::new(writer);
    write_metadata(&mut buffered, detail, schedule, &operator, state.time())
        .and_then(|()| writeln!(buffered, "{HEADER}"))
        .map_err(|source| ExportError::Write {
            section: "metadata and data header",
            source,
        })?;
    let refined = VerticalOrder::new(DETAIL[0], DETAIL[1])
        .and_then(|order| Operator::new(operator.parameters(), order))
        .map_err(|source| ExportError::Response {
            operation: "detail setup",
            cell: None,
            source,
        })?;
    let mut tube = ResponseTube::new(TubeStart::Rest)
        .map_err(|refusal| ExportError::Tube { cell: 0, refusal })?;
    let mut tube_budget = Budget::new(TUBE_WORK);
    let mut rows = 0;
    let mut last = None;
    for cell in 0..SWITCH {
        let receipt = advance(&mut state, cell, schedule, &mut budget)?;
        rows += record(
            &mut buffered,
            &mut tube,
            &mut tube_budget,
            &receipt,
            cell,
            detail,
        )?;
        last = Some(receipt);
    }
    let last = last.ok_or(ExportError::RowCount {
        expected: detail.rows(),
        actual: rows,
    })?;
    // The switch keeps the committed endpoint, time and probes; only the
    // vertical family changes, so the tube continues across it.
    let (mut state, _transfer) =
        state
            .transfer(&refined, &last)
            .map_err(|refusal| ExportError::Response {
                operation: "detail switch",
                cell: Some(SWITCH),
                source: refusal.error().clone(),
            })?;
    for cell in SWITCH..CELLS {
        let receipt = advance(&mut state, cell, schedule, &mut budget)?;
        rows += record(
            &mut buffered,
            &mut tube,
            &mut tube_budget,
            &receipt,
            cell,
            detail,
        )?;
    }
    if rows != detail.rows() {
        return Err(ExportError::RowCount {
            expected: detail.rows(),
            actual: rows,
        });
    }
    let stats = ExportStats {
        rows,
        cells: CELLS,
        budget_remaining: budget.remaining(),
        tube,
    };
    buffered.flush().map_err(|source| ExportError::Write {
        section: "body flush before completion",
        source,
    })?;
    writeln!(
        buffered.get_mut(),
        "#complete,{FORMAT},{VERSION},data_rows,{},receipts,{},solver_work_remaining,{}",
        stats.rows,
        stats.cells,
        stats.budget_remaining
    )
    .map_err(|source| ExportError::Write {
        section: "final completion marker",
        source,
    })?;
    Ok(stats)
}

pub(super) fn export_file(plan: &ExportPlan) -> Result<(), ExportError> {
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&plan.output)
        .map_err(|source| ExportError::Open {
            path: plan.output.clone(),
            source,
        })?;
    export_with_writer(&mut file, plan.detail, plan.schedule)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use navier::free_surface::response::{
        Limits, MODES, Method, Parameters, Traction, VerticalOrder,
    };
    use std::sync::LazyLock;

    // Each successful fixture starts from rest and writes to a fresh buffer.
    static STEP_SURFACE_EXPORT: LazyLock<(ExportStats, String)> =
        LazyLock::new(|| step_export(DetailLevel::Surface));
    static STEP_SLAB_EXPORT: LazyLock<(ExportStats, String)> =
        LazyLock::new(|| step_export(DetailLevel::Slab));

    fn step_export(detail: DetailLevel) -> (ExportStats, String) {
        let mut bytes = Vec::new();
        let stats = export_with_writer(&mut bytes, detail, Schedule::Step).unwrap();
        (stats, String::from_utf8(bytes).unwrap())
    }

    fn arguments(values: &[&str]) -> Vec<OsString> {
        values.iter().map(OsString::from).collect()
    }

    fn data_lines(text: &str) -> impl Iterator<Item = &str> {
        text.lines()
            .filter(|line| !line.starts_with('#') && *line != HEADER)
    }

    fn number(row: &str, name: &str) -> f64 {
        let index = HEADER.split(',').position(|field| field == name).unwrap();
        row.split(',').nth(index).unwrap().parse().unwrap()
    }

    fn completion(text: &str) -> Option<Vec<&str>> {
        if !text.ends_with('\n') {
            return None;
        }
        let fields: Vec<_> = text.lines().last()?.split(',').collect();
        (fields.len() == 9 && fields[..4] == ["#complete", FORMAT, "2", "data_rows"])
            .then_some(fields)
    }

    fn one_cell(receipt: &Receipt<'_>) -> ResponseTube {
        let mut budget = Budget::new(TUBE_WORK);
        let mut tube = ResponseTube::new(TubeStart::Rest).unwrap();
        let defect = receipt.continuum_defect(&mut budget).unwrap();
        tube.extend(defect, &mut budget).unwrap();
        tube
    }

    fn field<'a>(row: &'a str, name: &str) -> &'a str {
        let index = HEADER.split(',').position(|field| field == name).unwrap();
        row.split(',').nth(index).unwrap()
    }

    fn word(value: &str) -> u64 {
        u64::from_str_radix(value.strip_prefix("0x").unwrap(), 16).unwrap()
    }

    #[test]
    fn option_admission_is_bounded_and_rejects_missing_duplicate_and_conflicting_options() {
        assert!(matches!(Command::parse(&[]), Ok(Command::Summary)));
        assert!(matches!(
            Command::parse(&arguments(&["--help"])),
            Ok(Command::Help)
        ));
        for (values, schedule) in [
            (
                vec!["--detail", "surface", "--output", "new.csv"],
                Schedule::Step,
            ),
            (
                vec!["--output", "new.csv", "--detail", "slab"],
                Schedule::Step,
            ),
            (
                vec![
                    "--traction",
                    "ramp",
                    "--detail",
                    "slab",
                    "--output",
                    "new.csv",
                ],
                Schedule::Ramp,
            ),
            (
                vec![
                    "--detail",
                    "slab",
                    "--output",
                    "new.csv",
                    "--traction",
                    "step",
                ],
                Schedule::Step,
            ),
        ] {
            match Command::parse(&arguments(&values)) {
                Ok(Command::Export(plan)) => assert_eq!(plan.schedule, schedule),
                _ => panic!("{values:?}"),
            }
        }
        for values in [
            vec!["surface"],
            vec!["--detail", "surface"],
            vec!["--output", "new.csv"],
            vec!["--detail", "fine", "--output", "new.csv"],
            vec!["--detail", "surface", "--detail", "slab"],
            vec!["--output", "one.csv", "--output", "two.csv"],
            vec!["--help", "surface", "--output", "new.csv"],
            vec!["--detail", "surface", "--output", "--help"],
            vec!["--detail", "surface", "--output", ""],
            vec!["--detail", "surface", "--output", "new.csv", "extra"],
            vec![
                "--detail",
                "surface",
                "--output",
                "new.csv",
                "--traction",
                "smooth",
            ],
            vec![
                "--traction",
                "ramp",
                "--traction",
                "step",
                "--output",
                "new.csv",
            ],
            vec!["--detail", "surface", "--output", "new.csv", "--traction"],
        ] {
            assert!(matches!(
                Command::parse(&arguments(&values)),
                Err(ExportError::Arguments(_))
            ));
        }
    }

    #[test]
    fn full_exports_preserve_row_bounds_original_input_words_budget_and_shared_rows() {
        let (surface, surface_text) = &*STEP_SURFACE_EXPORT;
        let (slab, slab_text) = &*STEP_SLAB_EXPORT;
        assert_eq!(surface.rows, 6_144);
        assert_eq!(slab.rows, 24_576);
        assert_eq!(surface.cells, 32);
        assert_eq!(surface.budget_remaining, slab.budget_remaining);
        assert_eq!(data_lines(surface_text).count(), surface.rows);
        assert_eq!(data_lines(slab_text).count(), slab.rows);
        assert_eq!(
            surface_text.lines().filter(|line| *line == HEADER).count(),
            1
        );
        assert_eq!(slab_text.lines().filter(|line| *line == HEADER).count(), 1);
        for (text, count) in [(surface_text, surface.rows), (slab_text, slab.rows)] {
            let marker = completion(text).unwrap();
            assert_eq!(marker[4].parse::<usize>().unwrap(), count);
            assert_eq!(marker[6], "32");
            assert_eq!(
                text.lines()
                    .filter(|line| line.starts_with("#receipt,"))
                    .count(),
                32
            );
            assert_eq!(
                text.lines()
                    .filter(|line| line.starts_with("#load,"))
                    .count(),
                192
            );
            for row in data_lines(text) {
                let fields: Vec<_> = row.split(',').collect();
                assert_eq!(fields.len(), HEADER.split(',').count());
                for field in &fields[3..6] {
                    assert!(field.parse::<f64>().unwrap().is_finite());
                }
                for field in &fields[8..26] {
                    assert!(field.parse::<f64>().unwrap().is_finite());
                }
                if fields[4].parse::<f64>().unwrap() < 1.0 {
                    assert!(fields[26..37].iter().all(|value| value.is_empty()));
                } else {
                    assert!(
                        fields[26..37]
                            .iter()
                            .all(|value| value.parse::<f64>().unwrap().is_finite())
                    );
                }
            }
        }
        let mut shared_surface = data_lines(surface_text);
        for row in data_lines(slab_text).filter(|row| number(row, "r") == 1.0) {
            assert_eq!(shared_surface.next(), Some(row));
        }
        assert!(shared_surface.next().is_none());
        let parameter_words: Vec<_> = surface_text
            .lines()
            .filter(|line| line.starts_with("#parameter,"))
            .map(|line| word(line.split(',').nth(3).unwrap()))
            .collect();
        assert_eq!(
            parameter_words,
            [1.0_f64, 1.0, 0.1, 1.0, 0.2, 0.7].map(f64::to_bits)
        );
        assert!(surface_text.contains("#initial,rest,time_bits_hex,0x0000000000000000\n"));
        for line in surface_text
            .lines()
            .filter(|line| line.starts_with("#receipt,"))
        {
            let fields: Vec<_> = line.split(',').collect();
            let cell: usize = fields[1].parse().unwrap();
            assert_eq!(word(fields[2]), (cell as f64 / 32.0).to_bits());
            assert_eq!(word(fields[3]), (1.0_f64 / 32.0).to_bits());
        }
        for line in surface_text
            .lines()
            .filter(|line| line.starts_with("#load,"))
        {
            let fields: Vec<_> = line.split(',').collect();
            let cell: usize = fields[1].parse().unwrap();
            assert!(matches!(fields[2], "start" | "end"));
            let mode: usize = fields[3].parse().unwrap();
            let expected = match (cell < 16, mode) {
                (true, 0) => [0.01_f64, 0.02, 0.002, -0.001, 0.0, 0.0],
                (true, 2) => [0.0_f64, 0.0, -0.002, 0.0, 0.001, 0.0],
                _ => [0.0; 6],
            };
            assert_eq!(
                fields[4..]
                    .iter()
                    .map(|field| word(field))
                    .collect::<Vec<_>>(),
                expected.map(f64::to_bits)
            );
        }
        let join = |cell: usize, theta: f64| {
            data_lines(surface_text)
                .find(|row| {
                    let fields: Vec<_> = row.split(',').collect();
                    fields[0].parse::<usize>().unwrap() == cell
                        && fields[3].parse::<f64>().unwrap() == theta
                        && fields[6] == "0"
                        && fields[7] == "0"
                })
                .unwrap()
        };
        let left = join(15, 1.0);
        let right = join(16, 0.0);
        assert_eq!(number(left, "time_s"), 0.5);
        assert_eq!(number(right, "time_s"), 0.5);
        for field in ["height_m", "u_x_m_s", "u_y_m_s", "u_z_m_s"] {
            assert_eq!(number(left, field), number(right, field));
        }
        assert_ne!(number(left, "p_dynamic_Pa"), number(right, "p_dynamic_Pa"));
        assert!(number(left, "surface_applied_normal_Pa") > 0.0);
        assert_eq!(number(right, "surface_applied_normal_Pa"), 0.0);
        for row in data_lines(slab_text).filter(|row| number(row, "r") == 0.0) {
            for field in ["u_x_m_s", "u_y_m_s", "u_z_m_s"] {
                assert_eq!(number(row, field), 0.0);
            }
        }
    }

    #[test]
    fn parsed_field_mapping_preserves_units_signs_and_reference_plane_identities() {
        let operator = Operator::new(
            Parameters::new([2.0, 3.0, 0.125, 1.25, 0.5, 0.5]).unwrap(),
            VerticalOrder::new(6, 6).unwrap(),
        )
        .unwrap();
        let mut state = operator.rest(0.0).unwrap();
        let mut budget = Budget::new(WORK);
        let receipt = advance_cell(&mut state, 0, Schedule::Step, &mut budget).unwrap();
        let tube = one_cell(&receipt);
        let values = *state.values();
        let work = budget.remaining();
        let point = [
            TurnCoordinate::from_word(1 << 61),
            TurnCoordinate::from_word(3 << 61),
        ];
        for depth in [0.25, 1.0] {
            let row = Row::read(
                &receipt,
                Query {
                    cell: 0,
                    theta: 0.5,
                    depth,
                    point,
                },
            )
            .unwrap();
            let mut bytes = Vec::new();
            row.write(&mut bytes, &RowBounds::read(&tube, 0, 0.5, depth).unwrap())
                .unwrap();
            let line = String::from_utf8(bytes).unwrap();
            let line = line.trim_end();
            let read = receipt.bulk_readout(0.5, point, depth).unwrap();
            for (name, expected) in [
                ("height_m", read.spatial.height),
                ("slope_x", read.spatial.gradient[0]),
                ("slope_y", read.spatial.gradient[1]),
                ("graph_normal_x", read.spatial.graph_normal[0]),
                ("graph_normal_y", read.spatial.graph_normal[1]),
                ("graph_normal_z", read.spatial.graph_normal[2]),
                ("u_x_m_s", read.spatial.velocity[0]),
                ("u_y_m_s", read.spatial.velocity[1]),
                ("u_z_m_s", read.spatial.velocity[2]),
                ("p_dynamic_Pa", read.dynamic_pressure),
                ("T_zz_Pa", read.normal_traction),
                ("T_xz_Pa", read.spatial.tangential_viscous_stress[0]),
                ("T_yz_Pa", read.spatial.tangential_viscous_stress[1]),
                ("normal_viscous_Pa", read.spatial.normal_viscous_stress),
                ("momentum_x_N_m3", read.momentum_residual[0]),
                ("momentum_y_N_m3", read.momentum_residual[1]),
                ("momentum_z_N_m3", read.momentum_residual[2]),
            ] {
                assert_eq!(number(line, name), expected, "{name}");
            }
            assert_eq!(number(line, "z_m"), if depth == 0.25 { -1.5 } else { 0.0 });
            let stress_identity = number(line, "T_zz_Pa") + number(line, "p_dynamic_Pa")
                - number(line, "normal_viscous_Pa");
            assert!(stress_identity.abs() < 1e-14);
            if depth == 1.0 {
                let surface = receipt.surface_load_readout(0.5, point).unwrap();
                for (name, expected) in [
                    ("surface_restoring_Pa", surface.restoring_normal_traction),
                    ("surface_applied_x_Pa", surface.applied_traction[0]),
                    ("surface_applied_y_Pa", surface.applied_traction[1]),
                    ("surface_applied_normal_Pa", surface.applied_traction[2]),
                    (
                        "surface_candidate_x_Pa",
                        surface.exterior_traction_candidate[0],
                    ),
                    (
                        "surface_candidate_y_Pa",
                        surface.exterior_traction_candidate[1],
                    ),
                    (
                        "surface_candidate_normal_Pa",
                        surface.exterior_traction_candidate[2],
                    ),
                    ("surface_residual_x_Pa", surface.traction_residual[0]),
                    ("surface_residual_y_Pa", surface.traction_residual[1]),
                    ("surface_residual_normal_Pa", surface.traction_residual[2]),
                    ("surface_kinematic_residual_m_s", surface.kinematic_residual),
                ] {
                    assert_eq!(number(line, name), expected, "{name}");
                }
            }
        }
        write_samples(&mut Vec::new(), &receipt, 0, DetailLevel::Surface, &tube).unwrap();
        write_samples(&mut Vec::new(), &receipt, 0, DetailLevel::Slab, &tube).unwrap();
        assert_eq!(*state.values(), values);
        assert_eq!(budget.remaining(), work);
    }

    #[test]
    fn zero_and_transverse_export_controls_keep_the_surface_null() {
        let operator = experiment_operator().unwrap();
        for transverse in [false, true] {
            let mut loads = [Traction::ZERO; MODES];
            if transverse {
                loads[2].shear = [[-0.002, 0.0], [0.001, 0.0]];
            }
            let mut state = operator.rest(0.0).unwrap();
            let cell = operator
                .traction_cell(0.0, 1.0 / 32.0, loads, loads)
                .unwrap();
            let receipt = state
                .prepare(
                    &cell,
                    Method::RadauIIA,
                    Limits::default(),
                    &mut Budget::new(WORK),
                )
                .unwrap()
                .commit();
            let row = Row::read(
                &receipt,
                Query {
                    cell: 0,
                    theta: 0.5,
                    depth: 1.0,
                    point: [TurnCoordinate::from_word(0); 2],
                },
            )
            .unwrap();
            let tube = one_cell(&receipt);
            let mut bytes = Vec::new();
            row.write(&mut bytes, &RowBounds::read(&tube, 0, 0.5, 1.0).unwrap())
                .unwrap();
            let text = String::from_utf8(bytes).unwrap();
            let text = text.trim_end();
            for field in [
                "height_m",
                "slope_x",
                "slope_y",
                "u_z_m_s",
                "p_dynamic_Pa",
                "T_zz_Pa",
                "surface_restoring_Pa",
            ] {
                assert_eq!(number(text, field), 0.0);
            }
            if transverse {
                assert!(number(text, "u_x_m_s").abs() > 1e-8);
            } else {
                for field in [
                    "u_x_m_s",
                    "u_y_m_s",
                    "T_xz_Pa",
                    "T_yz_Pa",
                    "momentum_x_N_m3",
                    "momentum_y_N_m3",
                    "momentum_z_N_m3",
                ] {
                    assert_eq!(number(text, field), 0.0);
                }
            }
        }
    }

    #[test]
    fn radii_reach_only_their_own_columns_and_row() {
        // The bounds are indexed by discriminant, in header order.
        for (index, column) in Column::ALL.into_iter().enumerate() {
            assert_eq!(column as usize, index);
            assert_eq!(column.surface_only(), index >= 17, "{column:?}");
        }
        let operator = experiment_operator().unwrap();
        let mut state = operator.rest(0.0).unwrap();
        let receipt = advance_cell(&mut state, 0, Schedule::Ramp, &mut Budget::new(WORK)).unwrap();
        let tube = one_cell(&receipt);
        let mut bounds = RowBounds::read(&tube, 0, 0.5, 1.0).unwrap();
        let surface = RowKey {
            cell: 0,
            theta: 0.5_f64.to_bits(),
            depth: 1.0_f64.to_bits(),
        };
        let interior = RowKey {
            depth: 0.5_f64.to_bits(),
            ..surface
        };
        let now = tube.point_radii(0, surface.theta).unwrap();
        let later = tube.point_radii(0, 1.0_f64.to_bits()).unwrap();
        let deeper = tube.point_stress(0, surface.theta, interior.depth).unwrap();
        // Another instant, another depth, a surface output off the surface.
        assert_eq!(bounds.place(surface, later.height()), Err(TubeRefusal::Key));
        assert_eq!(
            bounds.place(surface, deeper.pressure()),
            Err(TubeRefusal::Key)
        );
        assert_eq!(
            bounds.place(interior, now.restoring()),
            Err(TubeRefusal::Key)
        );
        assert_eq!(bounds.place(surface, now.height()), Ok(()));
        // A theorem column takes no radius.
        bounds.theorem(&[Column::Height]);
        assert_eq!(bounds.place(surface, now.height()), Err(TubeRefusal::Key));
    }

    #[test]
    fn existing_output_is_never_overwritten() {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "navier-observation-existing-{}-{nonce}.csv",
            std::process::id()
        ));
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .unwrap();
        file.write_all(b"keep this original file\n").unwrap();
        drop(file);
        let error = export_file(&ExportPlan {
            detail: DetailLevel::Surface,
            schedule: Schedule::Step,
            output: path.clone(),
        })
        .unwrap_err();
        assert!(
            matches!(error, ExportError::Open { source, .. } if source.kind() == io::ErrorKind::AlreadyExists)
        );
        assert_eq!(std::fs::read(&path).unwrap(), b"keep this original file\n");
        std::fs::remove_file(path).unwrap();
    }

    struct FailingWriter {
        bytes: Vec<u8>,
        limit: usize,
        fail_flush: bool,
    }

    impl Write for FailingWriter {
        fn write(&mut self, input: &[u8]) -> io::Result<usize> {
            if self.bytes.len() >= self.limit {
                return Err(io::Error::other("injected write failure"));
            }
            let count = input.len().min(self.limit - self.bytes.len());
            self.bytes.extend_from_slice(&input[..count]);
            Ok(count)
        }

        fn flush(&mut self) -> io::Result<()> {
            if self.fail_flush {
                Err(io::Error::other("injected flush failure"))
            } else {
                Ok(())
            }
        }
    }

    #[test]
    fn write_and_flush_failures_leave_no_complete_record() {
        let (_, complete) = &*STEP_SURFACE_EXPORT;
        let marker = complete.rfind("#complete,").unwrap();
        for (limit, fail_flush) in [
            (128, false),
            (marker + 5, false),
            (complete.len() - 1, false),
            (usize::MAX, true),
        ] {
            let mut writer = FailingWriter {
                bytes: Vec::new(),
                limit,
                fail_flush,
            };
            assert!(matches!(
                export_with_writer(&mut writer, DetailLevel::Surface, Schedule::Step),
                Err(ExportError::Write { .. })
            ));
            let partial = std::str::from_utf8(&writer.bytes).unwrap();
            assert!(completion(partial).is_none());
        }
    }

    /// The format is a contract: this pins its version, columns and the
    /// metadata lines that define the bound semantics.
    #[test]
    fn format_two_columns_and_bound_metadata_are_pinned() {
        assert_eq!((FORMAT, VERSION), ("navier_prescribed_surface_response", 2));
        let columns: Vec<_> = HEADER.split(',').collect();
        assert_eq!(columns.len(), 37 + 4 + 2 * VALUES.len());
        assert_eq!(
            columns[..37].join(","),
            concat!(
                "cell_index,start_bits_hex,duration_bits_hex,theta,r,z_m,x_turn_word,y_turn_word,time_s,",
                "height_m,slope_x,slope_y,graph_normal_x,graph_normal_y,graph_normal_z,",
                "u_x_m_s,u_y_m_s,u_z_m_s,p_dynamic_Pa,T_zz_Pa,T_xz_Pa,T_yz_Pa,normal_viscous_Pa,",
                "momentum_x_N_m3,momentum_y_N_m3,momentum_z_N_m3,",
                "surface_restoring_Pa,surface_applied_x_Pa,surface_applied_y_Pa,surface_applied_normal_Pa,",
                "surface_candidate_x_Pa,surface_candidate_y_Pa,surface_candidate_normal_Pa,",
                "surface_residual_x_Pa,surface_residual_y_Pa,surface_residual_normal_Pa,",
                "surface_kinematic_residual_m_s"
            )
        );
        assert_eq!(&columns[9..37], &VALUES[..]);
        assert_eq!(
            &columns[37..41],
            [
                "poloidal_order",
                "transverse_order",
                "state_envelope_sqrt_J_m2",
                "rate_envelope_sqrt_J_m2_per_s"
            ]
        );
        for (i, value) in VALUES.iter().enumerate() {
            assert_eq!(columns[41 + 2 * i], format!("{value}_radius"));
            assert_eq!(columns[42 + 2 * i], format!("{value}_tier"));
        }
        let mut bytes = Vec::new();
        let operator = experiment_operator().unwrap();
        write_metadata(
            &mut bytes,
            DetailLevel::Surface,
            Schedule::Step,
            &operator,
            0.0,
        )
        .unwrap();
        let text = String::from_utf8(bytes).unwrap();
        for line in [
            "#format,navier_prescribed_surface_response,2",
            "#detail_switch,cell,24,poloidal_order,8,transverse_order,8,probes_and_units_unchanged",
            "#bounds,radius_bounds_continuum_minus_exact_reference_at_the_point,binary64_readout_rounding_separate",
            "#bound_tiers,finite_model_theorem|certified_computation|diagnostic,unbounded_marker,unbounded",
            "#bound_scope,pressure_and_interior_stress_need_a_bounded_rate_channel,traction_steps_unbound_it",
        ] {
            assert!(text.lines().any(|l| l == line), "{line}");
        }
    }

    /// Whether the poloidal reference words (`W` and height) of each mode
    /// are exactly zero at every join, and its largest poloidal block radius.
    fn poloidal_modes(tube: &ResponseTube) -> [(bool, f64); response::MODES] {
        use response::{TubeBlock, TubeChannel, TubePart};
        std::array::from_fn(|mode| {
            let nil = response::ExactRational::new(0.into(), 1.into());
            let (mut zero, mut largest) = (true, 0.0_f64);
            for cell in tube.cells() {
                for phase in 0..2 {
                    for end in [false, true] {
                        let words = cell.defect().trace(TubeChannel::State, end, mode, phase);
                        let words = words.unwrap();
                        zero &= words[..8].iter().chain(&words[16..]).all(|w| *w == nil);
                    }
                    let block = TubeBlock {
                        mode,
                        phase,
                        part: TubePart::Poloidal,
                    };
                    let radius = cell.state().block(block).unwrap().envelope().upper_f64();
                    largest = largest.max(radius);
                }
            }
            (zero, largest)
        })
    }

    #[test]
    fn every_value_carries_a_radius_or_the_unbounded_marker_across_the_detail_switch() {
        let (stats, text) = &*STEP_SLAB_EXPORT;
        // Mode 1 carries no load and mode 2 only a shear across its wave
        // vector, so their poloidal words and block radii are exactly zero:
        // the height radius is mode 0's alone.
        let modes = poloidal_modes(&stats.tube);
        eprintln!("step: poloidal (zero words, largest block radius) per mode {modes:?}");
        assert_eq!(modes[1..], [(true, 0.0); 2]);
        assert!(text.lines().any(|line| line.starts_with("#traction,step,")));
        let mut probes = [
            std::collections::BTreeSet::new(),
            std::collections::BTreeSet::new(),
        ];
        for row in data_lines(text) {
            let cell: usize = field(row, "cell_index").parse().unwrap();
            let depth: f64 = field(row, "r").parse().unwrap();
            let order = if cell < SWITCH { "6" } else { "8" };
            assert_eq!(field(row, "poloidal_order"), order);
            assert_eq!(field(row, "transverse_order"), order);
            let state: f64 = field(row, "state_envelope_sqrt_J_m2").parse().unwrap();
            assert!(state > 0.0 && state.is_finite());
            // A traction step from rest leaves the rate channel unbounded.
            assert_eq!(field(row, "rate_envelope_sqrt_J_m2_per_s"), UNBOUNDED);
            for value in VALUES {
                let radius = field(row, &format!("{value}_radius"));
                let tier = field(row, &format!("{value}_tier"));
                if field(row, value).is_empty() {
                    assert_eq!((radius, tier), ("", ""), "{value}");
                    continue;
                }
                match tier {
                    "diagnostic" => assert_eq!(radius, UNBOUNDED, "{value}"),
                    "finite_model_theorem" => assert_eq!(radius, "0", "{value}"),
                    "certified_computation" => {
                        let radius: f64 = radius.parse().unwrap();
                        assert!(radius >= 0.0 && radius.is_finite(), "{value}");
                    }
                    other => panic!("tier {other}"),
                }
            }
            for (value, tier) in [
                ("height_m", "certified_computation"),
                ("slope_x", "certified_computation"),
                ("graph_normal_z", "diagnostic"),
                ("p_dynamic_Pa", "diagnostic"),
                ("momentum_z_N_m3", "diagnostic"),
            ] {
                assert_eq!(field(row, &format!("{value}_tier")), tier, "{value}");
            }
            let velocity = if depth == 0.0 {
                "finite_model_theorem"
            } else {
                "diagnostic"
            };
            assert_eq!(field(row, "u_z_m_s_tier"), velocity);
            if depth == 1.0 {
                for value in [
                    "T_zz_Pa",
                    "T_xz_Pa",
                    "surface_restoring_Pa",
                    "surface_candidate_normal_Pa",
                ] {
                    assert_eq!(
                        field(row, &format!("{value}_tier")),
                        "certified_computation"
                    );
                }
                assert_eq!(
                    field(row, "surface_applied_normal_Pa_tier"),
                    "finite_model_theorem"
                );
                assert_eq!(field(row, "surface_residual_normal_Pa_tier"), "diagnostic");
            } else {
                assert_eq!(field(row, "T_zz_Pa_tier"), "diagnostic");
            }
            let probe = (
                field(row, "theta").to_owned(),
                field(row, "r").to_owned(),
                field(row, "z_m").to_owned(),
                field(row, "x_turn_word").to_owned(),
                field(row, "y_turn_word").to_owned(),
            );
            probes[usize::from(cell >= SWITCH)].insert(probe);
        }
        // The same fixed probes, in the same units, on both sides of the switch.
        assert_eq!(probes[0], probes[1]);
        let join = |cell: usize, theta: &str| {
            data_lines(text)
                .find(|row| {
                    field(row, "cell_index") == cell.to_string()
                        && field(row, "theta").parse::<f64>().unwrap()
                            == theta.parse::<f64>().unwrap()
                        && field(row, "r") == "1.00000000000000000e0"
                        && field(row, "x_turn_word") == "0"
                        && field(row, "y_turn_word") == "0"
                })
                .unwrap()
        };
        let (left, right) = (join(SWITCH - 1, "1"), join(SWITCH, "0"));
        // Refinement pads zeros: the represented state, hence height and velocity, survive.
        for value in ["height_m", "u_x_m_s", "u_y_m_s", "u_z_m_s"] {
            assert_eq!(field(left, value), field(right, value), "{value}");
        }
        let radius = |row: &str| field(row, "height_m_radius").parse::<f64>().unwrap();
        assert!(radius(right) >= radius(left));
    }

    #[test]
    fn a_ramped_traction_binds_the_rate_channel_and_exports_pressure_radii() {
        let mut bytes = Vec::new();
        let stats = export_with_writer(&mut bytes, DetailLevel::Slab, Schedule::Ramp).unwrap();
        assert_eq!(stats.rows, DetailLevel::Slab.rows());
        let text = String::from_utf8(bytes).unwrap();
        assert!(text.lines().any(|line| line.starts_with("#traction,ramp,")));
        // Continuous at every join: each start load is its predecessor's end load.
        let loads: Vec<Vec<&str>> = text
            .lines()
            .filter(|line| line.starts_with("#load,"))
            .map(|line| line.split(',').collect())
            .collect();
        for (end, start) in loads
            .iter()
            .filter(|l| l[2] == "end")
            .zip(loads.iter().filter(|l| l[2] == "start").skip(MODES))
        {
            assert_eq!(&end[3..], &start[3..]);
        }
        assert!(
            loads
                .iter()
                .take(MODES)
                .all(|l| l[4..].iter().all(|w| word(w) == 0))
        );
        eprintln!(
            "ramp: poloidal (zero words, largest block radius) per mode {:?}",
            poloidal_modes(&stats.tube)
        );
        let (mut pressure, mut height): (f64, f64) = (0.0, 0.0);
        for row in data_lines(&text) {
            let rate: f64 = field(row, "rate_envelope_sqrt_J_m2_per_s").parse().unwrap();
            assert!(rate > 0.0 && rate.is_finite());
            for value in ["p_dynamic_Pa", "T_zz_Pa"] {
                assert_eq!(
                    field(row, &format!("{value}_tier")),
                    "certified_computation",
                    "{value}"
                );
            }
            pressure = pressure.max(field(row, "p_dynamic_Pa_radius").parse().unwrap());
            height = height.max(field(row, "height_m_radius").parse().unwrap());
        }
        assert!(pressure.is_finite() && height.is_finite());
        eprintln!("ramp: largest pressure radius {pressure:.3e} Pa, height radius {height:.3e} m");
    }
}
