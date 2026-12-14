//! A finite linear slab driven by one prescribed ramp of tangential traction.

use navier::{
    free_surface::{
        camera::{AffineBranch, ClosedQ32, Q32_ONE, TimeWindow, admit},
        phase::TurnCoordinate,
        response::{
            Budget, CameraMeanNzOmissionDecision, CatalogueSlopeEnergy, CellLocalTime, DetailDepth,
            DetailTransfer, HorizontalObservationMask, Limits, Loads, MODES, Method, Operator,
            Parameters, ProbePointEndpoint, ProbeTransferSample, ProbedCell, ResponseProbe,
            SignedVerticalEnstrophyRatio, State, Traction, VerticalEnstrophyRatio,
            VerticalEnstrophyTransfer, VerticalOrder, WAVES,
        },
    },
    reference::Register,
};
use num_bigint::{BigInt, BigUint, Sign};
use num_rational::BigRational;
use reciprocal_graph::wet_volume::{Detail as WetDetail, SuccessorDetail};
use std::{
    ffi::{OsStr, OsString},
    fmt::Debug,
    io::{self, Write},
};

#[path = "ramped_wind_stress/cell_curl.rs"]
mod cell_curl;
#[path = "ramped_wind_stress/cell_stretching.rs"]
mod cell_stretching;
#[path = "ramped_wind_stress/comparison.rs"]
mod comparison;
#[path = "ramped_wind_stress/handoff_scan.rs"]
mod handoff_scan;
#[path = "ramped_wind_stress/moving_graph_height_update.rs"]
mod moving_graph_height_update;
#[path = "ramped_wind_stress/moving_graph_kinematics.rs"]
mod moving_graph_kinematics;
#[path = "ramped_wind_stress/moving_graph_kinetic_energy.rs"]
mod moving_graph_kinetic_energy;
#[path = "ramped_wind_stress/moving_graph_mechanical_energy.rs"]
mod moving_graph_mechanical_energy;
#[path = "ramped_wind_stress/moving_graph_stress.rs"]
mod moving_graph_stress;
#[path = "ramped_wind_stress/moving_graph_wind_impulse.rs"]
mod moving_graph_wind_impulse;
#[path = "ramped_wind_stress/projected_convection.rs"]
mod projected_convection;
#[path = "ramped_wind_stress/reciprocal_graph.rs"]
mod reciprocal_graph;
#[path = "ramped_wind_stress/stretching.rs"]
mod stretching;
#[path = "ramped_wind_stress/transport_balance.rs"]
mod transport_balance;
#[path = "ramped_wind_stress/volume_curl.rs"]
mod volume_curl;

const HELP: &str = "\
ramped_wind_stress [--mask-before 0..7] [--mask-after 0..7]
                   [--vertical hold|refine|coarsen] [--vertical-enstrophy]
                   [--handoff-scan] [--cell-curl] [--volume-curl] [--stretching]
                   [--cell-stretching] [--transport-balance] [--projected-convection]
                   [--convection-continuation] [--moving-graph-kinematics]
                   [--moving-graph-height-update] [--reciprocal-graph] [--velocity-memory]
                   [--wet-volume] [--wet-kinetic-power] [--wet-nonlinear] [--wet-chart-handoff]
                   [--wet-moving-stages] [--wet-source-family] [--wet-ramp-tail]
                   [--moving-graph-stress] [--moving-graph-kinetic-energy]
                   [--moving-graph-mechanical-energy] [--moving-graph-wind-impulse]
                   [--moving-graph-wind-impulse-wake]
                   [--moving-graph-wind-impulse-wake-true-area]
                   [--moving-graph-wind-impulse-feedback]

Run a synthetic ramp of prescribed surface shear in the finite linear slab.
Camera masks default to 7 before the join and 1 after it. Bits 0, 1 and 2
retain both phases of modes (1,0), (0,2) and (1,2), respectively.
Vertical detail defaults to refine, changing order 2/1 to 4/3 at 0.25 s.
Coarsen reverses that order change. Hold uses 2/1 throughout.
The full-period and centered quarter-area cameras report upper bounds on
the difference between full and retained means of the vertical graph normal
on each side. Divide Q32 words by 2^32. The interior pressure probe reports
start-right minus end-left across the join. Divide the Q64 words by 2^64
to read the signed interval in Pa. With --vertical-enstrophy, append modal
and total depth-integrated vertical enstrophy and its signed change at the join.
With --handoff-scan, sample every interior boundary with independent matched
trials from rest and compare the chosen order change with holding the source order.
With --cell-curl, enclose the peak absolute curl difference over each matched
successor cell at the interior probe.
With --volume-curl, report the exact mean squared curl difference over the full
period area, reference depth and duration of each matched successor cell.
With --stretching, report signed full-area means of vortex stretching at
mid-depth and at the end of each matched successor cell.
With --cell-stretching, report exact signed stretching means over each full
successor cell and bound the duration of opposite signs at mid-depth and
over the full column.
With --transport-balance, report the exact signed instantaneous inviscid
enstrophy balance on the fixed slab at the end of each matched successor cell.
With --projected-convection, apply one explicit Galerkin convection update
after each matched linear successor and report its exact enstrophy change.
With --convection-continuation, carry that update into the following wind
cell and compare its endpoint height and enstrophy with a reset at the join.
With --moving-graph-kinematics, report full-period mean squares for the graph
rate corrections and generated harmonics at each matched linear successor endpoint.
With --moving-graph-height-update, integrate the signed graph-minus-lid height
correction over the first successor at the configured handoff and follow its
retained and generated waves through the next original wind cell.
With --reciprocal-graph, use the same frozen surface for height rate and
restoring pressure. Compare point and square elevation after including or
omitting generated waves in the following cell's geometry at 100 nm tolerance.
With --velocity-memory, admit water velocity on two short wave pairs, then
compare carrying and resetting that velocity under the same surface and wind.
Report point and square elevation, added-wave speed, and mid-depth curl.
With --wet-volume, integrate water inertia and viscous strain to the frozen
wave surface. Compare the next elevation with a reference-slab advance
under the same wind, graph trace and restoring pressure.
With --wet-kinetic-power, include the wet-volume comparison, test the work
lost by filtering the surface rate, and replay both stages with their wet
Cartesian convective loads. Report the remaining nonlinear residual.
With --wet-nonlinear, include the wet-kinetic-power report and solve both
stages with their own convective loads. Bound the local solution's surface
power, elevation, wet velocity and mid-depth curl.
With --wet-chart-handoff, carry the stored nonlinear endpoint into the next
wind cell. Compare refreshing the wet graph with holding its old shape,
and measure the kinetic energy swept between the two surfaces.
With --wet-moving-stages, also solve the following cell on each stage's own
water surface. Bound the endpoint change from holding its incoming chart.
With --wet-source-family, carry the preceding endpoint's error through both
solves. For each possible incoming state the control freezes its own surface.
With --wet-ramp-tail, continue the moving endpoint through the last two
wind cells. Compare moving stages with charts refreshed at each cell and
with resetting the last cell to its original receipt source.
With --moving-graph-stress, enclose full-period RMS normal and tangential
traction residuals on the moving graph and reference lid at those endpoints.
With --moving-graph-kinetic-energy, report the instantaneous kinetic energy
and power balance over each endpoint's moving column per projected area.
With --moving-graph-mechanical-energy, enclose instantaneous mechanical energy
and its power balance, with gravity and capillary terms per projected area.
With --moving-graph-wind-impulse, integrate wind work over each matched linear
successor and apply the moving-graph wind correction to its endpoint velocity.
With --moving-graph-wind-impulse-wake, track one such impulse per matched arm
through the remaining ramp and report signed origin elevation and perturbation energy.
With --moving-graph-wind-impulse-wake-true-area, enclose the wake elevation
at the origin for the square-root graph area factor.
With --moving-graph-wind-impulse-feedback, apply two cubic impulses after the
configured handoff. Compare integrating the second impulse on the carried
and unperturbed graphs, then follow the height and velocity difference.\
";

const CELLS: usize = 8;
const JOIN_CELL: usize = 4;
const DURATION_Q32: u64 = (Q32_ONE / 16) as u64;
const DURATION: f64 = DURATION_Q32 as f64 / Q32_ONE as f64;
const CAMERA_TOLERANCE_Q32: u64 = 1 << 23;
const WORK: u64 = 100_000_000;
const PRESSURE_POINT: [TurnCoordinate; 2] = [
    TurnCoordinate::from_word(1 << 61),
    TurnCoordinate::from_word(3 << 61),
];
const PRESSURE_DEPTH: f64 = 0.5;

// Exact affine maps, in Q32 turns, from the unit square to each footprint.
const CAMERAS: [(&str, [i64; 6]); 2] = [
    ("full", [Q32_ONE, 0, 0, Q32_ONE, 0, 0]),
    (
        "quarter",
        [Q32_ONE / 2, 0, 0, Q32_ONE / 2, Q32_ONE / 4, Q32_ONE / 4],
    ),
];

// Cartesian shear by mode, component and normalized real phase, in 1/64 Pa.
const PEAK_SHEAR: [[[f64; 2]; 2]; MODES] = [
    [[4.0, -2.0], [0.0, 1.0]],
    [[1.0, 0.0], [2.0, 4.0]],
    [[2.0, -1.0], [4.0, 2.0]],
];

#[derive(Clone, Copy)]
struct Options {
    before_mask: HorizontalObservationMask,
    after_mask: HorizontalObservationMask,
    vertical: Vertical,
    vertical_enstrophy: bool,
    handoff_scan: bool,
    cell_curl: bool,
    volume_curl: bool,
    stretching: bool,
    cell_stretching: bool,
    transport_balance: bool,
    projected_convection: bool,
    convection_continuation: bool,
    moving_graph_kinematics: bool,
    moving_graph_height_update: bool,
    reciprocal_graph: bool,
    velocity_memory: bool,
    wet_detail: Option<WetDetail>,
    moving_graph_stress: bool,
    moving_graph_kinetic_energy: bool,
    moving_graph_mechanical_energy: bool,
    moving_graph_wind_impulse: bool,
    moving_graph_wind_impulse_wake: bool,
    moving_graph_wind_impulse_wake_true_area: bool,
    moving_graph_wind_impulse_feedback: bool,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            before_mask: HorizontalObservationMask::new([true; MODES]),
            after_mask: HorizontalObservationMask::new([true, false, false]),
            vertical: Vertical::Refine,
            vertical_enstrophy: false,
            handoff_scan: false,
            cell_curl: false,
            volume_curl: false,
            stretching: false,
            cell_stretching: false,
            transport_balance: false,
            projected_convection: false,
            convection_continuation: false,
            moving_graph_kinematics: false,
            moving_graph_height_update: false,
            reciprocal_graph: false,
            velocity_memory: false,
            wet_detail: None,
            moving_graph_stress: false,
            moving_graph_kinetic_energy: false,
            moving_graph_mechanical_energy: false,
            moving_graph_wind_impulse: false,
            moving_graph_wind_impulse_wake: false,
            moving_graph_wind_impulse_wake_true_area: false,
            moving_graph_wind_impulse_feedback: false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Vertical {
    Hold,
    Refine,
    Coarsen,
}

fn invalid_argument(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, message.into())
}

fn parse(arguments: impl IntoIterator<Item = OsString>) -> io::Result<Option<Options>> {
    let mut arguments = arguments.into_iter();
    let mut options = Options::default();
    while let Some(argument) = arguments.next() {
        match argument.to_str() {
            Some("--help" | "-h") => return Ok(None),
            Some(name @ ("--mask-before" | "--mask-after")) => {
                let mask = if name == "--mask-before" {
                    &mut options.before_mask
                } else {
                    &mut options.after_mask
                };
                *mask = arguments
                    .next()
                    .as_deref()
                    .and_then(OsStr::to_str)
                    .and_then(|value| value.parse::<u8>().ok())
                    .and_then(|bits| HorizontalObservationMask::from_bits(bits).ok())
                    .ok_or_else(|| {
                        invalid_argument(format!("{name} requires an integer from 0 to 7"))
                    })?;
            }
            Some("--vertical") => {
                let value = arguments.next();
                options.vertical = match value.as_deref().and_then(OsStr::to_str) {
                    Some("hold") => Vertical::Hold,
                    Some("refine") => Vertical::Refine,
                    Some("coarsen") => Vertical::Coarsen,
                    _ => {
                        return Err(invalid_argument(
                            "--vertical requires hold, refine or coarsen",
                        ));
                    }
                };
            }
            Some("--vertical-enstrophy") => options.vertical_enstrophy = true,
            Some("--handoff-scan") => options.handoff_scan = true,
            Some("--cell-curl") => options.cell_curl = true,
            Some("--volume-curl") => options.volume_curl = true,
            Some("--stretching") => options.stretching = true,
            Some("--cell-stretching") => options.cell_stretching = true,
            Some("--transport-balance") => options.transport_balance = true,
            Some("--projected-convection") => options.projected_convection = true,
            Some("--convection-continuation") => options.convection_continuation = true,
            Some("--moving-graph-kinematics") => options.moving_graph_kinematics = true,
            Some("--moving-graph-height-update") => options.moving_graph_height_update = true,
            Some("--reciprocal-graph") => options.reciprocal_graph = true,
            Some("--velocity-memory") => options.velocity_memory = true,
            Some("--wet-volume") => {
                options.wet_detail = options.wet_detail.max(Some(WetDetail::Volume));
            }
            Some("--wet-kinetic-power") => {
                options.wet_detail = options.wet_detail.max(Some(WetDetail::KineticPower));
            }
            Some("--wet-nonlinear") => {
                options.wet_detail = options.wet_detail.max(Some(WetDetail::Nonlinear));
            }
            Some("--wet-chart-handoff") => {
                options.wet_detail = options.wet_detail.max(Some(WetDetail::Following(
                    SuccessorDetail::ChartHandoff,
                    (),
                )));
            }
            Some("--wet-moving-stages") => {
                options.wet_detail = options.wet_detail.max(Some(WetDetail::Following(
                    SuccessorDetail::MovingStages,
                    (),
                )));
            }
            Some("--wet-source-family") => {
                options.wet_detail = options.wet_detail.max(Some(WetDetail::Following(
                    SuccessorDetail::SourceFamily,
                    (),
                )));
            }
            Some("--wet-ramp-tail") => {
                options.wet_detail = Some(WetDetail::RampTail([(); 3]));
            }
            Some("--moving-graph-stress") => options.moving_graph_stress = true,
            Some("--moving-graph-kinetic-energy") => options.moving_graph_kinetic_energy = true,
            Some("--moving-graph-mechanical-energy") => {
                options.moving_graph_mechanical_energy = true
            }
            Some("--moving-graph-wind-impulse") => options.moving_graph_wind_impulse = true,
            Some("--moving-graph-wind-impulse-wake") => {
                options.moving_graph_wind_impulse_wake = true
            }
            Some("--moving-graph-wind-impulse-wake-true-area") => {
                options.moving_graph_wind_impulse_wake_true_area = true
            }
            Some("--moving-graph-wind-impulse-feedback") => {
                options.moving_graph_wind_impulse_feedback = true
            }
            _ => {
                return Err(invalid_argument(format!(
                    "unknown option {}",
                    argument.to_string_lossy()
                )));
            }
        }
    }
    Ok(Some(options))
}

fn main() -> io::Result<()> {
    match parse(std::env::args_os().skip(1))? {
        Some(options) => run(options)?.write(&mut io::stdout().lock()),
        None => writeln!(io::stdout().lock(), "{HELP}"),
    }
}

fn checked<T, E: Debug>(operation: &str, result: Result<T, E>) -> io::Result<T> {
    result.map_err(|error| io::Error::other(format!("{operation} ({error:?})")))
}

fn boundary_time(boundary: usize) -> f64 {
    boundary as f64 * DURATION
}

fn order_words(order: VerticalOrder) -> [usize; 2] {
    [order.poloidal(), order.transverse()]
}

fn traction_at(join: usize) -> Loads {
    let scale = (join as f64 / CELLS as f64) / 64.0;
    PEAK_SHEAR.map(|shear| Traction {
        normal: [0.0; 2],
        shear: shear.map(|phase| phase.map(|peak| peak * scale)),
    })
}

fn start_ramp(
    operator: &Operator,
    point: [TurnCoordinate; 2],
    depth: f64,
) -> io::Result<(State<'_>, ResponseProbe<'_>)> {
    let state = checked("initialize from rest", operator.rest(0.0))?;
    let probe = ResponseProbe::bind(
        &state,
        point,
        checked("admit ramp probe depth", DetailDepth::new(depth))?,
    );
    Ok((state, probe))
}

fn start_surface_probe<'o>(state: &State<'o>) -> ResponseProbe<'o> {
    ResponseProbe::bind(
        state,
        [TurnCoordinate::from_word(0); 2],
        DetailDepth::new(1.0).expect("surface depth"),
    )
}

fn commit_cell<'o>(
    state: &mut State<'o>,
    pressure_probe: &mut ResponseProbe<'o>,
    surface_probe: Option<&mut ResponseProbe<'o>>,
    index: usize,
    budget: &mut Budget,
) -> io::Result<ProbedCell<'o>> {
    let load = checked(
        "form ramp cell",
        state.operator().traction_cell(
            state.time(),
            DURATION,
            traction_at(index),
            traction_at(index + 1),
        ),
    )?;
    let prepared = checked(
        "prepare Radau cell",
        state.prepare(&load, Method::RadauIIA, Limits::default(), budget),
    )?;
    let cell = checked(
        "commit cell at pressure probe",
        pressure_probe
            .commit(prepared, budget)
            .map_err(|refusal| refusal.into_parts().0),
    )?;
    if let Some(surface_probe) = surface_probe {
        checked(
            "follow cell at surface",
            surface_probe.follow_commit(&cell, budget),
        )?;
    }
    Ok(cell)
}

fn transfer_cell<'r, 'o>(
    state: State<'o>,
    target: &'o Operator,
    previous: &'r ProbedCell<'o>,
    pressure_probe: &mut ResponseProbe<'o>,
    surface_probe: Option<&mut ResponseProbe<'o>>,
    budget: &mut Budget,
) -> io::Result<(State<'o>, DetailTransfer<'r, 'o, 'o, 'o>)> {
    let (state, transfer) = checked(
        "transfer vertical detail",
        state
            .transfer(target, previous.receipt())
            .map_err(|refusal| refusal.into_parts().0),
    )?;
    checked(
        "follow transfer at pressure probe",
        pressure_probe.follow_transfer(&state, &transfer, budget),
    )?;
    if let Some(surface_probe) = surface_probe {
        checked(
            "follow transfer at surface",
            surface_probe.follow_transfer(&state, &transfer, budget),
        )?;
    }
    Ok((state, transfer))
}

#[derive(Clone, Copy)]
enum JoinSide {
    EndLeft,
    StartRight,
}

#[derive(Debug, PartialEq, Eq)]
struct CameraReport {
    density_q32: u128,
    upper_q32: BigUint,
    tolerance_q32: u64,
    decision: CameraMeanNzOmissionDecision,
}

fn camera_reports<'o>(
    surface_probe: &ResponseProbe<'o>,
    cell: &ProbedCell<'o>,
    side: JoinSide,
    mask: HorizontalObservationMask,
    budget: &mut Budget,
) -> io::Result<[CameraReport; 2]> {
    let (theta, offset_q32) = match side {
        JoinSide::EndLeft => (1.0, DURATION_Q32),
        JoinSide::StartRight => (0.0, 0),
    };
    let time = CellLocalTime::new(theta).expect("join has an exact cell-local endpoint");
    let window = TimeWindow::new(offset_q32, offset_q32).expect("instantaneous camera window");
    let observation = checked(
        "observe committed surface",
        surface_probe.catalogue_observation(cell, time, mask, budget),
    )?;
    let report = |words: [i64; 6]| -> io::Result<CameraReport> {
        let coefficients =
            words.map(|word| ClosedQ32::new(word, word).expect("fixed camera coefficient"));
        let branch = AffineBranch::new(coefficients, offset_q32, 1, 1);
        let camera = checked("admit camera footprint", admit(window, &[branch]))?;
        let result = checked(
            "assess camera mean normal change",
            observation.camera_mean_nz_omission(&camera, CAMERA_TOLERANCE_Q32),
        )?;
        let density_q32 = result.density_cap().raw_q32();
        Ok(CameraReport {
            density_q32,
            upper_q32: normal_bound_q32(result.omitted_slope_energy(), density_q32),
            tolerance_q32: result.tolerance_q32(),
            decision: result.decision(),
        })
    };
    let [(_, full), (_, quarter)] = CAMERAS;
    Ok([report(full)?, report(quarter)?])
}

fn natural<const LIMBS: usize>(value: &Register<LIMBS>) -> BigUint {
    value
        .limbs()
        .iter()
        .rev()
        .fold(BigUint::ZERO, |number, limb| (number << 64) + limb)
}

fn normal_bound_q32(energy: CatalogueSlopeEnergy<'_>, density_q32: u128) -> BigUint {
    // Round the bridge's square-root bound upward for Q32 display.
    let square_numerator = (natural(energy.numerator()) * density_q32) << 32_usize;
    let denominator = natural(energy.denominator().register());
    let floor = (&square_numerator / &denominator).sqrt();
    if &floor * &floor * denominator < square_numerator {
        floor + 1_u8
    } else {
        floor
    }
}

fn pressure_word(endpoint: ProbePointEndpoint<'_>) -> BigInt {
    let magnitude = BigInt::from(natural(endpoint.numerator()));
    if endpoint.is_negative() {
        -magnitude
    } else {
        magnitude
    }
}

#[derive(Debug, PartialEq)]
struct PressureReport {
    old_pa: f64,
    new_pa: f64,
    lower_q64: BigInt,
    upper_q64: BigInt,
    load_words_changed: bool,
}

#[derive(Debug, PartialEq, Eq)]
struct EnstrophyChange {
    end_left: BigRational,
    start_right: BigRational,
    change: BigRational,
}

impl EnstrophyChange {
    fn new(
        end_left: VerticalEnstrophyRatio<'_>,
        start_right: VerticalEnstrophyRatio<'_>,
        prediction: SignedVerticalEnstrophyRatio<'_>,
    ) -> Self {
        let magnitude = enstrophy_ratio(prediction.magnitude());
        let change = if prediction.is_negative() {
            -magnitude
        } else {
            magnitude
        };
        Self {
            end_left: enstrophy_ratio(end_left),
            start_right: enstrophy_ratio(start_right),
            change,
        }
    }

    fn write(&self, writer: &mut impl Write, label: &str) -> io::Result<()> {
        writeln!(
            writer,
            "{label},{},{},{}",
            decimal(&self.end_left, false),
            decimal(&self.start_right, false),
            decimal(&self.change, true),
        )
    }
}

fn enstrophy_ratio(value: VerticalEnstrophyRatio<'_>) -> BigRational {
    let mut numerator = BigInt::from(natural(value.numerator()));
    let mut denominator = BigInt::from(value.odd_denominator());
    let exponent = value.binary_exponent();
    if exponent >= 0 {
        numerator <<= exponent as usize;
    } else {
        denominator <<= exponent.unsigned_abs() as usize;
    }
    BigRational::new(numerator, denominator)
}

fn decimal(value: &BigRational, signed: bool) -> String {
    const SCALE: u64 = 1_000_000_000_000_000;
    let denominator = value.denom().magnitude();
    // Round each magnitude only after the signed difference has been formed.
    let rounded = (value.numer().magnitude() * SCALE * 2_u8 + denominator) / (denominator * 2_u8);
    let sign = match value.numer().sign() {
        Sign::Minus => "-",
        Sign::Plus if signed => "+",
        _ => "",
    };
    format!("{sign}{}.{:015}", &rounded / SCALE, &rounded % SCALE)
}

#[derive(Debug, PartialEq, Eq)]
struct EnstrophyReport {
    modes: [EnstrophyChange; MODES],
    total: EnstrophyChange,
}

fn enstrophy_report(
    sample: &ProbeTransferSample<'_, '_, '_, '_>,
    prediction: &VerticalEnstrophyTransfer<'_, '_, '_>,
    budget: &mut Budget,
) -> io::Result<EnstrophyReport> {
    // The ramp makes one direct transfer. Its pressure sample already matched
    // the handoff and the committed successor against the probe's history.
    let join = sample
        .phase_bounds(0, 0)
        .expect("catalogue has mode 0, phase 0");
    let end_left = CellLocalTime::new(1.0).expect("exact left endpoint");
    let start_right = CellLocalTime::new(0.0).expect("exact right endpoint");
    let before = checked(
        "observe vertical enstrophy at end-left",
        join.transfer()
            .previous()
            .vertical_enstrophy(end_left, budget),
    )?;
    let after = checked(
        "observe vertical enstrophy at start-right",
        join.successor().vertical_enstrophy(start_right, budget),
    )?;
    let report = EnstrophyReport {
        modes: std::array::from_fn(|m| {
            EnstrophyChange::new(
                before.mode(m).expect("finite catalogue mode"),
                after.mode(m).expect("finite catalogue mode"),
                prediction.mode(m).expect("finite catalogue mode"),
            )
        }),
        total: EnstrophyChange::new(before.total(), after.total(), prediction.total()),
    };
    if report
        .modes
        .iter()
        .chain([&report.total])
        .any(|row| row.change != &row.start_right - &row.end_left)
    {
        return Err(io::Error::other(
            "vertical enstrophy preview disagrees with the committed join",
        ));
    }
    Ok(report)
}

struct Report {
    masks: [HorizontalObservationMask; 2],
    orders: [VerticalOrder; 2],
    cameras: [[CameraReport; 2]; 2],
    pressure: PressureReport,
    enstrophy: Option<EnstrophyReport>,
    handoff_scan: Option<handoff_scan::ScanReport>,
    cell_curl: Option<cell_curl::CellCurlReport>,
    volume_curl: Option<volume_curl::VolumeCurlReport>,
    stretching: Option<stretching::StretchingReport>,
    cell_stretching: Option<cell_stretching::CellStretchingReport>,
    transport_balance: Option<transport_balance::TransportBalanceReport>,
    projected_convection: Option<projected_convection::ProjectedConvectionReport>,
    convection_continuation:
        Option<projected_convection::continuation::ConvectionContinuationReport>,
    moving_graph_kinematics: Option<moving_graph_kinematics::MovingGraphReport>,
    graph: handoff_scan::GraphHandoffReports,
    moving_graph_stress: Option<moving_graph_stress::MovingGraphStressReport>,
    moving_graph_kinetic_energy:
        Option<moving_graph_kinetic_energy::MovingGraphKineticEnergyReport>,
    moving_graph_mechanical_energy:
        Option<moving_graph_mechanical_energy::MovingGraphMechanicalEnergyReport>,
    moving_graph_wind_impulse: Option<moving_graph_wind_impulse::MovingGraphWindImpulseReport>,
    moving_graph_wind_impulse_feedback: Option<moving_graph_wind_impulse::feedback::FeedbackReport>,
    cells: u64,
    end: f64,
}

fn run(options: Options) -> io::Result<Report> {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0])
        .expect("fixed positive slab parameters");
    let coarse = VerticalOrder::STARTING;
    let fine = VerticalOrder::new(4, 3).expect("fixed finer order");
    let [initial_order, target_order] = match options.vertical {
        Vertical::Hold => [coarse, coarse],
        Vertical::Refine => [coarse, fine],
        Vertical::Coarsen => [fine, coarse],
    };
    let initial = checked(
        "build initial operator",
        Operator::new(parameters, initial_order),
    )?;
    let changed;
    let target = if initial_order == target_order {
        &initial
    } else {
        changed = checked(
            "build target operator",
            Operator::new(parameters, target_order),
        )?;
        &changed
    };
    let mut report = run_join(&initial, target, options)?;
    if options.handoff_scan
        || options.cell_curl
        || options.volume_curl
        || options.stretching
        || options.cell_stretching
        || options.transport_balance
        || options.projected_convection
        || options.convection_continuation
        || options.moving_graph_kinematics
        || options.moving_graph_stress
        || options.moving_graph_kinetic_energy
        || options.moving_graph_mechanical_energy
        || options.moving_graph_wind_impulse
        || options.moving_graph_wind_impulse_wake
        || options.moving_graph_wind_impulse_wake_true_area
    {
        let reports = handoff_scan::run(&initial, target, options)?;
        report.handoff_scan = reports.scan;
        report.cell_curl = reports.cell_curl;
        report.volume_curl = reports.volume_curl;
        report.stretching = reports.stretching;
        report.cell_stretching = reports.cell_stretching;
        report.transport_balance = reports.transport_balance;
        report.projected_convection = reports.projected_convection;
        report.convection_continuation = reports.convection_continuation;
        report.moving_graph_kinematics = reports.moving_graph_kinematics;
        report.moving_graph_stress = reports.moving_graph_stress;
        report.moving_graph_kinetic_energy = reports.moving_graph_kinetic_energy;
        report.moving_graph_mechanical_energy = reports.moving_graph_mechanical_energy;
        report.moving_graph_wind_impulse = reports.moving_graph_wind_impulse;
    }
    if options.moving_graph_wind_impulse_feedback {
        report.moving_graph_wind_impulse_feedback = Some(handoff_scan::feedback(&initial, target)?);
    }
    report.graph = handoff_scan::graph_handoff(&initial, target, options)?;
    Ok(report)
}

fn run_join(initial: &Operator, target: &Operator, options: Options) -> io::Result<Report> {
    let (mut state, mut pressure_probe) = start_ramp(initial, PRESSURE_POINT, PRESSURE_DEPTH)?;
    let mut surface_probe = start_surface_probe(&state);
    let mut budget = Budget::new(WORK);
    for index in 0..JOIN_CELL - 1 {
        commit_cell(
            &mut state,
            &mut pressure_probe,
            Some(&mut surface_probe),
            index,
            &mut budget,
        )?;
    }
    let previous = commit_cell(
        &mut state,
        &mut pressure_probe,
        Some(&mut surface_probe),
        JOIN_CELL - 1,
        &mut budget,
    )?;
    let before = camera_reports(
        &surface_probe,
        &previous,
        JoinSide::EndLeft,
        options.before_mask,
        &mut budget,
    )?;
    let enstrophy_preview = options
        .vertical_enstrophy
        .then(|| {
            checked(
                "preview vertical enstrophy change",
                state.preview_vertical_enstrophy_transfer(target, previous.receipt(), &mut budget),
            )
        })
        .transpose()?;

    // The hold run uses a same-order handoff for the same pressure query.
    let (mut state, transfer) = transfer_cell(
        state,
        target,
        &previous,
        &mut pressure_probe,
        Some(&mut surface_probe),
        &mut budget,
    )?;
    let successor = commit_cell(
        &mut state,
        &mut pressure_probe,
        Some(&mut surface_probe),
        JOIN_CELL,
        &mut budget,
    )?;
    let after = camera_reports(
        &surface_probe,
        &successor,
        JoinSide::StartRight,
        options.after_mask,
        &mut budget,
    )?;
    let sample = checked(
        "sample pressure at join",
        pressure_probe.transfer_sample(&successor, &transfer, &mut budget),
    )?;
    let bounds = checked(
        "bound pressure change at join",
        sample.point_bounds(&mut budget),
    )?;
    let jump = bounds.pressure_jump();
    let pressure = PressureReport {
        old_pa: sample.numerical().source_old_rate.dynamic_pressure,
        new_pa: sample.numerical().successor_right.dynamic_pressure,
        lower_q64: pressure_word(jump.lower()),
        upper_q64: pressure_word(jump.upper()),
        load_words_changed: bounds.load_words_changed(),
    };
    let enstrophy = enstrophy_preview
        .as_ref()
        .map(|preview| enstrophy_report(&sample, preview, &mut budget))
        .transpose()?;

    for index in JOIN_CELL + 1..CELLS {
        commit_cell(
            &mut state,
            &mut pressure_probe,
            Some(&mut surface_probe),
            index,
            &mut budget,
        )?;
    }
    Ok(Report {
        masks: [options.before_mask, options.after_mask],
        orders: [initial.order(), target.order()],
        cameras: [before, after],
        pressure,
        enstrophy,
        handoff_scan: None,
        cell_curl: None,
        volume_curl: None,
        stretching: None,
        cell_stretching: None,
        transport_balance: None,
        projected_convection: None,
        convection_continuation: None,
        moving_graph_kinematics: None,
        graph: handoff_scan::GraphHandoffReports::default(),
        moving_graph_stress: None,
        moving_graph_kinetic_energy: None,
        moving_graph_mechanical_energy: None,
        moving_graph_wind_impulse: None,
        moving_graph_wind_impulse_feedback: None,
        cells: state.steps(),
        end: state.time(),
    })
}

impl Report {
    fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let [old, new] = self.orders;
        writeln!(
            writer,
            "Finite linear slab with synthetic ramped wind stress"
        )?;
        writeln!(
            writer,
            "Shear ramps from rest to full load over {} s ({} Radau IIA cells, dt = {DURATION} s)",
            self.end, self.cells,
        )?;
        writeln!(
            writer,
            "Vertical order {}/{} to {}/{} at {} s",
            old.poloidal(),
            old.transverse(),
            new.poloidal(),
            new.transverse(),
            JOIN_CELL as f64 * DURATION,
        )?;
        writeln!(
            writer,
            "Horizontal observation mask by mode {:?} to {:?}",
            self.masks[0].retained(),
            self.masks[1].retained(),
        )?;
        writeln!(
            writer,
            "Camera bounds on |mean(n_z full) - mean(n_z retained)|. Divide Q32 words by 2^32."
        )?;
        writeln!(
            writer,
            "camera,cell_side,density_cap_q32,normal_change_upper_q32,tolerance_q32,decision"
        )?;
        let [end_left, start_right] = &self.cameras;
        for (side, reports) in [("end-left", end_left), ("start-right", start_right)] {
            for ((name, _), report) in CAMERAS.iter().zip(reports) {
                writeln!(
                    writer,
                    "{name},{side},{},{},{},{:?}",
                    report.density_q32, report.upper_q32, report.tolerance_q32, report.decision,
                )?;
            }
        }
        let p = &self.pressure;
        writeln!(
            writer,
            "Pressure probe at (1/8, 3/8) turns and depth 1/2. Change is start-right minus end-left. Divide Q64 words by 2^64."
        )?;
        writeln!(
            writer,
            "p_dynamic_before_Pa,p_dynamic_after_Pa,p_change_diagnostic_Pa,p_change_lower_q64_Pa,p_change_upper_q64_Pa,load_words_changed"
        )?;
        writeln!(
            writer,
            "{:.9e},{:.9e},{:.9e},{},{},{}",
            p.old_pa,
            p.new_pa,
            p.new_pa - p.old_pa,
            p.lower_q64,
            p.upper_q64,
            p.load_words_changed,
        )?;
        if let Some(z) = &self.enstrophy {
            writeln!(
                writer,
                "Full-area, depth-integrated vertical enstrophy (m/s^2). Change is start-right minus end-left."
            )?;
            writeln!(writer, "mode,end_left_m_s-2,start_right_m_s-2,change_m_s-2")?;
            for ([nx, ny], change) in WAVES.into_iter().zip(&z.modes) {
                change.write(writer, &format!("\"({nx},{ny})\""))?;
            }
            z.total.write(writer, "total")?;
        }
        if let Some(scan) = &self.handoff_scan {
            scan.write(writer)?;
        }
        if let Some(cell_curl) = &self.cell_curl {
            cell_curl.write(writer)?;
        }
        if let Some(volume_curl) = &self.volume_curl {
            volume_curl.write(writer)?;
        }
        if let Some(stretching) = &self.stretching {
            stretching.write(writer)?;
        }
        if let Some(cell_stretching) = &self.cell_stretching {
            cell_stretching.write(writer)?;
        }
        if let Some(transport_balance) = &self.transport_balance {
            transport_balance.write(writer)?;
        }
        if let Some(projected_convection) = &self.projected_convection {
            projected_convection.write(writer)?;
        }
        if let Some(convection_continuation) = &self.convection_continuation {
            convection_continuation.write(writer)?;
        }
        if let Some(moving_graph_kinematics) = &self.moving_graph_kinematics {
            moving_graph_kinematics.write(writer)?;
        }
        self.graph.write(writer)?;
        if let Some(moving_graph_stress) = &self.moving_graph_stress {
            moving_graph_stress.write(writer)?;
        }
        if let Some(moving_graph_kinetic_energy) = &self.moving_graph_kinetic_energy {
            moving_graph_kinetic_energy.write(writer)?;
        }
        if let Some(moving_graph_mechanical_energy) = &self.moving_graph_mechanical_energy {
            moving_graph_mechanical_energy.write(writer)?;
        }
        if let Some(moving_graph_wind_impulse) = &self.moving_graph_wind_impulse {
            moving_graph_wind_impulse.write(writer)?;
        }
        if let Some(feedback) = &self.moving_graph_wind_impulse_feedback {
            feedback.write(writer)?;
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "ramped_wind_stress/test_trials.rs"]
mod test_trials;
#[cfg(test)]
#[path = "ramped_wind_stress/tests.rs"]
mod tests;
