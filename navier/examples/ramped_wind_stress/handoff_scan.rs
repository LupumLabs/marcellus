use super::cell_curl::{CellCurlReport, CellCurlRow};
use super::cell_stretching::{CellStretchingReport, CellStretchingRow};
use super::comparison::{
    CURL_COMPONENTS, CURL_TOLERANCE_DENOMINATOR, DifferenceInterval, ModalCurlDifference, PhaseBox,
    first_exceedance, modal_curl_difference, phase_box, point_interval, pressure_jump_difference,
    receipt_curl_difference, receipt_curl_pair, tolerance,
};
use super::moving_graph_height_update::HeightUpdateReport;
use super::moving_graph_kinematics::MovingGraphReport;
use super::moving_graph_kinetic_energy::{MeasuredKineticEndpoint, MovingGraphKineticEnergyReport};
use super::moving_graph_mechanical_energy::MovingGraphMechanicalEnergyReport;
use super::moving_graph_stress::MovingGraphStressReport;
use super::moving_graph_wind_impulse::MovingGraphWindImpulseReport;
use super::moving_graph_wind_impulse::feedback::FeedbackReport;
use super::projected_convection::continuation::ConvectionContinuationReport;
use super::projected_convection::{ProjectedConvectionReport, ProjectedConvectionRow};
use super::reciprocal_graph::velocity_memory::{self, VelocityMemoryReport};
use super::reciprocal_graph::wet_volume::{self, WetVolumeReport};
use super::reciprocal_graph::{self, ReciprocalGraphReport};
use super::stretching::{StretchingReport, StretchingRow};
use super::transport_balance::{TOP_DEPTH, TransportBalanceReport, TransportBalanceRow};
use super::volume_curl::{MIDDLE_DEPTH, VolumeCurlReport, VolumeCurlRule, time_nodes};
use super::{
    Budget, CAMERA_TOLERANCE_Q32, CAMERAS, CELLS, CameraMeanNzOmissionDecision, CameraReport,
    CellLocalTime, DURATION, DetailTransfer, HorizontalObservationMask, JOIN_CELL, JoinSide, MODES,
    Method, Operator, Options, PRESSURE_DEPTH, PRESSURE_POINT, ProbedCell, ResponseProbe, State,
    Traction, VerticalOrder, WORK, boundary_time, camera_reports, checked, commit_cell,
    order_words, pressure_word, start_ramp, start_surface_probe, traction_at, transfer_cell,
};
use navier::free_surface::phase::TurnCoordinate;
use navier::free_surface::response::{
    DetailTransferWords, Equation, PROBE_POINT_FRACTIONAL_BITS, ProbeLocation, Receipt, RowWords,
    Vorticity, VorticityDepth,
};
use num_bigint::BigInt;
use std::io::{self, Write};

const PRESSURE_TOLERANCE_DENOMINATOR: u16 = 1024;
const QUANTITIES: [(&str, &str, u16); 4] = [
    ("pressure", "Pa", PRESSURE_TOLERANCE_DENOMINATOR),
    (CURL_COMPONENTS[0], "s-1", CURL_TOLERANCE_DENOMINATOR),
    (CURL_COMPONENTS[1], "s-1", CURL_TOLERANCE_DENOMINATOR),
    (CURL_COMPONENTS[2], "s-1", CURL_TOLERANCE_DENOMINATOR),
];

type Masks = [HorizontalObservationMask; 2];
type ProbeSite = ([TurnCoordinate; 2], f64);
const PRESSURE_SITE: ProbeSite = (PRESSURE_POINT, PRESSURE_DEPTH);
const _: () = assert!(PRESSURE_DEPTH == MIDDLE_DEPTH);

enum TrialReadout {
    CurlOnly,
    ScanHold,
    ScanCandidate(Masks),
}

struct Trial<'o> {
    successor: Receipt<'o>,
    following: Vec<Box<Receipt<'o>>>,
    site: ProbeLocation,
    words: TrialProvenance,
    pressure_jump_q64: Option<[BigInt; 2]>,
    cameras: Option<[[CameraReport; 2]; 2]>,
    budget: Budget,
}

#[derive(Clone, Copy)]
struct TrialWords {
    transfer: DetailTransferWords,
    successor: RowWords,
}

type TrialProvenance = [[TrialWords; 2]; MODES];

fn scan_pressure<'o>(
    probe: &ResponseProbe<'o>,
    successor: &ProbedCell<'o>,
    transfer: &DetailTransfer<'_, 'o, 'o, 'o>,
    budget: &mut Budget,
) -> io::Result<(TrialProvenance, [BigInt; 2])> {
    let sample = checked(
        "sample pressure at scan join",
        probe.transfer_sample(successor, transfer, budget),
    )?;
    let bounds = checked("bound scan pressure jump", sample.point_bounds(budget))?;
    let pressure = bounds.pressure_jump();
    let words = std::array::from_fn(|mode| {
        std::array::from_fn(|phase| {
            let phase = sample
                .phase_bounds(mode, phase)
                .expect("fixed mode and phase");
            let words = phase.words();
            TrialWords {
                transfer: words.transfer,
                successor: words.successor,
            }
        })
    });
    Ok((
        words,
        [
            pressure_word(pressure.lower()),
            pressure_word(pressure.upper()),
        ],
    ))
}

fn run_trial<'o>(
    source: &'o Operator,
    target: &'o Operator,
    boundary: usize,
    readout: TrialReadout,
    (point, depth): ProbeSite,
    follow: usize,
) -> io::Result<Box<Trial<'o>>> {
    let (mut state, mut pressure_probe) = start_ramp(source, point, depth)?;
    let mut surface_probe =
        matches!(readout, TrialReadout::ScanCandidate(_)).then(|| start_surface_probe(&state));
    let mut budget = Budget::new(WORK);
    for index in 0..boundary - 1 {
        commit_cell(
            &mut state,
            &mut pressure_probe,
            surface_probe.as_mut(),
            index,
            &mut budget,
        )?;
    }
    let previous = commit_cell(
        &mut state,
        &mut pressure_probe,
        surface_probe.as_mut(),
        boundary - 1,
        &mut budget,
    )?;
    let before = match readout {
        TrialReadout::ScanCandidate([before, after]) => {
            let report = camera_reports(
                surface_probe
                    .as_ref()
                    .expect("scan candidate has surface probe"),
                &previous,
                JoinSide::EndLeft,
                before,
                &mut budget,
            )?;
            Some((report, after))
        }
        TrialReadout::CurlOnly | TrialReadout::ScanHold => None,
    };
    let (mut state, transfer) = transfer_cell(
        state,
        target,
        &previous,
        &mut pressure_probe,
        surface_probe.as_mut(),
        &mut budget,
    )?;
    let successor = commit_cell(
        &mut state,
        &mut pressure_probe,
        surface_probe.as_mut(),
        boundary,
        &mut budget,
    )?;
    if successor.steps() != boundary as u64 + 1 {
        return Err(io::Error::other(
            "scan successor does not have the prescribed step count",
        ));
    }
    let cameras = before
        .map(|(before, after)| {
            let after = camera_reports(
                surface_probe
                    .as_ref()
                    .expect("scan candidate has surface probe"),
                &successor,
                JoinSide::StartRight,
                after,
                &mut budget,
            )?;
            Ok::<_, io::Error>([before, after])
        })
        .transpose()?;
    let (words, pressure_jump_q64) = match readout {
        TrialReadout::CurlOnly => {
            // The probe followed this transfer and committed the successor. Read
            // their original words directly when no pressure bound is requested.
            let words = std::array::from_fn(|mode| {
                std::array::from_fn(|phase| TrialWords {
                    transfer: transfer
                        .capture(mode, phase)
                        .expect("valid transfer capture"),
                    successor: successor
                        .receipt()
                        .capture(mode, phase, 0, Equation::Kinematic)
                        .expect("valid successor capture"),
                })
            });
            (words, None)
        }
        TrialReadout::ScanHold | TrialReadout::ScanCandidate(_) => {
            let (words, jump) = scan_pressure(&pressure_probe, &successor, &transfer, &mut budget)?;
            (words, Some(jump))
        }
    };
    let following = (boundary + 1..boundary + 1 + follow)
        .map(|index| following_cell(&mut state, &mut pressure_probe, index, &mut budget))
        .collect::<io::Result<Vec<_>>>()?;
    // Keep the retained receipt and original row captures off the matched pair's stack.
    Ok(Box::new(Trial {
        site: pressure_probe.location(),
        words,
        pressure_jump_q64,
        cameras,
        budget,
        // Keep the actual committed receipt for the curl query.
        successor: successor.into_receipt(),
        following,
    }))
}

fn following_cell<'o>(
    state: &mut State<'o>,
    probe: &mut ResponseProbe<'o>,
    index: usize,
    budget: &mut Budget,
) -> io::Result<Box<Receipt<'o>>> {
    if index >= CELLS {
        return Err(io::Error::other("scan has no scheduled following cell"));
    }
    let following = commit_cell(state, probe, None, index, budget)?;
    if following.steps() != index as u64 + 1 {
        return Err(io::Error::other("following cell has the wrong step count"));
    }
    check_following_inputs(following.receipt(), index)?;
    Ok(Box::new(following.into_receipt()))
}

pub(super) fn check_following_inputs(receipt: &Receipt<'_>, index: usize) -> io::Result<()> {
    let parameters = receipt.operator().parameters().bits();
    let loads = [traction_at(index), traction_at(index + 1)];
    for mode in 0..MODES {
        let words = receipt
            .capture(mode, 0, 0, Equation::Kinematic)
            .expect("valid following cell capture");
        if !cell_inputs_match(
            &words,
            index,
            parameters,
            loads.map(|load| load_words(load[mode])),
        ) {
            return Err(io::Error::other(
                "following cell disagrees with the ramp schedule",
            ));
        }
    }
    Ok(())
}

fn load_words(traction: Traction) -> [[u64; 2]; 3] {
    [traction.normal, traction.shear[0], traction.shear[1]].map(|phase| phase.map(f64::to_bits))
}

fn cell_inputs_match(
    row: &RowWords,
    index: usize,
    parameters: [u64; 6],
    loads: [[[u64; 2]; 3]; 2],
) -> bool {
    row.parameters == parameters
        && row.temporal == Method::RadauIIA.descriptor()
        && row.start == boundary_time(index).to_bits()
        && row.duration == DURATION.to_bits()
        && row.stage_times[0] == (boundary_time(index) + DURATION / 3.0).to_bits()
        && row.stage_times[1] == boundary_time(index + 1).to_bits()
        && row.original_load == loads
}

fn orders_match(words: &TrialWords, source: [usize; 2], target: [usize; 2]) -> bool {
    let [poloidal, transverse] = source;
    words.transfer.previous.order == source
        && words.transfer.source_order == source
        && words.transfer.source_surviving == source
        && words.transfer.target_order == target
        && words.transfer.target_surviving == [poloidal.min(target[0]), transverse.min(target[1])]
        && words.successor.order == target
}

fn transferred_source_matches(words: &TrialWords) -> bool {
    words.successor.start == words.transfer.endpoint_time
        && words.successor.source_poloidal == words.transfer.retained_poloidal
        && words.successor.source_transverse == words.transfer.retained_transverse
        && words.successor.source_height == words.transfer.retained_height
}

fn validate_pair(
    candidate: &Trial<'_>,
    hold: &Trial<'_>,
    source: &Operator,
    target: &Operator,
    boundary: usize,
    (point, depth): ProbeSite,
) -> io::Result<()> {
    let parameters = source.parameters();
    if candidate.site != hold.site
        || candidate.site.parameters() != parameters
        || candidate.site.point() != point
        || candidate.site.depth().bits() != depth.to_bits()
    {
        return Err(io::Error::other(
            "scan probes do not share the prescribed site",
        ));
    }
    let steps = boundary as u64;
    let source_order = order_words(source.order());
    let target_order = order_words(target.order());
    let loads = [boundary - 1, boundary, boundary + 1].map(traction_at);
    for (mode, (candidate, hold)) in candidate.words.iter().zip(&hold.words).enumerate() {
        let [before_load, join_load, after_load] = loads.map(|load| load_words(load[mode]));
        for (candidate, hold) in candidate.iter().zip(hold) {
            let previous = &candidate.transfer.previous;
            if *previous != hold.transfer.previous
                || !cell_inputs_match(
                    previous,
                    boundary - 1,
                    parameters.bits(),
                    [before_load, join_load],
                )
                || !orders_match(candidate, source_order, target_order)
                || !orders_match(hold, source_order, source_order)
                || candidate.transfer.steps != steps
                || hold.transfer.steps != steps
                || candidate.transfer.endpoint_time != previous.stage_times[1]
                || hold.transfer.endpoint_time != previous.stage_times[1]
            {
                return Err(io::Error::other(
                    "scan trials lack a common untouched predecessor",
                ));
            }
            if !transferred_source_matches(candidate)
                || !transferred_source_matches(hold)
                || !cell_inputs_match(
                    &candidate.successor,
                    boundary,
                    parameters.bits(),
                    [join_load, after_load],
                )
                || !cell_inputs_match(
                    &hold.successor,
                    boundary,
                    parameters.bits(),
                    [join_load, after_load],
                )
                || candidate.successor.stage_times != hold.successor.stage_times
            {
                return Err(io::Error::other(
                    "scan successors have different transferred source or forcing words",
                ));
            }
        }
    }
    Ok(())
}

struct ScanRow {
    boundary: usize,
    cameras: [[CameraReport; 2]; 2],
    pressure: DifferenceInterval,
    curl: [DifferenceInterval; 3],
}

impl ScanRow {
    fn quantities(&self) -> [&DifferenceInterval; 4] {
        let [x, y, z] = &self.curl;
        [&self.pressure, x, y, z]
    }

    fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        write!(writer, "{},{}", self.boundary, boundary_time(self.boundary))?;
        for report in self.cameras.iter().flatten() {
            write!(writer, ",{},{:?}", report.upper_q32, report.decision)?;
        }
        for ((_, _, denominator), interval) in QUANTITIES.into_iter().zip(self.quantities()) {
            let [lower, upper] = interval.outward_words(PROBE_POINT_FRACTIONAL_BITS);
            write!(
                writer,
                ",{lower},{upper},{}",
                interval.decision(&tolerance(denominator))
            )?;
        }
        writeln!(writer)
    }
}

pub(super) struct MatchedTrials<'o> {
    candidate: Box<Trial<'o>>,
    hold: Box<Trial<'o>>,
    depth: VorticityDepth,
}

impl<'o> MatchedTrials<'o> {
    #[cfg(test)]
    pub(super) fn new(
        source: &'o Operator,
        target: &'o Operator,
        boundary: usize,
        masks: Option<Masks>,
    ) -> io::Result<Self> {
        Self::new_at(source, target, boundary, masks, PRESSURE_SITE, 0)
    }

    fn new_at(
        source: &'o Operator,
        target: &'o Operator,
        boundary: usize,
        masks: Option<Masks>,
        site: ProbeSite,
        follow: usize,
    ) -> io::Result<Self> {
        let [candidate_readout, hold_readout] = match masks {
            Some(masks) => [TrialReadout::ScanCandidate(masks), TrialReadout::ScanHold],
            None => [TrialReadout::CurlOnly, TrialReadout::CurlOnly],
        };
        let candidate = run_trial(source, target, boundary, candidate_readout, site, follow)?;
        let hold = run_trial(source, source, boundary, hold_readout, site, follow)?;
        validate_pair(&candidate, &hold, source, target, boundary, site)?;
        let depth = checked(
            "admit scan curl depth",
            VorticityDepth::from_bits(candidate.site.depth().bits()),
        )?;
        Ok(Self {
            candidate,
            hold,
            depth,
        })
    }

    pub(super) fn successors(&self) -> [&Receipt<'o>; 2] {
        [&self.candidate.successor, &self.hold.successor]
    }

    pub(super) fn curl_at(&mut self, time: CellLocalTime) -> io::Result<ModalCurlDifference> {
        self.curl_at_depth(self.depth, time)
    }

    pub(super) fn curl_at_depth(
        &mut self,
        depth: VorticityDepth,
        time: CellLocalTime,
    ) -> io::Result<ModalCurlDifference> {
        receipt_curl_difference(
            (&self.candidate.successor, &mut self.candidate.budget),
            (&self.hold.successor, &mut self.hold.budget),
            depth,
            time,
        )
    }

    fn vorticity_at_depth(
        &mut self,
        depth: VorticityDepth,
        time: CellLocalTime,
    ) -> io::Result<[Vorticity<'_, 'o>; 2]> {
        receipt_curl_pair(
            (&self.candidate.successor, &mut self.candidate.budget),
            (&self.hold.successor, &mut self.hold.budget),
            depth,
            time,
        )
    }

    fn scan_row(
        self,
        boundary: usize,
        start: &ModalCurlDifference,
        phases: &PhaseBox,
    ) -> io::Result<ScanRow> {
        // Both jumps subtract the same source pressure at end-left. Subtracting
        // the hold jump therefore encloses the difference at start-right.
        let candidate = self
            .candidate
            .pressure_jump_q64
            .expect("scan measures candidate pressure");
        let hold = self
            .hold
            .pressure_jump_q64
            .expect("scan measures hold pressure");
        let pressure = pressure_jump_difference(candidate.each_ref(), hold.each_ref())?;
        Ok(ScanRow {
            boundary,
            cameras: self
                .candidate
                .cameras
                .expect("scan uses the two camera masks"),
            pressure,
            curl: start.each_ref().map(|axis| point_interval(axis, phases)),
        })
    }
}

pub(super) struct ScanReport {
    orders: [VerticalOrder; 2],
    masks: Masks,
    rows: Vec<ScanRow>,
}

pub(super) struct HandoffReports {
    pub(super) scan: Option<ScanReport>,
    pub(super) cell_curl: Option<CellCurlReport>,
    pub(super) volume_curl: Option<VolumeCurlReport>,
    pub(super) stretching: Option<StretchingReport>,
    pub(super) cell_stretching: Option<CellStretchingReport>,
    pub(super) transport_balance: Option<TransportBalanceReport>,
    pub(super) projected_convection: Option<ProjectedConvectionReport>,
    pub(super) convection_continuation: Option<ConvectionContinuationReport>,
    pub(super) moving_graph_kinematics: Option<MovingGraphReport>,
    pub(super) moving_graph_stress: Option<MovingGraphStressReport>,
    pub(super) moving_graph_kinetic_energy: Option<MovingGraphKineticEnergyReport>,
    pub(super) moving_graph_mechanical_energy: Option<MovingGraphMechanicalEnergyReport>,
    pub(super) moving_graph_wind_impulse: Option<MovingGraphWindImpulseReport>,
}

#[derive(Default)]
pub(super) struct GraphHandoffReports {
    pub(super) height_update: Option<HeightUpdateReport>,
    pub(super) reciprocal: Option<ReciprocalGraphReport>,
    pub(super) velocity_memory: Option<Box<VelocityMemoryReport>>,
    wet_volume: Option<Box<WetVolumeReport>>,
}

impl GraphHandoffReports {
    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        if let Some(height) = &self.height_update {
            height.write(writer)?;
        }
        if let Some(reciprocal) = &self.reciprocal {
            reciprocal.write(writer)?;
        }
        if let Some(memory) = &self.velocity_memory {
            memory.write(writer)?;
        }
        if let Some(wet) = &self.wet_volume {
            wet.write(writer)?;
        }
        Ok(())
    }
}

pub(super) fn graph_handoff(
    source: &Operator,
    target: &Operator,
    options: Options,
) -> io::Result<GraphHandoffReports> {
    let following =
        options.moving_graph_height_update || options.reciprocal_graph || options.velocity_memory;
    if !following && options.wet_detail.is_none() {
        return Ok(GraphHandoffReports::default());
    }
    let follow = match options.wet_detail {
        Some(wet_volume::Detail::RampTail(_)) => 3,
        Some(wet_volume::Detail::Following(..)) => 1,
        _ => usize::from(following),
    };
    let trials = MatchedTrials::new_at(source, target, JOIN_CELL, None, PRESSURE_SITE, follow)?;
    let wet_volume = options
        .wet_detail
        .map(|detail| {
            let request = detail.map_next(|i, ()| {
                [&trials.candidate, &trials.hold].map(|arm| arm.following[i].as_ref())
            });
            wet_volume::run(trials.successors(), request).map(Box::new)
        })
        .transpose()?;
    if !following {
        return Ok(GraphHandoffReports {
            wet_volume,
            ..Default::default()
        });
    }
    let cells = [&trials.candidate, &trials.hold]
        .map(|trial| (&trial.successor, trial.following[0].as_ref()));
    let height = options
        .moving_graph_height_update
        .then(|| HeightUpdateReport::measure(JOIN_CELL, source.order(), cells))
        .transpose()?;
    let reciprocal = options
        .reciprocal_graph
        .then(|| reciprocal_graph::run(cells))
        .transpose()?;
    let velocity_memory = options
        .velocity_memory
        .then(|| velocity_memory::run(cells))
        .transpose()?
        .map(Box::new);
    Ok(GraphHandoffReports {
        height_update: height,
        reciprocal,
        velocity_memory,
        wet_volume,
    })
}

pub(super) fn feedback(source: &Operator, target: &Operator) -> io::Result<FeedbackReport> {
    let follow = CELLS - JOIN_CELL - 1;
    let trials = MatchedTrials::new_at(source, target, JOIN_CELL, None, PRESSURE_SITE, follow)?;
    FeedbackReport::measure(
        JOIN_CELL,
        [&trials.candidate.successor, &trials.hold.successor],
        [&trials.candidate.following, &trials.hold.following],
    )
}

pub(super) fn run(
    source: &Operator,
    target: &Operator,
    options: Options,
) -> io::Result<HandoffReports> {
    let orders = [source.order(), target.order()];
    let masks = options
        .handoff_scan
        .then_some([options.before_mask, options.after_mask]);
    let mut scan = masks.map(|masks| ScanReport {
        orders,
        masks,
        rows: Vec::with_capacity(CELLS - 1),
    });
    let mut cell_curl = options.cell_curl.then(|| CellCurlReport::new(orders));
    let mut volume = options
        .volume_curl
        .then(|| (VolumeCurlRule::new(), VolumeCurlReport::new(orders)));
    let mut stretching = options.stretching.then(|| StretchingReport::new(orders));
    let mut cell_stretching = options
        .cell_stretching
        .then(|| CellStretchingReport::new(orders));
    let mut transport_balance = options
        .transport_balance
        .then(|| TransportBalanceReport::new(orders));
    let mut projected_convection = options
        .projected_convection
        .then(|| ProjectedConvectionReport::new(orders));
    let mut convection_continuation = options
        .convection_continuation
        .then(|| ConvectionContinuationReport::new(orders));
    let mut moving_graph_kinematics = options
        .moving_graph_kinematics
        .then(|| MovingGraphReport::new(orders));
    let mut moving_graph_stress = options
        .moving_graph_stress
        .then(|| MovingGraphStressReport::new(orders));
    let mut moving_graph_kinetic_energy = options
        .moving_graph_kinetic_energy
        .then(|| MovingGraphKineticEnergyReport::new(orders));
    let mut moving_graph_mechanical_energy = options
        .moving_graph_mechanical_energy
        .then(|| MovingGraphMechanicalEnergyReport::new(orders));
    let wind_wake =
        options.moving_graph_wind_impulse_wake || options.moving_graph_wind_impulse_wake_true_area;
    let wind_impulse = options.moving_graph_wind_impulse || wind_wake;
    let mut moving_graph_wind_impulse = wind_impulse.then(|| {
        MovingGraphWindImpulseReport::new(
            orders,
            options.moving_graph_wind_impulse,
            options.moving_graph_wind_impulse_wake,
            options.moving_graph_wind_impulse_wake_true_area,
        )
    });
    let phases = (masks.is_some() || options.cell_curl).then(|| phase_box(PRESSURE_POINT));
    let [start, middle, end] = time_nodes();
    let [middle_depth, top_depth] = [MIDDLE_DEPTH, TOP_DEPTH]
        .map(|depth| VorticityDepth::new(depth).expect("fixed endpoint report depths"));
    let one_cell_report = [
        (options.handoff_scan, "scan"),
        (options.cell_curl, "cell curl"),
        (options.volume_curl, "volume curl"),
        (options.stretching, "stretching"),
        (options.cell_stretching, "cell stretching"),
        (options.transport_balance, "transport balance"),
        (options.projected_convection, "projected convection"),
        (options.moving_graph_kinematics, "moving graph kinematics"),
        (options.moving_graph_stress, "moving graph stress"),
        (
            options.moving_graph_kinetic_energy,
            "moving graph kinetic energy",
        ),
        (
            options.moving_graph_mechanical_energy,
            "moving graph mechanical energy",
        ),
        (
            options.moving_graph_wind_impulse,
            "moving graph wind impulse",
        ),
        (
            options.moving_graph_wind_impulse_wake,
            "moving graph wind impulse wake",
        ),
        (
            options.moving_graph_wind_impulse_wake_true_area,
            "true-area moving graph wind impulse wake",
        ),
    ]
    .into_iter()
    .find_map(|(requested, name)| requested.then_some(name));
    let context = one_cell_report.unwrap_or("convection continuation");
    let last_boundary = if one_cell_report.is_some() {
        CELLS - 1
    } else {
        CELLS - 2
    };
    for boundary in 1..=last_boundary {
        let result = (|| -> io::Result<()> {
            let next_cell = boundary + 1 < CELLS;
            let follow = if wind_wake {
                CELLS - boundary - 1
            } else {
                usize::from(options.convection_continuation && next_cell)
            };
            let mut trials =
                MatchedTrials::new_at(source, target, boundary, masks, PRESSURE_SITE, follow)?;
            if let Some(report) = &mut moving_graph_kinematics {
                report.compare(
                    boundary,
                    [&trials.candidate.successor, &trials.hold.successor],
                )?;
            }
            if let Some(report) = &mut moving_graph_stress {
                report.compare(
                    boundary,
                    [&trials.candidate.successor, &trials.hold.successor],
                );
            }
            if moving_graph_kinetic_energy.is_some() || moving_graph_mechanical_energy.is_some() {
                let receipts = [&trials.candidate.successor, &trials.hold.successor];
                let endpoints = MeasuredKineticEndpoint::compare(receipts)?;
                if let Some(report) = &mut moving_graph_kinetic_energy {
                    report.push(boundary, &endpoints);
                }
                if let Some(report) = &mut moving_graph_mechanical_energy {
                    report.compare(boundary, &endpoints)?;
                }
            }
            if let Some(report) = &mut moving_graph_wind_impulse {
                report.compare(
                    boundary,
                    [&trials.candidate.successor, &trials.hold.successor],
                    [&trials.candidate.following, &trials.hold.following],
                )?;
            }
            if let Some(report) = &mut convection_continuation
                && next_cell
            {
                let arms = [&trials.candidate, &trials.hold];
                report.compare(
                    boundary,
                    arms.map(|trial| &trial.successor),
                    arms.map(|trial| {
                        trial
                            .following
                            .first()
                            .expect("scheduled following cell")
                            .as_ref()
                    }),
                )?;
            }
            let mut middle_end_curl = None;
            let mut top_end_curl = None;
            let mut cell_stretching_row = None;
            let read_top = options.transport_balance || options.projected_convection;
            let read_middle = options.stretching || (options.cell_stretching && !read_top);
            for (depth, enabled, cached) in [
                (middle_depth, read_middle, &mut middle_end_curl),
                (top_depth, read_top, &mut top_end_curl),
            ] {
                if !enabled {
                    continue;
                }
                let [candidate, hold] = trials.vorticity_at_depth(depth, end)?;
                let readings = [&candidate, &hold];
                if let Some(report) = &mut stretching
                    && depth == middle_depth
                {
                    report.rows.push(StretchingRow::compare(boundary, readings));
                }
                if options.cell_stretching {
                    cell_stretching_row
                        .get_or_insert_with(|| CellStretchingRow::compare(boundary, readings));
                }
                if depth == top_depth {
                    if let Some(report) = &mut transport_balance {
                        let reused_column = cell_stretching_row
                            .as_ref()
                            .map(CellStretchingRow::end_column);
                        report.rows.push(TransportBalanceRow::compare(
                            boundary,
                            readings,
                            reused_column,
                        ));
                    }
                    if let Some(report) = &mut projected_convection {
                        report
                            .rows
                            .push(ProjectedConvectionRow::compare(boundary, readings)?);
                    }
                }
                if options.volume_curl || (options.cell_curl && depth == middle_depth) {
                    *cached = Some(modal_curl_difference(&candidate, &hold)?);
                }
            }
            if let Some((report, row)) = cell_stretching.as_mut().zip(cell_stretching_row) {
                report.rows.push(row);
            }
            let volume_nodes = volume
                .as_mut()
                .map(|(rule, report)| {
                    let (row, nodes) = rule.measure(boundary, |depth, time| {
                        if time == end {
                            if depth == middle_depth
                                && let Some(curl) = middle_end_curl.take()
                            {
                                return Ok(curl);
                            }
                            if depth == top_depth
                                && let Some(curl) = top_end_curl.take()
                            {
                                return Ok(curl);
                            }
                        }
                        trials.curl_at_depth(depth, time)
                    })?;
                    report.rows.push(row);
                    Ok::<_, io::Error>(nodes)
                })
                .transpose()?;

            if let Some(phases) = &phases {
                let start_sample;
                let initial = match &volume_nodes {
                    Some(nodes) => &nodes[0],
                    None => {
                        start_sample = trials.curl_at(start)?;
                        &start_sample
                    }
                };
                if let Some(cell_curl) = &mut cell_curl {
                    let later_samples;
                    let nodes = match &volume_nodes {
                        Some(nodes) => nodes.each_ref(),
                        None => {
                            let middle_curl = trials.curl_at(middle)?;
                            let end_curl = match middle_end_curl.take() {
                                Some(curl) => curl,
                                None => trials.curl_at(end)?,
                            };
                            later_samples = [middle_curl, end_curl];
                            [initial, &later_samples[0], &later_samples[1]]
                        }
                    };
                    cell_curl
                        .rows
                        .push(CellCurlRow::compare(boundary, nodes, phases));
                }
                if let Some(scan) = &mut scan {
                    scan.rows.push(trials.scan_row(boundary, initial, phases)?);
                }
            }
            Ok(())
        })();
        result.map_err(|error| {
            io::Error::other(format!("{context} boundary {boundary} ({error})"))
        })?;
    }
    Ok(HandoffReports {
        scan,
        cell_curl,
        volume_curl: volume.map(|(_, report)| report),
        stretching,
        cell_stretching,
        transport_balance,
        projected_convection,
        convection_continuation,
        moving_graph_kinematics,
        moving_graph_stress,
        moving_graph_kinetic_energy,
        moving_graph_mechanical_energy,
        moving_graph_wind_impulse,
    })
}

fn write_sample(writer: &mut impl Write, sample: Option<usize>) -> io::Result<()> {
    match sample {
        Some(boundary) => write!(writer, ",{boundary},{}", boundary_time(boundary)),
        None => write!(writer, ",none,none"),
    }
}

impl ScanReport {
    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let [source, target] = self.orders;
        let [sp, st] = order_words(source);
        let [tp, tt] = order_words(target);
        let [before_mask, after_mask] = self.masks;
        writeln!(writer)?;
        writeln!(writer, "Matched single-handoff scan")?;
        writeln!(
            writer,
            "For each boundary, two independent trials start from rest at t=0 in order {sp}/{st}. The candidate transfers to {tp}/{tt} and the control hands off in {sp}/{st}. Both use the same prescribed ramp through the successor."
        )?;
        writeln!(
            writer,
            "Each row samples one boundary at successor start-right (theta=0) and uses its common predecessor at end-left for camera context."
        )?;
        writeln!(
            writer,
            "Camera bounds use before-mask {:?} at end-left and after-mask {:?} at candidate start-right. Full covers one period per axis. Quarter covers the centered square from 1/4 to 3/4 turns in each direction.",
            before_mask.retained(),
            after_mask.retained(),
        )?;
        writeln!(
            writer,
            "Camera upper bounds on |mean(n_z full) - mean(n_z retained)| and the tolerance {CAMERA_TOLERANCE_Q32} use Q32 units of 2^-32. Unresolved means the upper bound leaves certification open."
        )?;
        writeln!(
            writer,
            "Signed pressure and Cartesian curl in the finite reference slab are candidate minus hold at (1/8, 3/8) turns and normalized depth 1/2. Subtracting the authenticated pressure jumps cancels their common predecessor. Curl uses the source-qualified receipt modes."
        )?;
        writeln!(
            writer,
            "The absolute tolerance is 1/{PRESSURE_TOLERANCE_DENOMINATOR} Pa for pressure and 1/{CURL_TOLERANCE_DENOMINATOR} s^-1 for each curl component. Divide the outward Q64 interval endpoints by 2^64."
        )?;
        write!(writer, "boundary,time_s")?;
        for side in ["end_left", "start_right"] {
            for (camera, _) in CAMERAS {
                write!(
                    writer,
                    ",{camera}_{side}_upper_q32,{camera}_{side}_decision"
                )?;
            }
        }
        for (quantity, unit, _) in QUANTITIES {
            write!(
                writer,
                ",{quantity}_lower_q64_{unit},{quantity}_upper_q64_{unit},{quantity}_decision"
            )?;
        }
        writeln!(writer)?;
        for row in &self.rows {
            row.write(writer)?;
        }

        writeln!(writer, "First sampled unresolved start-right camera bound")?;
        writeln!(
            writer,
            "camera,first_uncertified_boundary,first_uncertified_time_s"
        )?;
        for (index, (camera, _)) in CAMERAS.into_iter().enumerate() {
            let first = self.rows.iter().find(|row| {
                row.cameras[1][index].decision == CameraMeanNzOmissionDecision::Unresolved
            });
            write!(writer, "{camera}")?;
            write_sample(writer, first.map(|row| row.boundary))?;
            writeln!(writer)?;
        }
        writeln!(
            writer,
            "First sampled proven physical exceedance and first unresolved sample before it, or across the scan if there is no proven exceedance"
        )?;
        writeln!(
            writer,
            "quantity,first_proven_boundary,first_proven_time_s,first_unresolved_boundary,first_unresolved_time_s"
        )?;
        for (index, (quantity, _, denominator)) in QUANTITIES.into_iter().enumerate() {
            let tolerance = tolerance(denominator);
            let samples = self
                .rows
                .iter()
                .map(|row| (row.boundary, row.quantities()[index].decision(&tolerance)));
            let (proven, unresolved) = first_exceedance(samples);
            write!(writer, "{quantity}")?;
            write_sample(writer, proven)?;
            write_sample(writer, unresolved)?;
            writeln!(writer)?;
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "handoff_scan/tests.rs"]
mod tests;
