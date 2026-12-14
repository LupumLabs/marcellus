//! Two Radau advances with a physical frozen-graph trace and reciprocal pressure.

use crate::projected_convection::validate_receipt_join;
use crate::{DURATION, JOIN_CELL, boundary_time, order_words, traction_at};
use navier::free_surface::response::{Method, Receipt, VerticalOrder, WAVES};
use num_rational::BigRational as Q;
use std::io::{self, Write};

#[path = "reciprocal_graph/advance.rs"]
mod advance;
#[path = "reciprocal_graph/assembly.rs"]
mod assembly;
#[path = "reciprocal_graph/certificate.rs"]
mod certificate;
#[path = "reciprocal_graph/chart_moment.rs"]
mod chart_moment;
#[path = "reciprocal_graph/curl.rs"]
mod curl;
#[path = "reciprocal_graph/decision.rs"]
mod decision;
#[path = "reciprocal_graph/moving_decision.rs"]
mod moving_decision;
#[path = "reciprocal_graph/nonlinear_decision.rs"]
mod nonlinear_decision;
#[path = "reciprocal_graph/power_decision.rs"]
mod power_decision;
#[cfg(test)]
#[path = "reciprocal_graph/tests.rs"]
mod tests;
#[path = "reciprocal_graph/velocity_descriptor.rs"]
mod velocity_descriptor;
#[path = "reciprocal_graph/velocity_dual.rs"]
mod velocity_dual;
#[path = "reciprocal_graph/velocity_memory.rs"]
pub(crate) mod velocity_memory;
#[path = "reciprocal_graph/wet_descriptor.rs"]
mod wet_descriptor;
#[path = "reciprocal_graph/wet_volume.rs"]
pub(crate) mod wet_volume;

use assembly::{Geometry, Slab, TraceCheck, check_flat_replay, height_band};
use certificate::{Certificate, verify};
use decision::{Decision, HEIGHT_TOLERANCE_FM, classify};

type Matrix<T> = Vec<Vec<T>>;

#[derive(Clone, Copy, Debug, PartialEq)]
struct TraceInterval {
    lower: f64,
    upper: f64,
}

struct Problem {
    mass: Matrix<Q>,
    viscosity: Matrix<Q>,
    restoring: Vec<Q>,
    wind: [Vec<Q>; 2],
    waves: Vec<[i32; 2]>,
    duration: Q,
}

#[derive(Clone)]
struct State {
    velocity: Vec<f64>,
    height: Vec<f64>,
}

struct Step {
    trace: Matrix<TraceInterval>,
    stages: [State; 2],
}

const RETAINED_HEIGHT_ROWS: usize = 2 * WAVES.len();
const ARMS: [&str; 2] = ["candidate", "hold"];

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

impl From<certificate::Error> for io::Error {
    fn from(cause: certificate::Error) -> Self {
        Self::new(io::ErrorKind::InvalidData, cause)
    }
}

#[derive(Clone, Copy)]
struct Clock {
    start: f64,
    duration: f64,
    stages: [f64; 2],
}

impl Clock {
    fn check(cell: &Receipt<'_>, boundary: usize) -> io::Result<Self> {
        let start = boundary_time(boundary);
        if cell.method() != Method::RadauIIA
            || cell.start().to_bits() != start.to_bits()
            || cell.duration().to_bits() != DURATION.to_bits()
            || cell.stage_times() != [start + DURATION / 3.0, boundary_time(boundary + 1)]
        {
            return Err(invalid(
                "reciprocal graph requires the scheduled B4 and B5 Radau cells",
            ));
        }
        if *cell.start_load() != traction_at(boundary)
            || *cell.end_load() != traction_at(boundary + 1)
        {
            return Err(invalid(
                "reciprocal graph receipt does not carry the original ramp wind",
            ));
        }
        Ok(Self {
            start: cell.start(),
            duration: cell.duration(),
            stages: [cell.stage_times()[0], cell.stage_times()[1]],
        })
    }
}

struct MeasuredStep {
    certificate: Certificate,
    graph_pairs: usize,
    trace_pairs: usize,
    wet_depth: f64,
}

struct ArmReport {
    order: VerticalOrder,
    velocity_rows: usize,
    bands: [usize; 2],
    clocks: [Clock; 2],
    first: MeasuredStep,
    following: [MeasuredStep; 2],
    pressure_lower: f64,
    decisions: [ObserverDecision; 2],
}

struct ObserverDecision {
    interval: [i64; 2],
    decision: Decision,
}

impl ObserverDecision {
    fn new(
        full: &certificate::Observation,
        projected: &certificate::Observation,
    ) -> io::Result<Self> {
        let interval = certificate::difference_femtometres(full, projected)?;
        let decision = classify(interval[0], interval[1], HEIGHT_TOLERANCE_FM);
        if decision == Decision::Invalid {
            return Err(invalid("invalid observer tolerance interval"));
        }
        Ok(Self { interval, decision })
    }
}

impl ArmReport {
    fn measure(first: &Receipt<'_>, following: &Receipt<'_>) -> io::Result<Self> {
        let clocks = [
            Clock::check(first, JOIN_CELL)?,
            Clock::check(following, JOIN_CELL + 1)?,
        ];
        validate_receipt_join(first, following).map_err(|error| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("invalid B4/B5 receipt join ({error:?})"),
            )
        })?;
        let order = first.operator().order();
        if !assembly::allowed_order(order) {
            return Err(invalid(
                "reciprocal graph requires the example's order 2/1 or 4/3",
            ));
        }
        let slab = Slab::new(first);
        let initial = slab.receipt_state(first.source(), WAVES.len());
        let graph = Geometry::new(&WAVES, &initial.height, slab.depth())?;
        let support = graph.support(slab.degree)?;
        let waves = height_band(&WAVES, &[&support])?;
        let first_pairs = waves.len();
        let (first_problem, flat_first) = slab.problem(first, waves)?;
        check_flat_replay(first, &slab, &first_problem, &flat_first)?;
        let (first_candidate, first_measurement) = {
            let mut source = initial;
            source.height.resize(first_pairs * 2, 0.0);
            let trace = slab.trace(
                &graph,
                &first_problem.waves,
                &support,
                TraceCheck::Cartesian,
            )?;
            let step = advance::solve(&first_problem, &source, trace)?;
            let certificate = verify(&first_problem, &source, &step)?;
            let [_, candidate] = step.stages;
            (
                candidate,
                MeasuredStep {
                    certificate,
                    graph_pairs: WAVES.len(),
                    trace_pairs: support.len(),
                    wet_depth: graph.wet_depth,
                },
            )
        };
        let full_graph =
            Geometry::new(&first_problem.waves, &first_candidate.height, slab.depth())?;
        let projected_graph = Geometry::new(
            &WAVES,
            &first_candidate.height[..RETAINED_HEIGHT_ROWS],
            slab.depth(),
        )?;
        let full_support = full_graph.support(slab.degree)?;
        let projected_support = projected_graph.support(slab.degree)?;
        let waves = height_band(&first_problem.waves, &[&full_support, &projected_support])?;
        let following_pairs = waves.len();
        let (problem, flat_following) = slab.problem(following, waves)?;
        check_flat_replay(following, &slab, &problem, &flat_following)?;
        if problem.mass != first_problem.mass
            || problem.viscosity != first_problem.viscosity
            || problem.duration != first_problem.duration
            || problem.restoring[..first_problem.restoring.len()] != first_problem.restoring
            || flat_first != flat_following
        {
            return Err(invalid(
                "following cell changed the original slab or incoming pressure law",
            ));
        }

        // Both frozen charts advance the same complete dyadic endpoint from
        // B4. Only the chart used to assemble the shared trace is projected.
        let mut source = first_candidate;
        source.height.resize(following_pairs * 2, 0.0);
        let mut pressure_lower = 0.0;
        let mut measure = |geometry: &Geometry<'_>,
                           support: &_,
                           graph_pairs,
                           projected|
         -> io::Result<MeasuredStep> {
            let trace = slab.trace(geometry, &problem.waves, support, TraceCheck::FiniteSupport)?;
            if projected {
                pressure_lower =
                    advance::generated_pressure_lower(&problem, &source, &trace, first_pairs)?;
            }
            let step = advance::solve(&problem, &source, trace)?;
            if !advance::disconnected_heights_hold(&source, &step) {
                return Err(invalid(
                    "disconnected height rows changed during the following step",
                ));
            }
            let certificate = verify(&problem, &source, &step)?;
            Ok(MeasuredStep {
                certificate,
                graph_pairs,
                trace_pairs: support.len(),
                wet_depth: geometry.wet_depth,
            })
        };
        let projected = measure(&projected_graph, &projected_support, WAVES.len(), true)?;
        let full = measure(&full_graph, &full_support, first_pairs, false)?;
        let decisions = [
            ObserverDecision::new(&full.certificate.point, &projected.certificate.point)?,
            ObserverDecision::new(&full.certificate.square, &projected.certificate.square)?,
        ];
        Ok(Self {
            order,
            velocity_rows: source.velocity.len(),
            bands: [first_pairs, following_pairs],
            clocks,
            first: first_measurement,
            following: [full, projected],
            pressure_lower,
            decisions,
        })
    }
}

pub(crate) struct ReciprocalGraphReport {
    arms: Box<[ArmReport; 2]>,
}

pub(crate) fn run(
    receipts: [(&Receipt<'_>, &Receipt<'_>); 2],
) -> io::Result<ReciprocalGraphReport> {
    assembly::chart_checked()?;
    let [(candidate, candidate_next), (hold, hold_next)] = receipts;
    if candidate.operator().parameters().bits() != hold.operator().parameters().bits()
        || candidate
            .source()
            .iter()
            .zip(hold.source())
            .any(|(a, b)| a.height.map(f64::to_bits) != b.height.map(f64::to_bits))
    {
        return Err(invalid(
            "matched B4 receipts disagree on original parameters or frozen height words",
        ));
    }
    let measure = |name, first, following| {
        ArmReport::measure(first, following).map_err(|error| {
            io::Error::new(
                error.kind(),
                format!("reciprocal graph for {name} ({error})"),
            )
        })
    };
    Ok(ReciprocalGraphReport {
        arms: Box::new([
            measure(ARMS[0], candidate, candidate_next)?,
            measure(ARMS[1], hold, hold_next)?,
        ]),
    })
}

impl ReciprocalGraphReport {
    pub(crate) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        writeln!(writer)?;
        writeln!(
            writer,
            "Reciprocal frozen-graph Radau advances with original slab mass, viscosity, and affine lid wind."
        )?;
        writeln!(
            writer,
            "Both B5 charts start at the same stored dyadic B4 endpoint in each arm. Elevation intervals use femtometres. One nanometre is 1000000 femtometres."
        )?;
        writeln!(
            writer,
            "reciprocal_graph_step,arm,cell,graph,poloidal_order,transverse_order,start_s,duration_s,stage1_s,stage2_s,velocity_rows,graph_pairs,trace_support_pairs,height_band_pairs,wet_depth_lower_m,residual_norm_square_upper,endpoint_energy_radius_upper,origin_lower_fm,origin_upper_fm,origin_radius_upper_m,square_lower_fm,square_upper_fm,square_radius_upper_m"
        )?;
        let upper = |q| TraceInterval::rational(q).map(|bounds| bounds.upper.next_up());
        for (arm_name, arm) in ARMS.into_iter().zip(self.arms.iter()) {
            let [p, t] = order_words(arm.order);
            for (i, cell, graph, result) in [
                (0, "B4", "incoming", &arm.first),
                (1, "B5", "full", &arm.following[0]),
                (1, "B5", "projected", &arm.following[1]),
            ] {
                let Clock {
                    start,
                    duration,
                    stages: [stage1, stage2],
                } = arm.clocks[i];
                let [velocity_rows, band_pairs] = [arm.velocity_rows, arm.bands[i]];
                let wet = result.wet_depth.next_down();
                let certificate = &result.certificate;
                let residual = upper(&certificate.residual_square_upper)?;
                let radius = upper(&certificate.endpoint_energy_radius_upper)?;
                let [point_lo, point_hi] = certificate.point.femtometres()?;
                let [square_lo, square_hi] = certificate.square.femtometres()?;
                let point_radius = upper(&certificate.point.radius)?;
                let square_radius = upper(&certificate.square.radius)?;
                let [graph_pairs, trace_pairs] = [result.graph_pairs, result.trace_pairs];
                writeln!(
                    writer,
                    "reciprocal_graph_step,{arm_name},{cell},{graph},{p},{t},{start},{duration},{stage1},{stage2},{velocity_rows},{graph_pairs},{trace_pairs},{band_pairs},{wet:.17e},{residual:.17e},{radius:.17e},{point_lo},{point_hi},{point_radius:.17e},{square_lo},{square_hi},{square_radius:.17e}"
                )?;
            }
        }
        writeln!(
            writer,
            "reciprocal_graph_difference,arm,cell,observer,full_minus_projected_lower_fm,full_minus_projected_upper_fm,tolerance_fm,decision"
        )?;
        for (arm_name, arm) in ARMS.into_iter().zip(self.arms.iter()) {
            for (observer, outcome) in ["origin", "centered_L_over_4_square"]
                .into_iter()
                .zip(&arm.decisions)
            {
                let [lo, hi] = outcome.interval;
                let decision = match outcome.decision {
                    Decision::WithinTolerance => "within_tolerance",
                    Decision::ExceedsTolerance => "exceeds_tolerance",
                    Decision::Inconclusive => "inconclusive",
                    Decision::Invalid => "invalid",
                };
                writeln!(
                    writer,
                    "reciprocal_graph_difference,{arm_name},B5,{observer},{lo},{hi},{HEIGHT_TOLERANCE_FM},{decision}"
                )?;
            }
        }
        writeln!(
            writer,
            "reciprocal_graph_control,arm,flat_receipt_replay,cartesian_flux_agreement_B4,disconnected_height_rows_hold_B5,projected_generated_pressure_witness_lower"
        )?;
        for (arm_name, arm) in ARMS.into_iter().zip(self.arms.iter()) {
            let pressure = arm.pressure_lower.next_down().max(0.0);
            writeln!(
                writer,
                "reciprocal_graph_control,{arm_name},passed,exact,passed,{pressure:.17e}"
            )?;
        }
        Ok(())
    }
}
