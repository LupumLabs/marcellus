//! Pressure-driven short-wave velocity on B4 and its effect on a matched B5.

use super::{
    ARMS, Clock, Matrix, Problem, State, TraceInterval, advance,
    assembly::{self, Geometry, Slab, TraceCheck, check_flat_replay, height_band},
    certificate::{self, Certificate},
    decision::{Decision, HEIGHT_TOLERANCE_FM},
    invalid, velocity_descriptor, velocity_dual,
};
use crate::{JOIN_CELL, order_words, projected_convection::validate_receipt_join};
use navier::free_surface::response::{Receipt, VerticalOrder, WAVES};
use num_rational::BigRational as Q;
use std::{
    array::from_fn,
    io::{self, Write},
};

#[path = "velocity_memory/metrics.rs"]
mod metrics;
#[cfg(test)]
#[path = "velocity_memory/tests.rs"]
mod tests;

use metrics::{AddedVelocity, Interval, Norms, stage_superposition};

struct Chart {
    graph_pairs: usize,
    height_pairs: usize,
    axes: [u32; 2],
    wet_depth: f64,
}

impl Chart {
    fn new(graph_pairs: usize, problem: &Problem, geometry: &Geometry<'_>) -> Self {
        Self {
            graph_pairs,
            height_pairs: problem.waves.len(),
            axes: from_fn(|axis| {
                problem
                    .waves
                    .iter()
                    .map(|wave| wave[axis].unsigned_abs())
                    .max()
                    .unwrap_or(0)
            }),
            wet_depth: geometry.wet_depth,
        }
    }
}

struct Measured {
    certificate: Certificate,
    source: Norms,
    endpoint: Norms,
}

struct Comparison {
    prediction: velocity_dual::Prediction,
    primal: [[i64; 2]; 2],
    added_pair_origin: [i64; 2],
}

struct B4 {
    problem: Problem,
    flat: Matrix<Q>,
    endpoint: State,
    report: B4Report,
}

struct B4Report {
    chart: Chart,
    retained: Certificate,
    enriched: Measured,
    comparison: Comparison,
    added_pressure_acceleration: Interval,
}

struct B5 {
    chart: Chart,
    carry: Measured,
    reset: Measured,
    homogeneous: Measured,
    comparison: Comparison,
    single_wave: [velocity_dual::Prediction; 2],
    superposition_error_upper: Q,
}

struct Arm {
    order: VerticalOrder,
    velocity_rows: [usize; 2],
    clocks: [Clock; 2],
    b4: B4Report,
    b5: B5,
}

fn same_words(left: &[f64], right: &[f64]) -> bool {
    left.iter()
        .map(|x| x.to_bits())
        .eq(right.iter().map(|x| x.to_bits()))
}

fn added_height(
    problem: &Problem,
    endpoint: &State,
    cert: &Certificate,
) -> [certificate::Observation; 2] {
    let (mut waves, mut height, mut restoring) = (Vec::new(), Vec::new(), Vec::new());
    for (i, &[x, y]) in problem.waves.iter().enumerate() {
        if velocity_descriptor::added_velocity_wave(x, y) {
            waves.push([x, y]);
            let rows = 2 * i..2 * i + 2;
            height.extend(
                endpoint.height[rows.clone()]
                    .iter()
                    .map(|v| crate::stretching::word_ratio(v.to_bits())),
            );
            restoring.extend_from_slice(&problem.restoring[rows]);
        }
    }
    certificate::observer_bounds(
        &waves,
        &restoring,
        &height,
        &cert.endpoint_energy_radius_upper.pow(2),
    )
}

fn require_square_null(square: &certificate::Observation) -> io::Result<()> {
    if square.lower != Q::ZERO || square.upper != Q::ZERO {
        return Err(invalid(
            "added velocity waves must have exactly zero centered square weight",
        ));
    }
    Ok(())
}

fn measure_b4(
    cell: &Receipt<'_>,
    retained_slab: &Slab,
    slab: &Slab,
    retained: usize,
) -> io::Result<B4> {
    let recorded = retained_slab.receipt_state(cell.source(), WAVES.len());
    let geometry = Geometry::new(&WAVES, &recorded.height, slab.depth())?;
    let retained_support = retained_slab.support(&geometry)?;
    let enriched_support = slab.support(&geometry)?;
    let waves = height_band(&WAVES, &[&retained_support, &enriched_support])?;
    let source = slab.receipt_state(cell.source(), waves.len());
    let retained_source = retained_slab.receipt_state(cell.source(), waves.len());
    if !same_words(&source.height, &retained_source.height)
        || !same_words(&source.velocity[..retained], &retained_source.velocity)
        || source.velocity[retained..].iter().any(|&x| x != 0.0)
        || source.height[2 * WAVES.len()..].iter().any(|&x| x != 0.0)
    {
        return Err(invalid(
            "B4 enrichment must share the source and start at zero added motion",
        ));
    }

    let (retained_problem, _) = retained_slab.problem(cell, waves.clone())?;
    let (problem, flat) = slab.problem(cell, waves)?;
    check_flat_replay(cell, slab, &problem, &flat)?;
    let trace = slab.trace(
        &geometry,
        &problem.waves,
        &enriched_support,
        TraceCheck::Cartesian,
    )?;
    // Restrict the one physical trace to the retained columns. Its extra
    // rows remain in both height spaces, even where the old rate is zero.
    let retained_trace: Matrix<_> = trace.iter().map(|row| row[..retained].to_vec()).collect();
    for (&wave, rows) in problem.waves.iter().zip(retained_trace.as_chunks::<2>().0) {
        if !retained_support.contains(&wave) && rows.iter().flatten().any(|entry| !entry.is_zero())
        {
            return Err(invalid(
                "B4 retained trace escaped its own finite height support",
            ));
        }
    }
    let retained_step = advance::solve(&retained_problem, &retained_source, retained_trace)?;
    let prepared = advance::Prepared::new(&problem, &trace)?;
    let (prediction, retained_certificate) = velocity_dual::b4(
        &retained_problem,
        &retained_source,
        &retained_step,
        &prepared,
    )?;
    let stages = prepared.solve(&source, &problem.wind)?;
    let audit = certificate::Audit::new(&problem, &trace)?;
    let certificate = audit.verify(&source, &stages, &problem.wind)?;
    let primal = prediction.check_difference(&certificate, &retained_certificate)?;
    let [enriched_point, enriched_square] = added_height(&problem, &stages[1], &certificate);
    let [retained_point, retained_square] = added_height(
        &retained_problem,
        &retained_step.stages[1],
        &retained_certificate,
    );
    require_square_null(&enriched_square)?;
    require_square_null(&retained_square)?;
    let added_pair_origin = certificate::difference_femtometres(&enriched_point, &retained_point)?;

    let added = AddedVelocity::new(slab, &audit, retained)?;
    let pressure = added.pressure_acceleration(&problem, &trace, &source);
    if pressure.outward()?[0] <= 0.0 {
        return Err(invalid(
            "B4 source pressure acceleration on the added velocity waves was not resolved",
        ));
    }
    let enriched = Measured {
        source: added.norms(&source, &Q::ZERO),
        endpoint: added.norms(&stages[1], &certificate.endpoint_energy_radius_upper),
        certificate,
    };
    let [_, endpoint] = stages;
    Ok(B4 {
        report: B4Report {
            chart: Chart::new(WAVES.len(), &problem, &geometry),
            retained: retained_certificate,
            enriched,
            comparison: Comparison {
                prediction,
                primal,
                added_pair_origin,
            },
            added_pressure_acceleration: pressure,
        },
        problem,
        flat,
        endpoint,
    })
}

fn reset_sources(slab: &Slab, carry: &State, mask: [bool; 2]) -> (State, State) {
    let mut reset = carry.clone();
    let mut difference = State {
        velocity: vec![0.0; carry.velocity.len()],
        height: vec![0.0; carry.height.len()],
    };
    for (i, [x, y]) in slab.row_waves().enumerate() {
        if !velocity_descriptor::keep_velocity_pair(x, y, mask[0], mask[1]) {
            difference.velocity[i] = carry.velocity[i];
            reset.velocity[i] = 0.0;
        }
    }
    (reset, difference)
}

fn measure_b5(cell: &Receipt<'_>, slab: &Slab, retained: usize, b4: &B4) -> io::Result<B5> {
    let incoming = &b4.problem.waves;
    let geometry = Geometry::new(incoming, &b4.endpoint.height, slab.depth())?;
    let support = slab.support(&geometry)?;
    let (problem, flat) = slab.problem(cell, height_band(incoming, &[&support])?)?;
    if problem.mass != b4.problem.mass
        || problem.viscosity != b4.problem.viscosity
        || problem.duration != b4.problem.duration
        || problem.restoring[..b4.problem.restoring.len()] != b4.problem.restoring
        || flat != b4.flat
        || problem
            .wind
            .iter()
            .any(|load| load[retained..].iter().any(|entry| *entry != Q::ZERO))
    {
        return Err(invalid(
            "B5 altered the reference forms, restoring law or added-wave wind",
        ));
    }
    check_flat_replay(cell, slab, &problem, &flat)?;
    let trace = slab.trace(
        &geometry,
        &problem.waves,
        &support,
        TraceCheck::CartesianAddedShapeZero,
    )?;
    let mut carry = b4.endpoint.clone();
    carry.height.resize(2 * problem.waves.len(), 0.0);
    let (reset, delta) = reset_sources(slab, &carry, [true, true]);
    if !same_words(&reset.height, &carry.height)
        || !same_words(&reset.velocity[..retained], &carry.velocity[..retained])
        || !same_words(&delta.velocity[retained..], &carry.velocity[retained..])
        || reset.velocity[retained..]
            .iter()
            .chain(&delta.velocity[..retained])
            .chain(&delta.height)
            .any(|&entry| entry != 0.0)
    {
        return Err(invalid("B5 reset must change only the added velocity rows"));
    }

    let prepared = advance::Prepared::new(&problem, &trace)?;
    let predictor = velocity_dual::B5::new(&prepared, retained)?;
    let (identical, empty) = reset_sources(slab, &carry, [false, false]);
    let empty_prediction = predictor.predict(&empty)?;
    if !same_words(&identical.velocity, &carry.velocity)
        || !same_words(&identical.height, &carry.height)
        || empty
            .velocity
            .iter()
            .chain(&empty.height)
            .any(|&entry| entry != 0.0)
        || empty_prediction
            .observers
            .iter()
            .any(|observer| observer.interval != [0, 0])
    {
        return Err(invalid(
            "an empty B5 reset must give identical sources and zero readings",
        ));
    }
    let prediction = predictor.predict(&delta)?;
    let [first, second] = [[true, false], [false, true]].map(|mask| {
        let (_, removed) = reset_sources(slab, &carry, mask);
        removed
    });
    if first
        .velocity
        .iter()
        .zip(&second.velocity)
        .zip(&delta.velocity)
        .any(|((&a, &b), &joint)| (a != 0.0 && b != 0.0) || a + b != joint)
    {
        return Err(invalid(
            "B5 single-wave inputs do not split the joint velocity reset",
        ));
    }
    let single_wave = [predictor.predict(&first)?, predictor.predict(&second)?];
    prediction.check_additivity([&single_wave[0], &single_wave[1]])?;

    let zero_wind = [
        vec![Q::ZERO; problem.mass.len()],
        vec![Q::ZERO; problem.mass.len()],
    ];
    let carry_stages = prepared.solve(&carry, &problem.wind)?;
    let reset_stages = prepared.solve(&reset, &problem.wind)?;
    let delta_stages = prepared.solve(&delta, &zero_wind)?;
    let audit = predictor.audit();
    let carry_cert = audit.verify(&carry, &carry_stages, &problem.wind)?;
    let reset_cert = audit.verify(&reset, &reset_stages, &problem.wind)?;
    let delta_cert = audit.verify(&delta, &delta_stages, &zero_wind)?;
    let primal = prediction.check_difference(&carry_cert, &reset_cert)?;
    prediction.check_homogeneous(&delta_cert)?;
    for (homogeneous, carry, reset) in [
        (&delta_cert.point, &carry_cert.point, &reset_cert.point),
        (&delta_cert.square, &carry_cert.square, &reset_cert.square),
    ] {
        if homogeneous.upper < &carry.lower - &reset.upper
            || homogeneous.lower > &carry.upper - &reset.lower
        {
            return Err(invalid(
                "B5 homogeneous observer enclosure disagrees with carry minus reset",
            ));
        }
    }
    let [added_point, added_square] = added_height(&problem, &delta_stages[1], &delta_cert);
    require_square_null(&added_square)?;
    let added_pair_origin = added_point.femtometres()?;
    let superposition_error_upper = stage_superposition(
        &problem,
        [&carry_stages, &reset_stages, &delta_stages],
        [&carry_cert, &reset_cert, &delta_cert].map(|cert| &cert.endpoint_energy_radius_upper),
    )?;
    let added = AddedVelocity::new(slab, audit, retained)?;
    let measure = |source: &State, stages: &[State; 2], certificate: Certificate| Measured {
        source: added.norms(source, &Q::ZERO),
        endpoint: added.norms(&stages[1], &certificate.endpoint_energy_radius_upper),
        certificate,
    };
    Ok(B5 {
        chart: Chart::new(incoming.len(), &problem, &geometry),
        carry: measure(&carry, &carry_stages, carry_cert),
        reset: measure(&reset, &reset_stages, reset_cert),
        homogeneous: measure(&delta, &delta_stages, delta_cert),
        comparison: Comparison {
            prediction,
            primal,
            added_pair_origin,
        },
        single_wave,
        superposition_error_upper,
    })
}

impl Arm {
    fn new(first: &Receipt<'_>, following: &Receipt<'_>) -> io::Result<Self> {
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
                "velocity memory requires the example's order 2/1 or 4/3",
            ));
        }
        let retained_slab = Slab::new(first);
        let slab = Slab::enriched(first);
        let [retained, enriched] = [retained_slab.row_waves().count(), slab.row_waves().count()];
        if slab
            .row_waves()
            .enumerate()
            .any(|(i, [x, y])| velocity_descriptor::added_velocity_wave(x, y) != (i >= retained))
        {
            return Err(invalid(
                "retained velocity rows must precede both added wave blocks",
            ));
        }
        let b4 = measure_b4(first, &retained_slab, &slab, retained)?;
        let b5 = measure_b5(following, &slab, retained, &b4)?;
        Ok(Self {
            order,
            velocity_rows: [retained, enriched],
            clocks,
            b4: b4.report,
            b5,
        })
    }
}

pub(crate) struct VelocityMemoryReport {
    arms: [Arm; 2],
}

pub(crate) fn run(receipts: [(&Receipt<'_>, &Receipt<'_>); 2]) -> io::Result<VelocityMemoryReport> {
    assembly::chart_checked()?;
    let [(candidate, candidate_next), (hold, hold_next)] = receipts;
    if candidate.operator().parameters().bits() != hold.operator().parameters().bits()
        || candidate
            .source()
            .iter()
            .zip(hold.source())
            .any(|(a, b)| !same_words(&a.height, &b.height))
    {
        return Err(invalid(
            "matched B4 receipts disagree on parameters or frozen height words",
        ));
    }
    let measure = |name, first, following| {
        Arm::new(first, following).map_err(|error| {
            io::Error::new(
                error.kind(),
                format!("velocity memory for {name} ({error})"),
            )
        })
    };
    Ok(VelocityMemoryReport {
        arms: [
            measure(ARMS[0], candidate, candidate_next)?,
            measure(ARMS[1], hold, hold_next)?,
        ],
    })
}

fn upper(value: &Q) -> io::Result<f64> {
    let upper = TraceInterval::rational(value)?.upper;
    Ok(if upper == 0.0 { 0.0 } else { upper.next_up() })
}

fn decision_name(decision: Decision) -> &'static str {
    match decision {
        Decision::WithinTolerance => "within_tolerance",
        Decision::ExceedsTolerance => "exceeds_tolerance",
        Decision::Inconclusive => "inconclusive",
        Decision::Invalid => "invalid",
    }
}

impl VelocityMemoryReport {
    pub(crate) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        writeln!(writer)?;
        writeln!(
            writer,
            "Reciprocal velocity enrichment on the added (1,4) and (2,4) pairs. B5 uses the complete stored enriched B4 height and freezes one wet graph. B5 bounds are conditional on that stored dyadic state."
        )?;
        writeln!(
            writer,
            "velocity_memory_system,arm,cell,poloidal_order,transverse_order,start_s,duration_s,stage1_s,stage2_s,retained_velocity_rows,enriched_velocity_rows,graph_pairs,height_pairs,max_nx,max_ny,wet_depth_lower_m"
        )?;
        writeln!(
            writer,
            "velocity_memory_stage,arm,cell,branch,residual_square_upper,endpoint_energy_radius_upper"
        )?;
        writeln!(
            writer,
            "velocity_memory_norm,arm,cell,branch,location,added_slab_speed_lower_m_s,added_slab_speed_upper_m_s,added_middepth_curl_lower_s_inv,added_middepth_curl_upper_s_inv"
        )?;
        writeln!(
            writer,
            "velocity_memory_observer,arm,cell,comparison,observer,dual_lower_fm,dual_upper_fm,primal_lower_fm,primal_upper_fm,tolerance_fm,decision,dual_residual_square_upper,dual_radius_upper_m,rhs_square_upper,source_error_square_upper,velocity_stage_rows"
        )?;
        writeln!(
            writer,
            "velocity_memory_added_height,arm,cell,comparison,origin_lower_fm,origin_upper_fm,square_lower_fm,square_upper_fm"
        )?;
        writeln!(
            writer,
            "velocity_memory_control,arm,flat_receipt_replay,cartesian_flux_B4,cartesian_flux_B5_added_shape_zero,added_wind,source_split_B5,empty_reset_B5,superposition_energy_error_upper,B4_added_source_pressure_accel_lower_m_s2,B4_added_source_pressure_accel_upper_m_s2"
        )?;
        for (arm_name, arm) in ARMS.into_iter().zip(&self.arms) {
            let [p, t] = order_words(arm.order);
            let [retained, enriched] = arm.velocity_rows;
            for (cell, clock, chart) in [
                ("B4", arm.clocks[0], &arm.b4.chart),
                ("B5", arm.clocks[1], &arm.b5.chart),
            ] {
                let Clock {
                    start,
                    duration,
                    stages: [stage1, stage2],
                } = clock;
                let Chart {
                    graph_pairs,
                    height_pairs,
                    axes: [nx, ny],
                    wet_depth,
                } = *chart;
                let wet = wet_depth.next_down();
                writeln!(
                    writer,
                    "velocity_memory_system,{arm_name},{cell},{p},{t},{start},{duration},{stage1},{stage2},{retained},{enriched},{graph_pairs},{height_pairs},{nx},{ny},{wet:.17e}"
                )?;
            }

            for (cell, branch, cert) in [
                ("B4", "retained", &arm.b4.retained),
                ("B4", "enriched", &arm.b4.enriched.certificate),
                ("B5", "carry", &arm.b5.carry.certificate),
                ("B5", "reset_both", &arm.b5.reset.certificate),
                ("B5", "homogeneous", &arm.b5.homogeneous.certificate),
            ] {
                let residual = upper(&cert.residual_square_upper)?;
                let radius = upper(&cert.endpoint_energy_radius_upper)?;
                writeln!(
                    writer,
                    "velocity_memory_stage,{arm_name},{cell},{branch},{residual:.17e},{radius:.17e}"
                )?;
            }
            for (cell, branch, measured) in [
                ("B4", "enriched", &arm.b4.enriched),
                ("B5", "carry", &arm.b5.carry),
                ("B5", "reset_both", &arm.b5.reset),
                ("B5", "homogeneous", &arm.b5.homogeneous),
            ] {
                for (location, norms) in [
                    ("source", &measured.source),
                    ("endpoint", &measured.endpoint),
                ] {
                    let [v0, v1] = norms.speed.outward()?;
                    let [c0, c1] = norms.curl.outward()?;
                    writeln!(
                        writer,
                        "velocity_memory_norm,{arm_name},{cell},{branch},{location},{v0:.17e},{v1:.17e},{c0:.17e},{c1:.17e}"
                    )?;
                }
            }

            let b4 = &arm.b4.comparison;
            let b5 = &arm.b5.comparison;
            let [first, second] = &arm.b5.single_wave;
            for (cell, comparison, prediction, primal) in [
                (
                    "B4",
                    "enriched_minus_retained",
                    &b4.prediction,
                    Some(b4.primal),
                ),
                ("B5", "carry_minus_reset_1_4", first, None),
                ("B5", "carry_minus_reset_2_4", second, None),
                (
                    "B5",
                    "carry_minus_reset_both",
                    &b5.prediction,
                    Some(b5.primal),
                ),
            ] {
                let rhs = upper(&prediction.rhs_square_upper)?;
                let source = upper(&prediction.source_error_square_upper)?;
                let rows = prediction.velocity_stage_rows;
                for (i, observer) in ["origin", "centered_L_over_4_square"]
                    .into_iter()
                    .enumerate()
                {
                    let outcome = &prediction.observers[i];
                    let [lo, hi] = outcome.interval;
                    let decision = decision_name(outcome.decision);
                    let residual = upper(&outcome.dual_residual_square_upper)?;
                    let radius = upper(&outcome.radius_upper)?;
                    write!(
                        writer,
                        "velocity_memory_observer,{arm_name},{cell},{comparison},{observer},{lo},{hi},"
                    )?;
                    if let Some(primal) = primal {
                        let [lo, hi] = primal[i];
                        write!(writer, "{lo},{hi}")?;
                    } else {
                        write!(writer, ",")?;
                    }
                    writeln!(
                        writer,
                        ",{HEIGHT_TOLERANCE_FM},{decision},{residual:.17e},{radius:.17e},{rhs:.17e},{source:.17e},{rows}"
                    )?;
                }
            }
            for (cell, comparison, [lo, hi]) in [
                ("B4", "enriched_minus_retained", b4.added_pair_origin),
                ("B5", "carry_minus_reset_both", b5.added_pair_origin),
            ] {
                writeln!(
                    writer,
                    "velocity_memory_added_height,{arm_name},{cell},{comparison},{lo},{hi},0,0"
                )?;
            }
            let closure = upper(&arm.b5.superposition_error_upper)?;
            let [pressure_lo, pressure_hi] = arm.b4.added_pressure_acceleration.outward()?;
            writeln!(
                writer,
                "velocity_memory_control,{arm_name},passed,exact,exact,zero,exact,exact,{closure:.17e},{pressure_lo:.17e},{pressure_hi:.17e}"
            )?;
        }
        Ok(())
    }
}
