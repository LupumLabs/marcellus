//! A wet Radau advance on two frozen charts from the same stored B4 endpoint.

use super::{
    Clock, ExactState, I, Ldl, Physical, Problem, SuccessorDetail, TraceInterval, advance,
    convection::{
        WeakRows, bounds::Bounds, convection_residual_square, solve_with_convection_words,
    },
    forms, height_intervals, invalid,
    kinetic_power::upper_decimal,
    map_matrix, moving, observer_bounds,
    readout::{HeightIntervals, write_height, write_nonnegative_interval},
    row_audit::{Audit, Rows},
    scaled_difference, state_rows,
};
use crate::{
    JOIN_CELL,
    handoff_scan::check_following_inputs,
    moving_graph_kinematics::spectrum::Wave,
    order_words,
    projected_convection::validate_receipt_join,
    reciprocal_graph::{
        State,
        assembly::{Geometry, Slab, height_band},
    },
};
use navier::free_surface::response::{Receipt, WAVES};
use num_rational::BigRational as Q;
use std::io::{self, Write};

#[path = "successor/expansion.rs"]
pub(super) mod expansion;
#[path = "successor/trace.rs"]
pub(super) mod trace;

use expansion::Primitives;

const CHARTS: [&str; 2] = ["held_b4", "updated_b5"];
const MAX_PICARD_SOLVES: usize = 8;

pub(super) struct Successor {
    arm: &'static str,
    order: [usize; 2],
    clock: Clock,
    pub(super) velocity_pairs: usize,
    velocity_stage_rows: usize,
    height_pairs: usize,
    charts: [Chart; 2],
    difference: Observers,
    mass_comparison_pivot_lower: Q,
    pub(super) moving: Option<moving::Report>,
}

struct Chart {
    pairs: usize,
    depth_lower: f64,
    maximum_primitive_tail: Q,
    solve: SolveCertificate,
    endpoint: Observers,
}

struct Observers {
    height: HeightIntervals,
    speed: I,
    curl: I,
}

pub(super) struct SolveCertificate {
    picard_solves: usize,
    pub(super) contraction: Q,
    pub(super) ball_radius: Q,
    pub(super) weighted_residual_square: Q,
    pub(super) candidate_distance_upper: Q,
    endpoint_radius: Q,
    candidate_advection_rms: [I; 2],
}

pub(super) struct SolvedChart {
    pub(super) mass: Rows,
    pub(super) strain: Rows,
    pub(super) mass_factor: Ldl,
    pub(super) stages: [State; 2],
    pub(super) state: ExactState,
    certificate: SolveCertificate,
    primitive_tail: Q,
}

impl SolvedChart {
    pub(super) fn source_replay(&self) -> &SolveCertificate {
        &self.certificate
    }

    pub(super) fn endpoint_radius(&self) -> &Q {
        &self.certificate.endpoint_radius
    }
}

#[derive(Clone, Copy)]
pub(super) enum Continuation<'a, 'o> {
    One(SuccessorDetail, &'a Receipt<'o>),
    RampTail([&'a Receipt<'o>; 3]),
}

pub(super) fn measure(
    arm: &'static str,
    b4: &Receipt<'_>,
    following: Continuation<'_, '_>,
    waves: &[Wave],
    carried: &super::convection::CertifiedEndpoint,
) -> io::Result<Successor> {
    let b5 = match following {
        Continuation::One(_, b5) | Continuation::RampTail([b5, _, _]) => b5,
    };
    Clock::check(b4, JOIN_CELL)?;
    let clock = Clock::check(b5, JOIN_CELL + 1)?;
    validate_receipt_join(b4, b5).map_err(|error| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("invalid B4/B5 receipt join ({error:?})"),
        )
    })?;
    let order = b5.operator().order();
    if !super::super::assembly::allowed_order(order) {
        return Err(invalid(
            "wet successor requires the example's order 2/1 or 4/3",
        ));
    }
    let slab = Slab::enriched(b5);
    let original = slab.receipt_state(b4.source(), WAVES.len());
    let held_geometry = Geometry::new(&WAVES, &original.height, slab.depth())?;
    let original_support = held_geometry.support(slab.degree)?;
    let enriched_support = slab.support(&held_geometry)?;
    if waves != height_band(&WAVES, &[&original_support, &enriched_support])? {
        return Err(invalid(
            "wet successor requires the entire B4 admitted height band",
        ));
    }
    let endpoint = &carried.words;
    let updated_geometry = Geometry::new(waves, &endpoint.height, slab.depth())?;
    let initial = match following {
        Continuation::One(SuccessorDetail::ChartHandoff, _) => None,
        Continuation::One(SuccessorDetail::MovingStages, _) => {
            Some(moving::Initial::Stored(endpoint))
        }
        Continuation::One(SuccessorDetail::SourceFamily, _) => {
            Some(moving::Initial::Certified(carried))
        }
        Continuation::RampTail([_, b6, b7]) => Some(moving::Initial::Continuing(
            carried,
            check_ramp_tail(b5, [b6, b7])?,
        )),
    };
    // The receipt supplies the B5 clock and true ramp wind. The stored
    // nonlinear B4 endpoint replaces its flat reference state in both solves.
    let (reference, _) = slab.problem(b5, waves.to_vec())?;
    let held = solve(&slab, &held_geometry, &reference, endpoint)?;
    let updated = solve(&slab, &updated_geometry, &reference, endpoint)?;
    let order = order_words(order);
    let moving = initial
        .map(|source| moving::measure(arm, order, clock, &slab, &reference, source, &updated))
        .transpose()?;

    let observe = |height: &[Q],
                   velocity: &[Q],
                   height_radius: &Q,
                   velocity_radius: &Q,
                   curl_radius: &Q,
                   physical: &Physical<'_>| {
        let height = height_intervals(&observer_bounds(
            waves,
            &reference.restoring,
            height,
            &height_radius.pow(2),
        ))?;
        let velocity: Vec<_> = velocity.iter().map(I::exact).collect();
        Ok::<_, io::Error>(Observers {
            height,
            speed: physical.speed(&velocity, velocity_radius),
            curl: physical.curl(&velocity, curl_radius),
        })
    };
    let held_physical = Physical::new(&slab, &held.mass, &held.strain)?;
    let updated_physical = Physical::new(&slab, &updated.mass, &updated.strain)?;
    let held_radius = held.endpoint_radius();
    let updated_radius = updated.endpoint_radius();
    let held_curl = held_radius * held_physical.curl_dual_upper(&held.mass_factor);
    let updated_curl = updated_radius * updated_physical.curl_dual_upper(&updated.mass_factor);
    let held_observers = observe(
        &held.state.height,
        &held.state.velocity,
        held_radius,
        held_radius,
        &held_curl,
        &held_physical,
    )?;
    let updated_observers = observe(
        &updated.state.height,
        &updated.state.velocity,
        updated_radius,
        updated_radius,
        &updated_curl,
        &updated_physical,
    )?;

    let comparison = Ldl::factor(&scaled_difference(&held.mass, &updated.mass, 2))
        .ok_or_else(|| invalid("wet successor lacks a comparison of held and updated masses"))?;
    let mass_comparison_pivot_lower = comparison.minimum_pivot_lower();
    let root_two = I::integer(2).sqrt_nonnegative().upper();
    let difference_of = |updated: &[Q], held: &[Q]| {
        updated
            .iter()
            .zip(held)
            .map(|(a, b)| a - b)
            .collect::<Vec<_>>()
    };
    let difference = observe(
        &difference_of(&updated.state.height, &held.state.height),
        &difference_of(&updated.state.velocity, &held.state.velocity),
        &(updated_radius + held_radius),
        &(updated_radius + root_two * held_radius),
        &(updated_curl + held_curl),
        &updated_physical,
    )?;

    let chart = |geometry: Geometry<'_>, result: SolvedChart, endpoint| Chart {
        pairs: geometry.waves().len(),
        depth_lower: geometry.wet_depth,
        maximum_primitive_tail: result.primitive_tail,
        solve: result.certificate,
        endpoint,
    };
    Ok(Successor {
        arm,
        order,
        clock,
        velocity_pairs: slab.velocity_waves().len(),
        velocity_stage_rows: 2 * slab.row_waves().count(),
        height_pairs: waves.len(),
        charts: [
            chart(held_geometry, held, held_observers),
            chart(updated_geometry, updated, updated_observers),
        ],
        difference,
        mass_comparison_pivot_lower,
        moving,
    })
}

pub(super) fn check_ramp_tail<'a, 'o>(
    b5: &Receipt<'o>,
    [b6, b7]: [&'a Receipt<'o>; 2],
) -> io::Result<[(&'a Receipt<'o>, Clock); 2]> {
    let check = |first, next, cell| {
        let clock = Clock::check(next, cell).map_err(|_| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("B{cell} receipt disagrees with the scheduled Radau clock or ramp wind"),
            )
        })?;
        check_following_inputs(next, cell).map_err(|error| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("invalid B{cell} ramp receipt ({error})"),
            )
        })?;
        validate_receipt_join(first, next).map_err(|error| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("invalid B{}/B{cell} receipt join ({error:?})", cell - 1),
            )
        })?;
        Ok::<_, io::Error>(clock)
    };
    Ok([
        (b6, check(b5, b6, JOIN_CELL + 2)?),
        (b7, check(b6, b7, JOIN_CELL + 3)?),
    ])
}

pub(super) fn solve(
    slab: &Slab,
    geometry: &Geometry<'_>,
    reference: &Problem,
    source: &State,
) -> io::Result<SolvedChart> {
    let nv = reference.mass.len();
    let nh = reference.restoring.len();
    let source_rows = state_rows(&ExactState::decode(source, nv, nh)?);
    let max_degree = 3 * slab.degree;
    let primitives = Primitives::new(geometry.relative_height(), max_degree)?;
    let [mass, strain] = forms::enclose(
        slab,
        &primitives.centers[..=2 * slab.degree],
        primitives.tail_through(2 * slab.degree),
    );
    let mass_factor =
        Ldl::factor(&mass).ok_or_else(|| invalid("wet successor mass lacks positive pivots"))?;
    Ldl::factor(&strain).ok_or_else(|| invalid("wet successor strain lacks positive pivots"))?;
    let trace = trace::enclose(slab, &reference.waves, &primitives)?;
    let trace_intervals = trace
        .iter()
        .map(|row| {
            row.iter()
                .map(|entry| {
                    Ok(TraceInterval {
                        lower: TraceInterval::rational(&entry.lower())?.lower,
                        upper: TraceInterval::rational(&entry.upper())?.upper,
                    })
                })
                .collect::<io::Result<Vec<_>>>()
        })
        .collect::<io::Result<Vec<_>>>()?;
    let problem = Problem {
        mass: map_matrix(&mass, I::midpoint),
        viscosity: map_matrix(&strain, I::midpoint),
        restoring: reference.restoring.clone(),
        wind: reference.wind.clone(),
        waves: reference.waves.clone(),
        duration: reference.duration.clone(),
    };
    let restoring: Vec<_> = problem.restoring.iter().map(I::exact).collect();
    let wind = problem
        .wind
        .each_ref()
        .map(|load| load.iter().map(I::exact).collect());
    let duration = I::exact(&problem.duration);
    let audit = Audit {
        mass: &mass,
        mass_factor: &mass_factor,
        viscosity: &strain,
        trace: &trace,
        restoring: &restoring,
        duration: &duration,
        wind: &wind,
    };

    let prepared = advance::Prepared::new(&problem, &trace_intervals)?;
    let bounds = Bounds::new_projected(slab, geometry, &reference.mass, &audit, &problem.waves)?;
    let primitive_tail = primitives.tail_through(max_degree).clone();
    let weak = WeakRows::from_primitives(slab, primitives.centers);
    let load = |stages: &[ExactState; 2]| weak.enclosed_loads(stages, &primitive_tail);
    let residual = |stages: &[ExactState; 2], loads: &[Vec<I>; 2]| {
        convection_residual_square(
            &audit,
            &source_rows,
            &stages.each_ref().map(state_rows),
            loads,
        )
    };

    let [first, second] = prepared.solve(source, &problem.wind)?;
    let passive = [
        ExactState::decode(&first, nv, nh)?,
        ExactState::decode(&second, nv, nh)?,
    ];
    let solve = |loads: &[Vec<I>; 2]| -> io::Result<_> {
        let words = solve_with_convection_words(&prepared, source, loads)?;
        let [first, second] = words
            .each_ref()
            .map(|stage| ExactState::decode(stage, nv, nh));
        Ok((words, [first?, second?]))
    };
    let (center_words, center) = solve(&load(&passive)?)?;
    let mut loads = load(&center)?;
    let mut residual_square = residual(&center, &loads);
    let ball = bounds.ball(&center, &residual_square)?;
    let mut local = ball.candidate_error_upper(&Q::ZERO, &residual_square)?;
    let mut candidate = None;
    let mut picard_solves = 1;
    while picard_solves < MAX_PICARD_SOLVES && !residual_square.is_zero() {
        let (words, next) = solve(&loads)?;
        picard_solves += 1;
        let next_loads = load(&next)?;
        let next_residual = residual(&next, &next_loads);
        if next_residual.upper() >= residual_square.upper() {
            break;
        }
        let distance = bounds.distance_square_upper(&center, &next)?;
        local = ball.candidate_error_upper(&distance, &next_residual)?;
        candidate = Some((words, next));
        residual_square = next_residual;
        loads = next_loads;
    }
    let (stages, [_, state]) = candidate.unwrap_or((center_words, center));
    let [_, endpoint_radius] = ball.stage_error_upper(&local.weighted_error_upper);
    let area_mass = I::exact(&slab.mass_per_area());
    let candidate_advection_rms = loads.each_ref().map(|load| {
        mass_factor
            .dual_square(load)
            .divide_positive(&area_mass)
            .sqrt_nonnegative()
    });
    let certificate = SolveCertificate {
        picard_solves,
        candidate_distance_upper: local.distance_upper(),
        contraction: ball.contraction,
        ball_radius: ball.radius,
        weighted_residual_square: residual_square.upper(),
        endpoint_radius,
        candidate_advection_rms,
    };
    Ok(SolvedChart {
        mass,
        strain,
        mass_factor,
        stages,
        state,
        certificate,
        primitive_tail,
    })
}

fn write_observers(writer: &mut impl Write, value: &Observers) -> io::Result<()> {
    write_height(writer, value.height)?;
    write_nonnegative_interval(writer, &value.speed)?;
    write_nonnegative_interval(writer, &value.curl)?;
    writeln!(writer)
}

pub(super) fn write(writer: &mut impl Write, reports: [&Successor; 2]) -> io::Result<()> {
    writeln!(writer)?;
    writeln!(
        writer,
        "B5 compares the original B4 wet chart and the chart from the full stored nonlinear B4 endpoint. Both advances start from the same stored velocity and elevation and use the scheduled B5 ramp wind."
    )?;
    writeln!(
        writer,
        "The reciprocal trace is Galerkin projected onto the common B4 elevation band. Certificates enclose the local B5 roots for this stored source and finite space."
    )?;
    writeln!(
        writer,
        "Differences are updated minus held at the origin and centered quarter-square, with velocity RMS on the updated wet volume and Cartesian curl RMS on the common reference mid-depth plane."
    )?;
    writeln!(
        writer,
        "wet_successor_system,arm,start_s,stage_one_s,end_s,duration_s,poloidal_order,transverse_order,velocity_pairs,velocity_stage_rows,common_height_pairs,depth_expansion_order"
    )?;
    writeln!(
        writer,
        "wet_successor_chart,arm,chart,geometry_pairs,wet_depth_lower_m,largest_column_primitive_tail_upper"
    )?;
    writeln!(
        writer,
        "wet_successor_endpoint,arm,chart,point_lo_fm,point_hi_fm,quarter_square_lo_fm,quarter_square_hi_fm,wet_speed_rms_lo_m_s,wet_speed_rms_hi_m_s,middepth_curl_rms_lo_s_inv,middepth_curl_rms_hi_s_inv"
    )?;
    writeln!(
        writer,
        "wet_successor_delta,arm,point_lo_fm,point_hi_fm,quarter_square_lo_fm,quarter_square_hi_fm,updated_wet_speed_difference_rms_lo_m_s,updated_wet_speed_difference_rms_hi_m_s,middepth_curl_difference_rms_lo_s_inv,middepth_curl_difference_rms_hi_s_inv"
    )?;
    writeln!(
        writer,
        "wet_successor_certificate,arm,chart,picard_solves,weighted_residual_square_upper,ball_radius_upper,contraction_upper,endpoint_energy_error_upper,stage_one_candidate_advection_rms_lo_m_s2,stage_one_candidate_advection_rms_hi_m_s2,stage_two_candidate_advection_rms_lo_m_s2,stage_two_candidate_advection_rms_hi_m_s2"
    )?;
    writeln!(
        writer,
        "wet_successor_mass_comparison,arm,min_ldl_pivot_lower_of_2_held_minus_updated"
    )?;
    for report in reports {
        let arm = report.arm;
        let [p, t] = report.order;
        let Clock {
            start,
            duration,
            stages: [one, two],
        } = report.clock;
        writeln!(
            writer,
            "wet_successor_system,{arm},{start:.17e},{one:.17e},{two:.17e},{duration:.17e},{p},{t},{},{},{},{}",
            report.velocity_pairs,
            report.velocity_stage_rows,
            report.height_pairs,
            expansion::ORDER
        )?;
        for (name, chart) in CHARTS.into_iter().zip(&report.charts) {
            writeln!(
                writer,
                "wet_successor_chart,{arm},{name},{},{:.17e},{:.17e}",
                chart.pairs,
                chart.depth_lower.next_down(),
                upper_decimal(&chart.maximum_primitive_tail)?
            )?;
            write!(writer, "wet_successor_endpoint,{arm},{name}")?;
            write_observers(writer, &chart.endpoint)?;
            let solve = &chart.solve;
            write!(
                writer,
                "wet_successor_certificate,{arm},{name},{},{:.17e},{:.17e},{:.17e},{:.17e}",
                solve.picard_solves,
                upper_decimal(&solve.weighted_residual_square)?,
                upper_decimal(&solve.ball_radius)?,
                upper_decimal(&solve.contraction)?,
                upper_decimal(&solve.endpoint_radius)?
            )?;
            for stage in &solve.candidate_advection_rms {
                write_nonnegative_interval(writer, stage)?;
            }
            writeln!(writer)?;
        }
        write!(writer, "wet_successor_delta,{arm}")?;
        write_observers(writer, &report.difference)?;
        let lower = TraceInterval::rational(&report.mass_comparison_pivot_lower)?
            .lower
            .next_down();
        writeln!(writer, "wet_successor_mass_comparison,{arm},{lower:.17e}")?;
    }
    Ok(())
}
