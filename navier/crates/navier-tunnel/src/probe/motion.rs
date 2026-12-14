mod bounds;

use core::cmp::Ordering;

use crate::flow::{ScaledFaces, interpolate_axis_m_s, opposing_face_rates, power_of_two_scale};
use crate::grid::{
    CellAxis,
    precision::{
        Compensated, MIN_SUBNORMAL as MIN_METRE, SUBNORMAL_SCALE as FINE_SCALE,
        rounding::{
            AffineNumerator, DyadicFlight, FlightProjection, add_scaled_affine_product,
            add_scaled_coordinate_gap, add_scaled_product, affine_mean_residual,
            bounded_decay_position, compare_plane, decay_exponent, least_bit, round_sum,
            scaled_product_needs_widening, short_affine_position, sum_error_with_scaled_product,
            sum_sign, sum_sign_with_scaled_product, widened_residual,
        },
    },
};
use crate::{Face, Flow, Grid};

use super::ProbeError;

pub(super) const MAX_FACE_EVENTS: usize = 4_096;
const EVENT_TIME_ULPS: u64 = 4;
const MAX_LINEARIZED_EXPONENT: f64 = f64::from_bits(895 << 52); // 2^-128

type Cell = [usize; 3];
type Point = [f64; 3];
type AxisEstimate = (Compensated, Compensated, Option<f64>);
type ReportOffsets = (Compensated, Option<Compensated>);

#[derive(Clone, Copy, Debug)]
pub(super) struct Position {
    offsets_m: [Compensated; 3],
    // Widened displacement that lies below the two-word offset's resolution.
    fine_m: [Compensated; 3],
    // Bounds at the nominal clock, using the active affine extension at a face.
    errors_m: [f64; 3],
    // A stable narrow projection can enclose error in widened units.
    errors_fine_m: [Option<f64>; 3],
    pub(super) cell: Cell,
}

impl Position {
    pub(super) fn start(flow: &Flow, point_m: Point) -> Result<Self, ProbeError> {
        let grid = flow.grid();
        let (cell, offsets_m) = grid
            .cell_and_offsets_m(point_m)
            .ok_or(ProbeError::InvalidStart)?;
        let interior = (0..3).all(|axis| {
            let bounds = grid.cell_axis(cell[axis]);
            bounds.lower_m < offsets_m[axis] && offsets_m[axis] < bounds.upper_m
        });
        if !interior || !flow.is_fluid(cell) {
            return Err(ProbeError::InvalidStart);
        }
        Ok(Self {
            offsets_m,
            fine_m: [Compensated::ZERO; 3],
            errors_m: [0.0; 3],
            errors_fine_m: [Some(0.0); 3],
            cell,
        })
    }

    pub(super) fn point_m(self, grid: Grid) -> Point {
        std::array::from_fn(|axis| grid.world_m(axis, self.offsets_m[axis], self.fine_m[axis]))
    }

    pub(super) fn x_offset_m(self) -> Compensated {
        self.offsets_m[0]
    }

    pub(super) fn target_error_m(self, target_y_offset_m: Compensated) -> f64 {
        signed_gap_m(self.offsets_m[1], self.fine_m[1], target_y_offset_m).abs()
    }

    pub(super) fn ambient_velocity_m_s(self, flow: &Flow) -> Result<Point, ProbeError> {
        let fields = cell_field(flow, self.cell).ok_or(self.numeric_error())?;
        let velocity_m_s = std::array::from_fn(|axis| {
            fields[axis].velocity_at(self.offsets_m[axis], self.fine_m[axis])
        });
        velocity_m_s
            .into_iter()
            .all(f64::is_finite)
            .then_some(velocity_m_s)
            .ok_or(self.numeric_error())
    }

    fn retain(
        mut self,
        axes: [AxisMotion; 3],
        snapped: [bool; 3],
        durations_s: [Compensated; 3],
    ) -> Result<Self, ProbeError> {
        for (axis, motion) in axes.into_iter().enumerate() {
            let arrived_m = self.offsets_m[axis];
            let duration_s = durations_s[axis];
            if !snapped[axis] && !motion.retains_increment(arrived_m, self.fine_m[axis], duration_s)
            {
                return Err(self.numeric_error());
            }
            self.errors_m[axis] = if let Some(error) = self.errors_fine_m[axis] {
                bounds::divide_upper(error, FINE_SCALE)
            } else {
                motion.propagated_error(
                    arrived_m,
                    self.fine_m[axis],
                    duration_s,
                    self.errors_m[axis],
                )
            };
        }
        Ok(self)
    }

    fn shift_clock(
        mut self,
        fields: [AxisField; 3],
        action_m_s: Point,
        errors_s: [f64; 3],
    ) -> Result<Self, ProbeError> {
        for (axis, field) in fields.into_iter().enumerate() {
            let error_s = errors_s[axis];
            if error_s == 0.0 {
                continue;
            }
            let drive = CommandedAxis::new(field, action_m_s[axis]).ok_or(self.numeric_error())?;
            let speed = drive
                .speed_with_fine(self.offsets_m[axis], self.fine_m[axis])
                .ok_or(self.numeric_error())?;
            let maximum = drive.speed_upper(speed, self.errors_m[axis], error_s);
            self.errors_m[axis] = bounds::add_upper(
                self.errors_m[axis],
                bounds::multiply_upper(maximum, error_s),
            );
            self.errors_fine_m[axis] = None;
        }
        Ok(self)
    }

    fn synchronize_crossing(
        mut self,
        incoming: [AxisMotion; 3],
        outgoing: [AxisField; 3],
        action_m_s: Point,
        phase_error_s: f64,
    ) -> Result<Self, ProbeError> {
        if phase_error_s == 0.0 {
            return Ok(self);
        }
        for axis in 0..3 {
            let next =
                CommandedAxis::new(outgoing[axis], action_m_s[axis]).ok_or(self.numeric_error())?;
            self.errors_m[axis] = incoming[axis]
                .synchronized_error(
                    next,
                    self.offsets_m[axis],
                    self.fine_m[axis],
                    self.errors_m[axis],
                    phase_error_s,
                )
                .ok_or(self.numeric_error())?;
            self.errors_fine_m[axis] = None;
        }
        Ok(self)
    }

    fn numeric_error(self) -> ProbeError {
        ProbeError::UnrepresentableMotion { cell: self.cell }
    }

    pub(super) fn verify_continuation(self) -> Result<(), ProbeError> {
        self.errors_m
            .into_iter()
            .all(f64::is_finite)
            .then_some(())
            .ok_or(self.numeric_error())
    }
}

#[derive(PartialEq, Eq)]
pub(super) enum Contact {
    Finish,
    Wall(Face),
    Solid(Cell),
    Exit(Face),
}

pub(super) struct FinishGate {
    pub(super) x_offset_m: Compensated,
    pub(super) target_y_offset_m: Compensated,
    pub(super) half_width_m: f64,
}

impl FinishGate {
    fn certifies(
        &self,
        [below_m, above_m]: [f64; 2],
        signed_error: impl Fn(f64) -> Option<f64>,
    ) -> bool {
        if below_m == 0.0 && above_m == 0.0 {
            return true;
        }
        if !below_m.is_finite() || !above_m.is_finite() {
            return false;
        }
        let (Some(lo), Some(hi)) = (signed_error(-below_m), signed_error(above_m)) else {
            return false;
        };
        // Round the signed endpoints before comparison. The interval may
        // lie inside the gate, miss on one side, or cross an inclusive edge.
        self.interval_verdict(lo, hi).is_some()
    }

    fn interval_verdict(&self, lo: f64, hi: f64) -> Option<bool> {
        if lo >= -self.half_width_m && hi <= self.half_width_m {
            Some(true)
        } else if hi < -self.half_width_m || lo > self.half_width_m {
            Some(false)
        } else {
            None
        }
    }

    fn constant_arc_verdict(
        &self,
        arrival: DyadicFlight,
        arrival_start_error_m: f64,
        lateral: ArcStart,
        hold_s: Compensated,
    ) -> Option<bool> {
        let motion = lateral.motion;
        if motion.gradient != 0.0
            || !arrival_start_error_m.is_finite()
            || !lateral.error_m.is_finite()
        {
            return None;
        }
        if arrival
            .project_with_gap_shift(
                lateral.clock_s,
                Compensated::ONE,
                1.0,
                -arrival_start_error_m,
            )
            .sign()
            .is_lt()
        {
            return None;
        }
        // At an inclusive midpoint a rounded time or displacement radius
        // may be too wide to score. Keep the original rate and denominator
        // through the two shifted projections, clipping either at the hold.
        let rate = motion.start_speed;
        let scale = motion.drive.speed_scale_m_s;
        let forward = rate >= Compensated::ZERO;
        let direction = if forward { 1.0 } else { -1.0 };
        let endpoint = |sign: f64| {
            let at_arrival = arrival.project_with_gap_shift(
                lateral.clock_s,
                rate,
                scale,
                sign * direction * arrival_start_error_m,
            );
            let at_cutoff = DyadicFlight::clock_mark(hold_s).project(lateral.clock_s, rate, scale);
            let signed_error = |projection: FlightProjection| {
                projection
                    .with_offset(motion.start_m, motion.fine_m)?
                    .with_offset(self.target_y_offset_m.scaled_by(-1.0), Compensated::ZERO)?
                    .with_offset(
                        Compensated::from_f64(sign * lateral.error_m),
                        Compensated::ZERO,
                    )?
                    .rounded()
            };
            let at_arrival = signed_error(at_arrival)?;
            let at_cutoff = signed_error(at_cutoff)?;
            // Rounding preserves the endpoint order used by the clamp.
            Some(if forward {
                at_arrival.min(at_cutoff)
            } else {
                at_arrival.max(at_cutoff)
            })
        };
        self.interval_verdict(endpoint(-1.0)?, endpoint(1.0)?)
    }
}

pub(super) struct Advance {
    pub(super) position: Position,
    pub(super) duration_s: Compensated,
    // Additional physical duration in units widened by FINE_SCALE.
    pub(super) lifted_s: Compensated,
    // A positive terminal duration can round to zero on the sample clock.
    pub(super) has_positive_duration: bool,
    pub(super) contact: Option<Contact>,
    pub(super) projected_terminal: Option<TerminalProjection>,
}

pub(super) struct TerminalProjection {
    pub(super) flight: DyadicFlight,
    pub(super) elapsed_s: f64,
    pub(super) point_m: Point,
    pub(super) target_error_m: f64,
}

#[derive(Clone, Copy)]
struct ArcStart {
    motion: AxisMotion,
    clock_s: Compensated,
    error_m: f64,
}

struct FlightSampleClock {
    spent_s: Compensated,
    travel_s: Compensated,
    durations_s: [Compensated; 3],
    errors_s: [f64; 3],
}

impl FlightSampleClock {
    fn y_enclosure_at_exact_phase(
        &self,
        arc: ArcStart,
        phase: DyadicFlight,
        retained: Option<(Compensated, Compensated)>,
        hold_s: Compensated,
        arrival_error_s: f64,
    ) -> Option<(Compensated, [f64; 2])> {
        // The original quotient already supplies the phase. The remaining
        // arrival error comes from the carried uncertainty of the start.
        let mut duration_s = self.durations_s[1];
        if arc.motion.start_speed == Compensated::ZERO && arc.error_m == 0.0 {
            return Some((duration_s, [0.0; 2]));
        }
        let phase_errors_s = if arc.motion.gradient == 0.0 {
            let slack_s = if arrival_error_s == 0.0 {
                0.0
            } else {
                let slack = phase.project(hold_s, Compensated::from_f64(-1.0), 1.0);
                if slack.sign().is_gt() {
                    slack.rounded()?.next_up()
                } else {
                    0.0
                }
            };
            [arrival_error_s, arrival_error_s.min(slack_s)]
        } else {
            if let Some((whole_s, tail_s)) = retained {
                duration_s = add_retained_time(whole_s, arc.clock_s.scaled_by(-1.0), tail_s)?.0;
            }
            let correction = phase
                .project(arc.clock_s, Compensated::ONE, 1.0)
                .with_offset(duration_s.scaled_by(-1.0), Compensated::ZERO)?;
            let correction_s = if correction.sign().is_eq() {
                0.0
            } else {
                correction.rounded()?.abs().next_up()
            };
            let uncertainty_s = bounds::add_upper(arrival_error_s, correction_s);
            let slack_s = bounds::positive_sum_upper([
                hold_s.rounded(),
                -arc.clock_s.rounded(),
                -duration_s.rounded(),
                hold_s.residual(),
                -arc.clock_s.residual(),
                -duration_s.residual(),
            ]);
            [uncertainty_s, uncertainty_s.min(slack_s)]
        };
        Some((
            duration_s,
            arc.motion
                .terminal_enclosure_m(duration_s, arc.error_m, phase_errors_s),
        ))
    }

    fn clipped_arrival_errors_s(
        &self,
        limit_s: Compensated,
        limit_error_s: f64,
        hold_s: Compensated,
        after_cutoff: bool,
    ) -> [f64; 2] {
        if after_cutoff {
            // Every admissible arrival uses the clipped clock.
            return [0.0; 2];
        }
        let [early_s, late_s] = [-1.0, 1.0].map(|sign| {
            bounds::positive_sum_upper([
                sign * limit_s.rounded(),
                -sign * self.spent_s.rounded(),
                sign * limit_s.residual(),
                -sign * self.spent_s.residual(),
                limit_error_s,
            ])
        });
        let slack_s = bounds::positive_sum_upper([
            hold_s.rounded(),
            -self.spent_s.rounded(),
            hold_s.residual(),
            -self.spent_s.residual(),
        ]);
        [early_s, late_s.min(slack_s)]
    }
}

pub(super) fn advance(
    flow: &Flow,
    mut position: Position,
    lateral_velocity_m_s: f64,
    gate: FinishGate,
    hold_s: Compensated,
    hold_start_s: Compensated,
    horizon_s: Option<f64>,
) -> Result<Advance, ProbeError> {
    let finish_x_offset_m = gate.x_offset_m;
    let target_y_offset_m = gate.target_y_offset_m;
    let grid = flow.grid();
    let ends_at_horizon = horizon_s.is_some();
    let check_at_horizon = horizon_s.is_some_and(|horizon| horizon < f64::MAX);
    let action_m_s = [0.0, lateral_velocity_m_s, 0.0];
    let mut spent_s = Compensated::ZERO;
    let mut retained_arcs: [Option<ArcStart>; 3] = [None; 3];
    let mut departed_faces = [false; 3];
    let mut transitions = 0;
    loop {
        let remaining_s = hold_s.minus(spent_s);
        if remaining_s < Compensated::ZERO || remaining_s == Compensated::ZERO && !check_at_horizon
        {
            return Ok(Advance {
                position,
                duration_s: hold_s,
                lifted_s: Compensated::ZERO,
                has_positive_duration: true,
                contact: None,
                projected_terminal: None,
            });
        }
        let field = cell_field(flow, position.cell).ok_or(position.numeric_error())?;
        let deadline_roundoff_s = bounds::sum_error(spent_s, remaining_s, hold_s);
        let [Some(x), Some(y), Some(z)] = std::array::from_fn(|axis| {
            if let Some(arc) = retained_arcs[axis] {
                return Some(arc.motion);
            }
            AxisMotion::with_fine(
                field[axis],
                position.offsets_m[axis],
                position.fine_m[axis],
                action_m_s[axis],
            )
        }) else {
            return Err(position.numeric_error());
        };
        let axes = [x, y, z];
        let flights = [
            x.event(Some(finish_x_offset_m))
                .ok_or(position.numeric_error())?,
            y.event(None).ok_or(position.numeric_error())?,
            z.event(None).ok_or(position.numeric_error())?,
        ];
        let off_lattice =
            flights.map(|flight| matches!(flight.time, FlightTime::OffLattice { .. }));
        let mut event_times_s = flights.map(|flight| flight.time.finite());
        let mut arc_clock_errors_s = [0.0; 3];
        let arc_errors_m = std::array::from_fn(|axis| {
            retained_arcs[axis].map_or(position.errors_m[axis], |arc| arc.error_m)
        });
        let arc_error_fine_m = |axis: usize| {
            if retained_arcs[axis].is_none()
                && let Some(error) = position.errors_fine_m[axis]
            {
                error
            } else {
                bounds::multiply_upper(arc_errors_m[axis], FINE_SCALE)
            }
        };
        for (axis, event_time_s) in event_times_s.iter_mut().enumerate() {
            if let Some(arc) = retained_arcs[axis]
                && let Some(flight_s) = *event_time_s
            {
                let delay_s = spent_s.minus(arc.clock_s);
                let remaining_event_s = flight_s.minus(delay_s);
                if remaining_event_s < Compensated::ZERO {
                    return Err(position.numeric_error());
                }
                arc_clock_errors_s[axis] = bounds::add_upper(
                    bounds::sum_error(arc.clock_s, delay_s, spent_s),
                    bounds::sum_error(delay_s, remaining_event_s, flight_s),
                );
                *event_time_s = Some(remaining_event_s);
            }
        }
        let flight_errors_s: [f64; 3] = std::array::from_fn(|axis| {
            let flight = flights[axis];
            let bound = flight.time.finite().map_or(0.0, |time_s| {
                axes[axis].arrival_error(
                    flight.plane_m,
                    Compensated::ZERO,
                    time_s,
                    arc_errors_m[axis],
                )
            });
            if off_lattice[axis] {
                bound.max(MIN_METRE)
            } else {
                bound
            }
        });
        let event_errors_s: [f64; 3] = std::array::from_fn(|axis| {
            bounds::add_upper(flight_errors_s[axis], arc_clock_errors_s[axis])
        });
        let arc_start_s = |axis: usize| retained_arcs[axis].map_or(spent_s, |arc| arc.clock_s);
        let dyadic_flight = |axis: usize| {
            (arc_errors_m[axis] == 0.0)
                .then(|| axes[axis].constant_flight(flights[axis].plane_m, arc_start_s(axis)))
                .flatten()
        };
        let deadlines: [Option<(Ordering, bool)>; 3] = std::array::from_fn(|axis| {
            flights[axis].time.finite().map(|time_s| {
                let estimate =
                    deadline_order(arc_start_s(axis), time_s, hold_s, flight_errors_s[axis]);
                if (off_lattice[axis] || !estimate.1)
                    && let Some(flight) = dyadic_flight(axis)
                {
                    (flight.order(DyadicFlight::clock_mark(hold_s)), true)
                } else {
                    estimate
                }
            })
        });
        let due = |axis: usize| deadlines[axis].is_some_and(|(order, _)| order.is_le());
        let before = |axis: usize| deadlines[axis].is_some_and(|(order, _)| order.is_lt());
        // Only the episode horizon can tie with a later terminal event.
        // Use the flight's original clock to avoid losing a residual at a
        // control decision or an unrelated voxel transition.
        let horizon_window: [bool; 3] = std::array::from_fn(|axis| {
            horizon_s
                .zip(flights[axis].time.finite())
                .is_some_and(|(horizon, time_s)| {
                    let local_origin_s = arc_start_s(axis);
                    if let Some(flight) = dyadic_flight(axis)
                        && let Some(tie) = dyadic_horizon_tie(flight, hold_start_s, horizon)
                    {
                        return tie;
                    }
                    certifies_horizon_tie(
                        hold_start_s,
                        local_origin_s,
                        time_s,
                        horizon,
                        flight_errors_s[axis],
                    )
                })
        });
        let mut eligible: [bool; 3] = std::array::from_fn(|axis| due(axis) || horizon_window[axis]);
        let certified_late: [bool; 3] = std::array::from_fn(|axis| {
            horizon_window[axis] && deadlines[axis] == Some((Ordering::Greater, true))
        });
        if certified_late.contains(&true) && !(eligible[0] && flights[0].finish) {
            let current_faces = std::array::from_fn(|axis| {
                incident_face(
                    axis,
                    field[axis].bounds,
                    position.offsets_m[axis],
                    position.fine_m[axis],
                )
            });
            let arriving_faces = std::array::from_fn(|axis| {
                if eligible[axis] {
                    incident_face(
                        axis,
                        field[axis].bounds,
                        flights[axis].plane_m,
                        Compensated::ZERO,
                    )
                } else {
                    None
                }
            });
            if !Incidence::can_supply_terminal(flow, position.cell, current_faces, arriving_faces) {
                // Internal crossings outside the hold can only matter to a
                // terminal tie. Reconsider them in any cell reached by H.
                for axis in 0..3 {
                    eligible[axis] &= !certified_late[axis];
                }
            }
        }
        let competing = |axis: usize| {
            eligible[axis] || deadlines[axis].is_some_and(|(_, certified)| !certified)
        };
        let arrival_order = |a: usize, b: usize| {
            let (a_s, b_s) = event_times_s[a].zip(event_times_s[b])?;
            if (off_lattice[a] || off_lattice[b])
                && let (Some(left), Some(right)) = (dyadic_flight(a), dyadic_flight(b))
            {
                return Some(left.order(right));
            }
            certified_arrival_order(a_s, event_errors_s[a], b_s, event_errors_s[b]).or_else(|| {
                if let (Some(left), Some(right)) = (dyadic_flight(a), dyadic_flight(b)) {
                    return Some(left.order(right));
                }
                (arc_errors_m[a] == 0.0
                    && arc_errors_m[b] == 0.0
                    && arc_start_s(a) == arc_start_s(b)
                    && axes[a].same_affine_flight(flights[a].plane_m, axes[b], flights[b].plane_m))
                .then_some(Ordering::Equal)
            })
        };
        let mut order =
            std::array::from_fn(|a| std::array::from_fn(|b| (a == b).then_some(Ordering::Equal)));
        for (a, b) in [(0, 1), (0, 2), (1, 2)] {
            if !competing(a) || !competing(b) {
                continue;
            }
            let relation = arrival_order(a, b);
            order[a][b] = relation;
            order[b][a] = relation.map(Ordering::reverse);
        }
        // The bounds may separate A from B and B from C even when the
        // direct A/C comparison did not resolve their order.
        for (a, middle, b) in [(0, 1, 2), (0, 2, 1), (1, 0, 2)] {
            let (Some(first), Some(second)) = (order[a][middle], order[middle][b]) else {
                continue;
            };
            if first != second && !first.is_eq() && !second.is_eq() {
                continue;
            }
            let implied = first.then(second);
            if order[a][b].is_some_and(|known| known != implied) {
                return Err(position.numeric_error());
            }
            order[a][b] = Some(implied);
            order[b][a] = Some(implied.reverse());
        }
        let first_event_axis = (0..3)
            .filter(|&axis| event_times_s[axis].is_some() && competing(axis))
            .filter(|&axis| {
                (0..3).all(|other| !competing(other) || order[other][axis] != Some(Ordering::Less))
            })
            .min_by(|&a, &b| {
                event_times_s[a]
                    .partial_cmp(&event_times_s[b])
                    .unwrap_or(Ordering::Equal)
            });
        let tie_estimate = |axis: usize| {
            if off_lattice[axis] && arc_errors_m[axis] == 0.0 {
                let lifted_s = flights[axis].time.lifted()?;
                let origin_s = arc_start_s(axis);
                let local_s = round_sum(
                    [
                        origin_s.rounded(),
                        origin_s.residual(),
                        -spent_s.rounded(),
                        -spent_s.residual(),
                    ],
                    [lifted_s.rounded(), lifted_s.residual()],
                );
                return (local_s > 0.0).then_some((Compensated::from_f64(local_s), 0.0));
            }
            event_times_s[axis].map(|time_s| (time_s, event_errors_s[axis]))
        };
        let can_tie = |a: usize, b: usize| {
            order[a][b] == Some(Ordering::Equal)
                || tie_estimate(a).zip(tie_estimate(b)).is_some_and(
                    |((a_s, a_error), (b_s, b_error))| arrivals_can_tie(a_s, a_error, b_s, b_error),
                )
        };
        let mut candidates = [false; 3];
        if let Some(first) = first_event_axis.filter(|&axis| eligible[axis]) {
            candidates[first] = true;
            for axis in 0..3 {
                if axis == first || !competing(axis) {
                    continue;
                }
                if eligible[axis] && can_tie(first, axis) {
                    candidates[axis] = true;
                } else if order[first][axis] != Some(Ordering::Less) {
                    return Err(position.numeric_error());
                }
            }
        } else if eligible.into_iter().any(|selected| selected) {
            return Err(position.numeric_error());
        }
        let first_event_axis = first_event_axis.unwrap_or(0);
        let off_lattice_event = off_lattice[first_event_axis] && before(first_event_axis);
        if off_lattice_event && dyadic_flight(first_event_axis).is_none() {
            return Err(position.numeric_error());
        }
        let travel_s = if off_lattice_event {
            Compensated::ZERO
        } else {
            event_times_s[first_event_axis]
                .filter(|&time_s| before(first_event_axis) && time_s < remaining_s)
                .unwrap_or(remaining_s)
        };
        let next_spent_s = if travel_s == remaining_s {
            hold_s
        } else {
            spent_s.plus(travel_s)
        };
        if travel_s > Compensated::ZERO && next_spent_s <= spent_s {
            return Err(position.numeric_error());
        }
        let clock_at = |next_spent_s: Compensated, travel_s: Compensated| {
            let mut clock = FlightSampleClock {
                spent_s: next_spent_s,
                travel_s,
                durations_s: [travel_s; 3],
                errors_s: [if travel_s == remaining_s {
                    deadline_roundoff_s
                } else {
                    bounds::sum_error(spent_s, travel_s, next_spent_s)
                }; 3],
            };
            for (axis, arc) in retained_arcs.into_iter().enumerate() {
                if let Some(arc) = arc {
                    let duration_s = next_spent_s.minus(arc.clock_s);
                    clock.durations_s[axis] = duration_s;
                    clock.errors_s[axis] = bounds::sum_error(arc.clock_s, duration_s, next_spent_s);
                }
            }
            clock
        };

        let report_offsets = |axis: usize| {
            (
                Compensated::from_f64(grid.origin_m()[axis]),
                (axis == 1).then_some(target_y_offset_m),
            )
        };
        let readouts = |axis: usize, point, fine| {
            [
                grid.world_m(axis, point, fine),
                field[axis].velocity_at(point, fine),
                if axis == 1 {
                    signed_gap_m(point, fine, target_y_offset_m)
                } else {
                    0.0
                },
            ]
        };
        let point_at = |snapped: [bool; 3],
                        clock: &FlightSampleClock,
                        retained: Option<(Compensated, Compensated)>|
         -> Result<Position, ProbeError> {
            let coordinates = std::array::from_fn(|axis| {
                if snapped[axis] {
                    return Some((flights[axis].plane_m, Compensated::ZERO, None));
                }
                let motion = axes[axis];
                if let Some((duration_s, lifted_s)) = retained
                    && motion.start_speed != Compensated::ZERO
                {
                    let (elapsed_s, lifted_s) =
                        add_retained_time(duration_s, arc_start_s(axis).scaled_by(-1.0), lifted_s)?;
                    return if (elapsed_s, lifted_s) == (Compensated::ZERO, Compensated::ZERO) {
                        Some((motion.start_m, motion.fine_m, None))
                    } else if motion.gradient == 0.0 {
                        motion
                            .position_with_retained_time(elapsed_s, lifted_s)
                            .map(|(point, fine)| (point, fine, None))
                    } else {
                        motion
                            .affine_terminal_position(
                                elapsed_s,
                                lifted_s,
                                (axis == 0).then_some(finish_x_offset_m),
                                (arc_error_fine_m(axis), action_m_s[axis]),
                                report_offsets(axis),
                                |point, fine| readouts(axis, point, fine),
                            )
                            .map(|(point, fine)| (point, fine, None))
                    };
                }
                if clock.spent_s == spent_s {
                    Some((
                        position.offsets_m[axis],
                        position.fine_m[axis],
                        position.errors_fine_m[axis],
                    ))
                } else {
                    motion.sample_position(
                        clock.durations_s[axis],
                        arc_error_fine_m(axis),
                        action_m_s[axis],
                        report_offsets(axis),
                        |point, fine| readouts(axis, point, fine),
                    )
                }
            });
            let [
                Some((x, fine_x, error_x)),
                Some((y, fine_y, error_y)),
                Some((z, fine_z, error_z)),
            ] = coordinates
            else {
                return Err(position.numeric_error());
            };
            if !(snapped[0] && flights[0].finish)
                && !compare_plane(x, fine_x, finish_x_offset_m).is_lt()
            {
                return Err(position.numeric_error());
            }
            Ok(Position {
                offsets_m: [x, y, z],
                fine_m: [fine_x, fine_y, fine_z],
                errors_m: arc_errors_m,
                errors_fine_m: [error_x, error_y, error_z],
                ..position
            })
        };
        let incidence_at = |selected: [bool; 3], clock_s| {
            // Determine incidence from the selected faces and any parked
            // coordinates. Moving unsnapped coordinates are checked for
            // strict interior after the physical phase has been selected.
            let faces = std::array::from_fn(|axis| {
                let (point, fine) = if selected[axis] {
                    (flights[axis].plane_m, Compensated::ZERO)
                } else if clock_s == spent_s {
                    (position.offsets_m[axis], position.fine_m[axis])
                } else if axes[axis].start_speed == Compensated::ZERO {
                    (axes[axis].start_m, axes[axis].fine_m)
                } else {
                    return None;
                };
                incident_face(axis, field[axis].bounds, point, fine)
            });
            let incidence = Incidence::from_faces(grid, position.cell, faces);
            if clock_s != spent_s {
                return incidence;
            }
            let positive_phase = off_lattice_event
                || selected[first_event_axis]
                    && due(first_event_axis)
                    && dyadic_flight(first_event_axis).is_some_and(|flight| {
                        flight.order(DyadicFlight::clock_mark(spent_s)).is_gt()
                    });
            if !positive_phase && !departed_faces.contains(&true) {
                return incidence;
            }
            let omitted = (0..3)
                .filter(|&axis| {
                    if selected[axis] {
                        return false;
                    }
                    if departed_faces[axis] {
                        return true;
                    }
                    let [lower, upper] = Face::PAIRS[axis];
                    let speed = axes[axis].start_speed;
                    positive_phase
                        && axes[axis].direction_resolved(arc_errors_m[axis])
                        && (incidence.faces[axis] == Some(lower) && speed > Compensated::ZERO
                            || incidence.faces[axis] == Some(upper) && speed < Compensated::ZERO)
                })
                .fold(0, |mask, axis| mask | (1 << axis));
            incidence.without_faces(omitted)
        };
        let clock = clock_at(next_spent_s, travel_s);
        let mut earlier_projection = None;
        let (mut incidence, contact) = loop {
            let finished = candidates[0] && flights[0].finish;
            let Some(mut hit) = candidates
                .into_iter()
                .any(|selected| selected)
                .then(|| incidence_at(candidates, clock.spent_s))
            else {
                break (None, None);
            };
            if remaining_s == Compensated::ZERO {
                // A moving coordinate at a face at H is already inside
                // its selected voxel when a strictly later terminal arrives.
                let departed = (0..3)
                    .filter(|&axis| {
                        !candidates[axis]
                            && hit.faces[axis].is_some()
                            && axes[axis].start_speed != Compensated::ZERO
                            && axes[axis].direction_resolved(arc_errors_m[axis])
                    })
                    .fold(0, |mask, axis| mask | (1 << axis));
                if departed != 0 {
                    let later = hit.without_faces(departed);
                    if deadlines[first_event_axis] == Some((Ordering::Greater, true)) {
                        hit = later;
                    } else if deadlines[first_event_axis] != Some((Ordering::Equal, true))
                        && hit.contact(flow, position.cell, finished)
                            != later.contact(flow, position.cell, finished)
                    {
                        return Err(position.numeric_error());
                    }
                }
            }
            // A parked coordinate may supply another incident face at an
            // edge. Include it only when that contact is known exactly.
            if hit.faces.into_iter().enumerate().any(|(axis, face)| {
                face.is_some() && !candidates[axis] && position.errors_m[axis] > 0.0
            }) {
                return Err(position.numeric_error());
            }
            let contact = hit.contact(flow, position.cell, finished);
            if candidates.into_iter().filter(|&selected| selected).count() > 1
                && let Some(earlier) = hit.split_arrivals(
                    flow,
                    candidates,
                    finished,
                    contact.is_some(),
                    order,
                    can_tie,
                )?
            {
                let omitted = (0..3)
                    .filter(|&axis| candidates[axis] && !earlier[axis])
                    .fold(0, |mask, axis| mask | (1 << axis));
                // Exact distinct flights can share a two-word clock. An
                // intermediate crossing may use a slightly earlier nominal
                // projection; its phase bound keeps the outgoing arc aligned.
                if hit
                    .without_faces(omitted)
                    .contact(flow, position.cell, earlier[0] && finished)
                    .is_none()
                    && before(first_event_axis)
                {
                    let earliest_estimate_s = (0..3)
                        .filter(|&axis| omitted & (1 << axis) != 0)
                        .filter_map(|axis| event_times_s[axis])
                        .fold(
                            clock.travel_s,
                            |first, second| if first < second { first } else { second },
                        );
                    let nominal_s = spent_s.plus(earliest_estimate_s);
                    let earlier_low_word = (0..omitted.count_ones())
                        .fold(nominal_s.residual(), |low, _| low.next_down());
                    let previous_s = Compensated::sum(nominal_s.rounded(), earlier_low_word);
                    if previous_s > spent_s && previous_s < clock.spent_s {
                        earlier_projection = Some(clock_at(previous_s, previous_s.minus(spent_s)));
                    }
                }
                candidates = earlier;
                continue;
            }
            break (Some(hit), contact);
        };
        let crossed = std::array::from_fn(|axis| candidates[axis] && due(axis));
        let selected = if contact.is_some() {
            candidates
        } else {
            crossed
        };
        let has_event = selected.into_iter().any(|crossing| crossing);
        if has_event
            && axes[first_event_axis].gradient != 0.0
            && flights[first_event_axis]
                .time
                .finite()
                .is_some_and(|time| time.rounded().is_subnormal())
            && deadlines[first_event_axis] != Some((Ordering::Greater, true))
        {
            return Err(position.numeric_error());
        }
        let event_within_hold = has_event
            && deadlines[first_event_axis]
                .is_some_and(|(order, certified)| order.is_le() && certified);
        let (limit_s, limit_error_s) = if has_event {
            let origin_s = arc_start_s(first_event_axis);
            let flight_s = flights[first_event_axis]
                .time
                .finite()
                .expect("the selected event has a finite arrival");
            let limit_s = origin_s.plus(flight_s);
            (
                limit_s,
                bounds::add_upper(
                    flight_errors_s[first_event_axis],
                    bounds::sum_error(origin_s, flight_s, limit_s),
                ),
            )
        } else {
            (hold_s, 0.0)
        };
        // A deadline certificate only excludes an axis if it also bounds
        // the selected event. Without a finite arrival, prove clearance
        // in distance units through the latest possible limiting phase.
        for axis in 0..3 {
            let cleared = match deadlines[axis] {
                Some((_, certified)) if selected[axis] => {
                    certified || contact.is_some() && horizon_window[axis]
                }
                Some((order_to_cutoff, certified)) => {
                    let after_hold = order_to_cutoff.is_gt() && certified;
                    after_hold && (!has_event || event_within_hold)
                        || has_event
                            && order[first_event_axis][axis]
                                .or_else(|| arrival_order(first_event_axis, axis))
                                == Some(Ordering::Less)
                }
                None => axes[axis].stays_clear(
                    (axis == 0).then_some(finish_x_offset_m),
                    arc_start_s(axis),
                    limit_s,
                    limit_error_s,
                    arc_errors_m[axis],
                ),
            };
            if !cleared {
                return Err(position.numeric_error());
            }
        }
        if let Some(contact) = contact {
            let first = flights[first_event_axis];
            let axis = axes[first_event_axis];
            let origin_s = arc_start_s(first_event_axis);
            let mut projected_flight = None;
            let retained = if off_lattice_event {
                Some((
                    Compensated::ZERO,
                    first.time.lifted().ok_or(position.numeric_error())?,
                ))
            } else if !off_lattice[first_event_axis]
                && let Some(estimate_s) = first.time.finite()
                && let Some(flight) = axis.constant_flight(first.plane_m, origin_s)
                && !flight.order(DyadicFlight::clock_mark(hold_s)).is_gt()
            {
                // Check the original gap and rate even when the gap itself
                // was retained exactly. The quotient can lose its low word.
                match flight.lifted_residual(estimate_s) {
                    Some(residual) => Some((estimate_s, residual)),
                    None if axis.distance_lost_a_component(first.plane_m)
                        || flight.residual_is_subnormal(estimate_s) =>
                    {
                        return Err(position.numeric_error());
                    }
                    None => {
                        projected_flight = Some(flight);
                        None
                    }
                }
            } else {
                None
            };
            let retained_duration = if let Some((phase_s, lifted_s)) = retained {
                let duration = add_retained_time(origin_s, phase_s, lifted_s)
                    .ok_or(position.numeric_error())?;
                (duration != (Compensated::ZERO, Compensated::ZERO)).then_some(duration)
            } else {
                None
            };
            let gate_sample = if contact == Contact::Finish && !selected[1] {
                let precise_phase = retained_duration
                    .map(|(whole_s, tail_s)| DyadicFlight::clock_mark_lifted(whole_s, tail_s))
                    .or(projected_flight);
                Some(if let Some(phase) = precise_phase {
                    clock
                        .y_enclosure_at_exact_phase(
                            ArcStart {
                                motion: axes[1],
                                clock_s: arc_start_s(1),
                                error_m: arc_errors_m[1],
                            },
                            phase,
                            retained_duration,
                            hold_s,
                            axis.start_time_error(arc_errors_m[first_event_axis]),
                        )
                        .ok_or(position.numeric_error())?
                } else {
                    let phase_errors_s = clock
                        .clipped_arrival_errors_s(
                            limit_s,
                            limit_error_s,
                            hold_s,
                            deadlines[first_event_axis] == Some((Ordering::Greater, true)),
                        )
                        .map(|error_s| bounds::add_upper(error_s, clock.errors_s[1]));
                    let duration_s = clock.durations_s[1];
                    (
                        duration_s,
                        axes[1].terminal_enclosure_m(duration_s, arc_errors_m[1], phase_errors_s),
                    )
                })
            } else {
                // A selected Y face already fixes its coordinate by incidence.
                None
            };
            let gate_certain = |offset_m, fine_m, signed_error: &dyn Fn(f64) -> Option<f64>| {
                let Some((duration_s, enclosure_m)) = gate_sample else {
                    return true;
                };
                let projected_error_m =
                    axes[1].affine_projection_error(offset_m, fine_m, duration_s);
                let shifts_m = [0, 1]
                    .map(|side| bounds::add_upper(enclosure_m[side], projected_error_m[side]));
                gate.certifies(shifts_m, signed_error) || {
                    let verdict =
                        axis.constant_flight(first.plane_m, origin_s)
                            .and_then(|flight| {
                                gate.constant_arc_verdict(
                                    flight,
                                    arc_errors_m[first_event_axis],
                                    ArcStart {
                                        motion: axes[1],
                                        clock_s: arc_start_s(1),
                                        error_m: arc_errors_m[1],
                                    },
                                    hold_s,
                                )
                            });
                    verdict
                        .zip(signed_error(0.0))
                        .is_some_and(|(hit, error)| hit == (error.abs() <= gate.half_width_m))
                }
            };
            if let Some(flight) = projected_flight {
                // Projections retain the flight's denominator through the
                // observable rounding when its duration has no dyadic form.
                let mut arrived = Position {
                    errors_m: arc_errors_m,
                    ..position
                };
                let mut point_m = [0.0; 3];
                let mut target_error_m = 0.0;
                for axis in 0..3 {
                    let motion = axes[axis];
                    let start_s = arc_start_s(axis);
                    if !selected[axis] && flight.order(DyadicFlight::clock_mark(start_s)).is_lt() {
                        return Err(position.numeric_error());
                    }
                    let coordinates = || {
                        if selected[axis] {
                            return Some((flights[axis].plane_m, Compensated::ZERO));
                        }
                        if motion.start_speed == Compensated::ZERO {
                            return Some((motion.start_m, motion.fine_m));
                        }
                        let local_s = flight.project(start_s, Compensated::ONE, 1.0);
                        if local_s.sign().is_eq() {
                            return Some((motion.start_m, motion.fine_m));
                        }
                        let duration_s = clock.durations_s[axis];
                        let correction_s = local_s
                            .with_offset(duration_s.scaled_by(-1.0), Compensated::ZERO)?
                            .rounded()?;
                        let bound = correction_s.abs().next_up() * FINE_SCALE;
                        if !bound.is_finite() {
                            return None;
                        }
                        motion.affine_terminal_position(
                            duration_s,
                            Compensated::from_f64(bound),
                            (axis == 0).then_some(finish_x_offset_m),
                            (arc_error_fine_m(axis), action_m_s[axis]),
                            report_offsets(axis),
                            |point, fine| readouts(axis, point, fine),
                        )
                    };
                    if !selected[axis]
                        && motion.start_speed != Compensated::ZERO
                        && motion.gradient == 0.0
                    {
                        let projected = flight
                            .project(start_s, motion.start_speed, motion.drive.speed_scale_m_s)
                            .with_offset(motion.start_m, motion.fine_m)
                            .ok_or(position.numeric_error())?;
                        let relative = |plane: Compensated| {
                            projected.with_offset(plane.scaled_by(-1.0), Compensated::ZERO)
                        };
                        if !relative(motion.drive.bounds.lower_m)
                            .is_some_and(|gap| gap.sign().is_gt())
                            || !relative(motion.drive.bounds.upper_m)
                                .is_some_and(|gap| gap.sign().is_lt())
                            || axis == 0
                                && !relative(finish_x_offset_m)
                                    .is_some_and(|gap| gap.sign().is_lt())
                        {
                            return Err(position.numeric_error());
                        }
                        arrived.offsets_m[axis] = Compensated::from_f64(
                            projected.rounded().ok_or(position.numeric_error())?,
                        );
                        arrived.fine_m[axis] = Compensated::ZERO;
                        point_m[axis] = projected
                            .with_offset(
                                Compensated::from_f64(grid.origin_m()[axis]),
                                Compensated::ZERO,
                            )
                            .and_then(|point| point.rounded())
                            .ok_or(position.numeric_error())?;
                        if axis == 1 {
                            let gap =
                                relative(target_y_offset_m).ok_or(position.numeric_error())?;
                            if !gate_certain(arrived.offsets_m[1], arrived.fine_m[1], &|shift| {
                                gap.with_offset(Compensated::from_f64(shift), Compensated::ZERO)?
                                    .rounded()
                            }) {
                                return Err(position.numeric_error());
                            }
                            target_error_m = gap.rounded().ok_or(position.numeric_error())?.abs();
                        }
                    } else {
                        let (offset, fine) = coordinates().ok_or(position.numeric_error())?;
                        if axis == 0
                            && !selected[axis]
                            && !compare_plane(offset, fine, finish_x_offset_m).is_lt()
                        {
                            return Err(position.numeric_error());
                        }
                        arrived.offsets_m[axis] = offset;
                        arrived.fine_m[axis] = fine;
                        point_m[axis] = grid.world_m(axis, offset, fine);
                        if axis == 1 {
                            if !gate_certain(offset, fine, &|shift| {
                                Some(shifted_gap_m(offset, fine, target_y_offset_m, shift))
                            }) {
                                return Err(position.numeric_error());
                            }
                            target_error_m = signed_gap_m(offset, fine, target_y_offset_m).abs();
                        }
                    }
                }
                let elapsed_s = flight
                    .project(hold_start_s.scaled_by(-1.0), Compensated::ONE, 1.0)
                    .rounded()
                    .ok_or(position.numeric_error())?;
                return Ok(Advance {
                    position: arrived,
                    duration_s: clock.spent_s,
                    lifted_s: Compensated::ZERO,
                    has_positive_duration: true,
                    contact: Some(contact),
                    projected_terminal: Some(TerminalProjection {
                        flight,
                        elapsed_s,
                        point_m,
                        target_error_m,
                    }),
                });
            }
            let arrived = point_at(selected, &clock, retained_duration)?;
            if !gate_certain(arrived.offsets_m[1], arrived.fine_m[1], &|shift| {
                Some(shifted_gap_m(
                    arrived.offsets_m[1],
                    arrived.fine_m[1],
                    target_y_offset_m,
                    shift,
                ))
            }) {
                return Err(position.numeric_error());
            }
            let (duration_s, lifted_s) =
                retained_duration.unwrap_or((clock.spent_s, Compensated::ZERO));
            return Ok(Advance {
                position: arrived,
                duration_s,
                lifted_s,
                has_positive_duration: retained_duration.is_some()
                    || clock.spent_s > Compensated::ZERO
                    || departed_faces.contains(&true),
                contact: Some(contact),
                projected_terminal: None,
            });
        }

        let (mut arrived, clock) = match point_at(crossed, &clock, None) {
            Ok(arrived) => (arrived, clock),
            Err(error) => {
                let earlier = earlier_projection.ok_or(error)?;
                (point_at(crossed, &earlier, None)?, earlier)
            }
        };
        if crossed != candidates {
            incidence = crossed
                .into_iter()
                .any(|selected| selected)
                .then(|| incidence_at(crossed, clock.spent_s));
        }
        let travel_s = clock.travel_s;
        let next_spent_s = clock.spent_s;
        let durations_s = clock.durations_s;
        let clock_errors_s = clock.errors_s;
        let Some(incidence) = incidence else {
            let position = if ends_at_horizon {
                arrived
            } else {
                arrived.retain(axes, [false; 3], durations_s)?.shift_clock(
                    field,
                    action_m_s,
                    clock_errors_s,
                )?
            };
            return Ok(Advance {
                position,
                duration_s: hold_s,
                lifted_s: Compensated::ZERO,
                has_positive_duration: true,
                contact: None,
                projected_terminal: None,
            });
        };
        if transitions == MAX_FACE_EVENTS {
            return Err(ProbeError::FaceEventLimit);
        }
        let phase_error_s = (0..3)
            .filter(|&axis| crossed[axis])
            .map(|axis| {
                let arrival_s = event_times_s[axis].expect("a crossed face has a finite arrival");
                let offset_s = if arrival_s == travel_s {
                    0.0
                } else {
                    bounds::exact_sum([
                        arrival_s.rounded(),
                        -travel_s.rounded(),
                        arrival_s.residual(),
                        -travel_s.residual(),
                    ])
                    .1
                };
                bounds::add_upper(offset_s, event_errors_s[axis])
            })
            .fold(0.0, f64::max);
        let outgoing_cell = incidence.continuation(flow, arrived, action_m_s)?;
        if !ends_at_horizon || next_spent_s < hold_s || check_at_horizon {
            let outgoing = cell_field(flow, outgoing_cell).ok_or(position.numeric_error())?;
            // A constant trace can carry the same arc across a face.
            // Reusing its origin and clock preserves quotient and
            // tangential residuals. At a zero-rounded phase, an affine
            // tangent can also keep its arc when the same cell interval
            // anchors its profile.
            let mut retained = crossed;
            for axis in 0..3 {
                let unchanged_tangent = off_lattice_event
                    && !crossed[axis]
                    && position.cell[axis] == outgoing_cell[axis];
                let continue_arc = (next_spent_s < hold_s || check_at_horizon)
                    && (axes[axis].gradient == 0.0 || unchanged_tangent)
                    && field[axis].normalized_speeds == outgoing[axis].normalized_speeds;
                if continue_arc {
                    let mut arc = retained_arcs[axis].unwrap_or(ArcStart {
                        motion: axes[axis],
                        clock_s: spent_s,
                        error_m: arc_errors_m[axis],
                    });
                    arc.motion.drive.bounds = outgoing[axis].bounds;
                    retained_arcs[axis] = Some(arc);
                    retained[axis] = true;
                } else {
                    retained_arcs[axis] = None;
                }
            }
            if off_lattice_event {
                // A positive phase below the clock lattice can be traversed
                // while every axis retains its original flight.
                if retained_arcs.iter().any(Option::is_none) {
                    return Err(position.numeric_error());
                }
                for axis in 0..3 {
                    departed_faces[axis] |= crossed[axis];
                }
            } else {
                arrived = arrived
                    .retain(axes, retained, durations_s)?
                    .synchronize_crossing(axes, outgoing, action_m_s, phase_error_s)?
                    .shift_clock(outgoing, action_m_s, clock_errors_s)?;
                if next_spent_s != spent_s {
                    departed_faces = [false; 3];
                }
            }
        }
        arrived.cell = outgoing_cell;
        position = arrived;
        spent_s = next_spent_s;
        transitions += 1;
    }
}

fn cell_field(flow: &Flow, cell: Cell) -> Option<[AxisField; 3]> {
    let grid = flow.grid();
    let index = flow.domain().fluid_index(cell)?;
    Some(std::array::from_fn(|axis| AxisField {
        bounds: grid.cell_axis(cell[axis]),
        normalized_speeds: flow.normalized_axis_face_speeds(index, axis),
        inlet_speed_m_s: flow.inlet_speed_m_s,
    }))
}

#[derive(Clone, Copy)]
struct AxisField {
    bounds: CellAxis,
    normalized_speeds: [f64; 2],
    inlet_speed_m_s: f64,
}

impl AxisField {
    fn velocity_at(self, offset_m: Compensated, fine_m: Compensated) -> f64 {
        interpolate_axis_m_s(
            self.normalized_speeds,
            self.bounds,
            offset_m,
            fine_m,
            self.inlet_speed_m_s,
        )
    }
}

/// A commanded affine field in units of `speed_scale_m_s`. The scaling
/// retains tiny SI speeds and keeps large commanded sums finite.
#[derive(Clone, Copy)]
struct CommandedAxis {
    bounds: CellAxis,
    faces: [Compensated; 2],
    difference: Compensated,
    gradient: Compensated,
    speed_scale_m_s: f64,
    length_scale_inv: f64,
    retained_face_product: bool,
}

impl CommandedAxis {
    fn new(field: AxisField, command_m_s: f64) -> Option<Self> {
        let commanded = ScaledFaces::for_command(
            field.normalized_speeds,
            field.inlet_speed_m_s,
            command_m_s,
            field.bounds.size_m,
        )?;
        Some(Self {
            bounds: field.bounds,
            faces: commanded.faces,
            difference: commanded.difference,
            gradient: commanded.gradient,
            speed_scale_m_s: commanded.scale_m_s,
            length_scale_inv: 0.5 / power_of_two_scale(field.bounds.size_m),
            retained_face_product: commanded.retained_face_product,
        })
    }

    fn speed_at(self, offset_m: Compensated) -> Option<Compensated> {
        self.speed_with_fine(offset_m, Compensated::ZERO)
    }

    fn widened_stable_start(
        self,
        start_m: Compensated,
        fine_m: Compensated,
    ) -> Option<(Self, Compensated)> {
        if self.gradient >= Compensated::ZERO
            || !opposing_face_rates(self.faces.map(Compensated::rounded))
        {
            return None;
        }
        let largest = [self.faces[0], self.faces[1], self.difference, self.gradient]
            .map(|rate| rate.rounded().abs())
            .into_iter()
            .fold(0.0, f64::max);
        let largest_exponent = least_bit(power_of_two_scale(largest));
        let maximum = (f64::MAX_EXP - 1)
            .min(f64::MAX_EXP - 1 - largest_exponent)
            .min(least_bit(self.speed_scale_m_s) - (f64::MIN_EXP - 1));
        if maximum <= 0 {
            return None;
        }
        let sample = AffineNumerator::new(
            self.bounds,
            start_m,
            fine_m,
            self.faces.map(|rate| (rate, 1.0)),
        )?;
        let widening = sample.widening_for_small_rate(maximum);
        let rescale = |mut drive: Self, widening| {
            let factor = f64::from_bits(((widening + 1023) as u64) << 52);
            let widen = |rate: Compensated| {
                let scaled = rate.scaled_by(factor);
                (scaled.rounded().is_finite() && scaled.residual().is_finite()).then_some(scaled)
            };
            drive.faces = [widen(drive.faces[0])?, widen(drive.faces[1])?];
            drive.difference = widen(drive.difference)?;
            drive.gradient = widen(drive.gradient)?;
            drive.speed_scale_m_s /= factor;
            Some(drive)
        };
        let widened = rescale(self, widening).or_else(|| rescale(self, widening - 1))?;
        Some((widened, widened.speed_with_fine(start_m, fine_m)?))
    }

    fn blocks_plane(self, plane_m: Compensated, fine_m: Compensated, direction: f64) -> bool {
        if fine_m == Compensated::ZERO {
            if plane_m == self.bounds.lower_m {
                return self.faces[0].scaled_by(direction) <= Compensated::ZERO;
            }
            if plane_m == self.bounds.upper_m {
                return self.faces[1].scaled_by(direction) <= Compensated::ZERO;
            }
        }
        AffineNumerator::new(
            self.bounds,
            plane_m,
            fine_m,
            self.faces.map(|speed| (speed.scaled_by(direction), 1.0)),
        )
        .is_some_and(|numerator| numerator.sign().is_le())
    }

    fn speed_with_fine(self, offset_m: Compensated, fine_m: Compensated) -> Option<Compensated> {
        if self.retained_face_product
            || fine_m != Compensated::ZERO && self.gradient != Compensated::ZERO
            || opposing_face_rates(self.faces.map(Compensated::rounded))
        {
            if fine_m == Compensated::ZERO {
                if offset_m == self.bounds.lower_m {
                    return Some(self.faces[0]);
                }
                if offset_m == self.bounds.upper_m {
                    return Some(self.faces[1]);
                }
            }
            return AffineNumerator::new(
                self.bounds,
                offset_m,
                fine_m,
                self.faces.map(|rate| (rate, 1.0)),
            )?
            .compensated();
        }
        self.speed_from_near_face(offset_m)
    }

    fn speed_from_near_face(self, offset_m: Compensated) -> Option<Compensated> {
        let from_lower = offset_m.minus(self.bounds.lower_m);
        let from_upper = offset_m.minus(self.bounds.upper_m);
        let (face, distance) = if from_lower <= self.bounds.upper_m.minus(offset_m) {
            (self.faces[0], from_lower)
        } else {
            (self.faces[1], from_upper)
        };
        let displacement = distance.rounded() * self.length_scale_inv;
        let speed = if distance == Compensated::ZERO || self.gradient == Compensated::ZERO {
            face
        } else if displacement.abs() < f64::MIN_POSITIVE {
            let correction = distance.product_ratio(
                self.difference,
                Compensated::from_f64(self.bounds.size_m),
                1.0,
            );
            if face == Compensated::ZERO && correction == Compensated::ZERO {
                return None;
            }
            face.plus(correction)
        } else if face == Compensated::ZERO {
            // A cancelled face has no constant term. Keep a nonzero gap in
            // metres until after multiplying by the gradient.
            let speed = self.gradient.multiplied_by(distance);
            if speed == Compensated::ZERO {
                return None;
            }
            speed
        } else {
            // Evaluate the affine numerator before dividing by the span, so
            // a rounded fractional coordinate cannot perturb a true zero.
            let span = self.bounds.size_m * self.length_scale_inv;
            let leading = face
                .scaled_by(span)
                .plus(self.difference.scaled_by(displacement))
                .divided_by(span);
            let tail = self.gradient.scaled_by(distance.residual());
            if leading == Compensated::ZERO
                && tail == Compensated::ZERO
                && distance.residual() != 0.0
            {
                return None;
            }
            leading.plus(tail)
        };
        speed.rounded().is_finite().then_some(speed)
    }

    fn speed_upper(self, speed: Compensated, position_error_m: f64, time_error_s: f64) -> f64 {
        let gradient = bounds::multiply_upper(magnitude_upper(self.gradient), self.speed_scale_m_s);
        let speed_m_s = bounds::multiply_upper(magnitude_upper(speed), self.speed_scale_m_s);
        bounds::multiply_upper(
            bounds::add_upper(
                speed_m_s,
                bounds::multiply_upper(gradient, position_error_m),
            ),
            bounds::exp_upper(bounds::multiply_upper(gradient, time_error_s)),
        )
    }
}

#[derive(Clone, Copy)]
struct AxisMotion {
    drive: CommandedAxis,
    start_m: Compensated,
    fine_m: Compensated,
    start_speed: Compensated,
    gradient: f64,
}

impl AxisMotion {
    #[cfg(test)]
    fn new(field: AxisField, start_m: Compensated, command_m_s: f64) -> Option<Self> {
        Self::with_fine(field, start_m, Compensated::ZERO, command_m_s)
    }

    fn with_fine(
        field: AxisField,
        start_m: Compensated,
        fine_m: Compensated,
        command_m_s: f64,
    ) -> Option<Self> {
        use core::cmp::Ordering;
        if compare_plane(start_m, fine_m, field.bounds.lower_m) == Ordering::Less
            || compare_plane(start_m, fine_m, field.bounds.upper_m) == Ordering::Greater
        {
            return None;
        }
        let drive = CommandedAxis::new(field, command_m_s)?;
        let (drive, start_speed) = if let Some(speed) = drive.speed_with_fine(start_m, fine_m) {
            (drive, speed)
        } else {
            // A preceding stable hold can leave a nonzero rate below the
            // current scale's lattice. Try the same field in wider units.
            drive.widened_stable_start(start_m, fine_m)?
        };
        Some(Self {
            drive,
            start_m,
            fine_m,
            start_speed,
            gradient: drive.gradient.rounded(),
        })
    }

    fn event(self, finish_x_m: Option<Compensated>) -> Option<AxisEvent> {
        let finish = finish_x_m.filter(|&plane| {
            self.start_speed > Compensated::ZERO && plane <= self.drive.bounds.upper_m
        });
        let plane_m = if self.start_speed > Compensated::ZERO {
            finish.unwrap_or(self.drive.bounds.upper_m)
        } else {
            self.drive.bounds.lower_m
        };
        Some(AxisEvent {
            time: self.time_at(plane_m, Compensated::ZERO)?,
            plane_m,
            finish: finish.is_some(),
        })
    }

    /// Invert the flight to the complete represented coordinate.
    fn time_at(self, target_m: Compensated, target_fine_m: Compensated) -> Option<FlightTime> {
        if self.start_speed == Compensated::ZERO {
            return Some(FlightTime::Unreachable);
        }
        let direction = self.start_speed.rounded().signum();
        let (distance, widen) = self.flight_distance(target_m, target_fine_m, direction)?;
        if distance == Compensated::ZERO {
            return (widen != 1.0 || self.start_m == target_m)
                .then_some(FlightTime::Finite(Compensated::ZERO));
        }
        if distance < Compensated::ZERO || !distance.rounded().is_finite() {
            return None;
        }
        let end_speed = match self
            .drive
            .speed_with_fine(target_m, target_fine_m)
            .map(|speed| speed.scaled_by(direction))
        {
            Some(speed) if speed > Compensated::ZERO => speed,
            _ if self.drive.blocks_plane(target_m, target_fine_m, direction) => {
                return Some(FlightTime::Unreachable);
            }
            _ => return None,
        };
        // Integrating dx/v(x) gives distance divided by the logarithmic mean
        // of the directed endpoint speeds. At nearly equal speeds, the
        // mean differs from their midpoint by a term quadratic in the gap.
        let start_speed = self.start_speed.scaled_by(direction);
        let difference = end_speed.minus(start_speed);
        let relative = difference.divided_by_compensated(start_speed).rounded();
        let mean = if relative.abs() <= f64::EPSILON {
            start_speed.plus(difference.scaled_by(0.5))
        } else if relative.abs() <= 0.5 {
            start_speed.scaled_by(relative / relative.ln_1p())
        } else {
            let ratio = end_speed.rounded() / start_speed.rounded();
            let log_ratio = if ratio.is_normal() {
                ratio.ln()
            } else {
                end_speed.rounded().ln() - start_speed.rounded().ln()
            };
            difference.divided_by(log_ratio)
        };
        if !mean.rounded().is_finite() || mean <= Compensated::ZERO {
            return None;
        }
        let speed_scale_m_s = self.drive.speed_scale_m_s;
        let scaled_time = distance.divided_by_compensated(mean);
        let wide = widen != 1.0;
        let time_s = if wide {
            let inverse_scale = (1.0 / speed_scale_m_s) / widen;
            if inverse_scale == 0.0 {
                return None;
            }
            distance.product_ratio(Compensated::ONE, mean, inverse_scale)
        } else if speed_scale_m_s > 1.0
            || speed_scale_m_s < 1.0 && scaled_time.rounded() < f64::MIN_POSITIVE
        {
            // Keep the exponent of the mean separate from its significand
            // so neither a physical speed nor the scaled time narrows first.
            distance.product_ratio(Compensated::ONE, mean, 1.0 / speed_scale_m_s)
        } else {
            scaled_time.divided_by(speed_scale_m_s)
        };
        if time_s.rounded() == f64::INFINITY {
            Some(FlightTime::Overflow)
        } else if time_s.residual().is_finite()
            && (time_s > Compensated::ZERO || time_s == Compensated::ZERO && self.gradient == 0.0)
        {
            Some(if target_fine_m == Compensated::ZERO {
                self.retain_subnormal_phase(target_m, time_s, distance, wide)
            } else {
                FlightTime::Finite(time_s)
            })
        } else {
            None
        }
    }

    fn retain_subnormal_phase(
        self,
        plane_m: Compensated,
        time_s: Compensated,
        distance: Compensated,
        wide: bool,
    ) -> FlightTime {
        if time_s.rounded() > f64::MIN_POSITIVE {
            return FlightTime::Finite(time_s);
        }
        let Some(flight) = self.constant_flight(plane_m, Compensated::ZERO) else {
            return FlightTime::Finite(time_s);
        };
        if flight.order(DyadicFlight::clock_mark(time_s)).is_eq() {
            return FlightTime::Finite(time_s);
        }
        let distance = if wide {
            distance
        } else {
            distance.scaled_by(FINE_SCALE)
        };
        let lifted_s = distance.product_ratio(
            Compensated::ONE,
            flight.rate,
            1.0 / self.drive.speed_scale_m_s,
        );
        let estimated_s = if lifted_s.rounded().is_finite() && lifted_s.residual().is_finite() {
            Compensated::from_f64(round_sum([], [lifted_s.rounded(), lifted_s.residual()]))
        } else {
            time_s
        };
        if flight.order(DyadicFlight::clock_mark(estimated_s)).is_eq() {
            return FlightTime::Finite(estimated_s);
        }
        let lifted_s = (lifted_s > Compensated::ZERO
            && lifted_s.rounded().is_finite()
            && lifted_s.residual().is_finite()
            && flight
                .order(DyadicFlight::clock_mark_lifted(Compensated::ZERO, lifted_s))
                .is_eq())
        .then_some(lifted_s);
        FlightTime::OffLattice {
            estimated_s,
            lifted_s,
        }
    }

    fn flight_distance(
        self,
        target_m: Compensated,
        target_fine_m: Compensated,
        direction: f64,
    ) -> Option<(Compensated, f64)> {
        if self.fine_m == Compensated::ZERO && target_fine_m == Compensated::ZERO {
            return Some((target_m.minus(self.start_m).scaled_by(direction), 1.0));
        }
        // Accumulate both coordinates before narrowing the distance. Their
        // leading words can cancel exactly when both round to the same face.
        let (distance, [a, b]) = self.directed_gap(target_m, direction);
        let tail = [
            a,
            b,
            direction * target_fine_m.rounded(),
            direction * target_fine_m.residual(),
        ];
        Some((widened_residual(distance, tail)?, FINE_SCALE))
    }

    fn distance_lost_a_component(self, plane: Compensated) -> bool {
        let direction = self.start_speed.rounded().signum();
        let Some((distance, widen)) = self.flight_distance(plane, Compensated::ZERO, direction)
        else {
            return true;
        };
        let ([a, b, c, d], [e, f]) = self.directed_gap(plane, direction);
        if widen == 1.0 {
            !sum_sign([a, b, c, d, -distance.rounded(), -distance.residual()], []).is_eq()
        } else {
            !sum_sign(
                [a, b, c, d],
                [e, f, -distance.rounded(), -distance.residual()],
            )
            .is_eq()
        }
    }

    fn directed_gap(self, plane: Compensated, direction: f64) -> ([f64; 4], [f64; 2]) {
        (
            [
                plane.rounded(),
                -self.start_m.rounded(),
                plane.residual(),
                -self.start_m.residual(),
            ]
            .map(|term| direction * term),
            [-self.fine_m.rounded(), -self.fine_m.residual()].map(|term| direction * term),
        )
    }

    fn constant_flight(self, plane_m: Compensated, clock: Compensated) -> Option<DyadicFlight> {
        if self.gradient != 0.0 || self.start_speed == Compensated::ZERO {
            return None;
        }
        let direction = self.start_speed.rounded().signum();
        let (displacement, widened) = self.directed_gap(plane_m, direction);
        Some(DyadicFlight {
            clock,
            displacement,
            widened,
            rate: self.start_speed.scaled_by(direction),
            scale: self.drive.speed_scale_m_s,
        })
    }

    fn same_affine_flight(self, plane: Compensated, other: Self, other_plane: Compensated) -> bool {
        let profile = |motion: Self| {
            let [lower, upper] = motion.drive.faces;
            if motion.start_speed > Compensated::ZERO {
                (motion.drive.bounds.lower_m, [lower, upper])
            } else {
                (
                    motion.drive.bounds.upper_m,
                    [upper.scaled_by(-1.0), lower.scaled_by(-1.0)],
                )
            }
        };
        let (origin, faces) = profile(self);
        let (other_origin, other_faces) = profile(other);
        let equal_gap = |plane, other_plane| {
            let ([a, b, c, d], [e, f]) =
                self.directed_gap(plane, self.start_speed.rounded().signum());
            let ([g, h, i, j], [k, l]) =
                other.directed_gap(other_plane, other.start_speed.rounded().signum());
            sum_sign([a, b, c, d, -g, -h, -i, -j], [e, f, -k, -l]).is_eq()
        };
        // Equal sampled speeds may hide different affine profiles. Compare
        // original oriented face rates and both points in that profile.
        self.drive.speed_scale_m_s == other.drive.speed_scale_m_s
            && self.drive.bounds.size_m == other.drive.bounds.size_m
            && faces == other_faces
            && equal_gap(origin, other_origin)
            && equal_gap(plane, other_plane)
    }

    fn direction_resolved(self, position_error_m: f64) -> bool {
        // A stationary constant field remains stationary at any position.
        self.gradient == 0.0 || position_error_m == 0.0 || self.speed_lower(position_error_m) > 0.0
    }

    fn speed_lower(self, position_error_m: f64) -> f64 {
        let start = self.start_speed.rounded().abs().next_down();
        let gradient = if self.gradient == 0.0 {
            0.0
        } else {
            magnitude_upper(self.drive.gradient).next_up()
        };
        let speed_error = bounds::multiply_upper(gradient, position_error_m);
        (start - speed_error).next_down()
    }

    /// Certify a nonfinite candidate in distance units on both sides of
    /// its starting enclosure, through the latest possible limiting event.
    fn stays_clear(
        self,
        finish_x_m: Option<Compensated>,
        clock_s: Compensated,
        limit_s: Compensated,
        limit_error_s: f64,
        position_error_m: f64,
    ) -> bool {
        if !position_error_m.is_finite() {
            return false;
        }
        let bounds = self.drive.bounds;
        let upper_m = finish_x_m
            .filter(|&finish| finish < bounds.upper_m)
            .unwrap_or(bounds.upper_m);
        let directed = self.direction_resolved(position_error_m);
        let planes = [
            (bounds.lower_m, -1.0, true),
            (upper_m, 1.0, upper_m == bounds.upper_m),
        ];
        planes.into_iter().all(|(plane, direction, is_face)| {
            // An autonomous affine flight cannot reverse in finite time.
            // A nonpositive directed rate at the plane is a barrier for
            // every starting point on its near side.
            if directed && self.start_speed.scaled_by(direction) <= Compensated::ZERO
                || self.drive.blocks_plane(plane, Compensated::ZERO, direction)
            {
                let ([a, b, c, d], widened) = self.directed_gap(plane, direction);
                return is_face || sum_sign([a, b, c, d, -position_error_m], widened).is_gt();
            }
            let remaining_s = limit_s.minus(clock_s);
            let clock_error_s = bounds::add_upper(
                limit_error_s,
                bounds::sum_error(clock_s, remaining_s, limit_s),
            );
            let duration_s = if clock_error_s == 0.0 {
                remaining_s
            } else {
                Compensated::from_f64(bounds::add_upper(
                    remaining_s.rounded(),
                    bounds::add_upper(remaining_s.residual().max(0.0), clock_error_s),
                ))
            };
            duration_s.rounded().is_finite()
                && duration_s >= Compensated::ZERO
                && self.stays_short_of(plane, direction, duration_s, position_error_m)
        })
    }

    fn stays_short_of(
        self,
        plane_m: Compensated,
        direction: f64,
        duration_s: Compensated,
        position_error_m: f64,
    ) -> bool {
        let rate_upper = if self.gradient == 0.0 {
            // Keep the exact directed rate in scaled units.
            self.start_speed.scaled_by(direction)
        } else {
            // In a scalar affine field the nearest admissible start
            // arrives first. Its speed until arrival is bounded by the
            // face rates in this voxel.
            let max_speed = self
                .drive
                .faces
                .map(|rate| rate.scaled_by(direction))
                .into_iter()
                .filter(|&rate| rate > Compensated::ZERO)
                .map(magnitude_upper)
                .fold(0.0, f64::max);
            Compensated::from_f64(max_speed)
        };
        if !rate_upper.rounded().is_finite() {
            return false;
        }
        let ([a, b, c, d], widened) = self.directed_gap(plane_m, direction);
        sum_sign_with_scaled_product(
            [a, b, c, d, -position_error_m],
            widened,
            duration_s,
            rate_upper.scaled_by(-1.0),
            self.drive.speed_scale_m_s,
        ) == Some(Ordering::Greater)
    }

    fn start_time_error(self, position_error_m: f64) -> f64 {
        if position_error_m == 0.0 {
            return 0.0;
        }
        let minimum = self.speed_lower(position_error_m);
        if minimum <= 0.0 {
            // A possible change in direction may introduce a different event.
            return f64::INFINITY;
        }
        bounds::divide_upper(
            bounds::divide_upper(position_error_m, minimum),
            self.drive.speed_scale_m_s,
        )
    }

    fn arrival_error(
        self,
        target_m: Compensated,
        target_fine_m: Compensated,
        time_s: Compensated,
        position_error_m: f64,
    ) -> f64 {
        let start_error = self.start_time_error(position_error_m);
        if self.gradient == 0.0 {
            let (residual_m, _, minimum) = self.constant_residual(target_m, target_fine_m, time_s);
            let local_error = if residual_m > 0.0 && minimum <= 0.0 {
                f64::INFINITY
            } else {
                bounds::divide_upper(residual_m, minimum)
            };
            return bounds::add_upper(start_error, local_error);
        }
        if time_s == Compensated::ZERO {
            return start_error;
        }
        let direction = self.start_speed.rounded().signum();
        if self.drive.retained_face_product
            && let Some(error) =
                self.near_uniform_arrival_error(target_m, target_fine_m, time_s, direction)
        {
            return bounds::add_upper(start_error, error);
        }
        let Some(end) = self.drive.speed_with_fine(target_m, target_fine_m) else {
            return f64::INFINITY;
        };
        let Some((distance_m, widen)) = self.flight_distance(target_m, target_fine_m, direction)
        else {
            return f64::INFINITY;
        };
        let local_error = bounds::flight_error(
            distance_m,
            self.start_speed.scaled_by(direction),
            end.scaled_by(direction),
            self.drive.speed_scale_m_s * widen,
            time_s,
        );
        bounds::add_upper(start_error, local_error)
    }

    fn near_uniform_arrival_error(
        self,
        target_m: Compensated,
        target_fine_m: Compensated,
        time_s: Compensated,
        direction: f64,
    ) -> Option<f64> {
        let drive = self.drive;
        let minimum = drive
            .faces
            .map(|face| (direction * face.rounded() - face.residual().abs()).next_down())
            .into_iter()
            .fold(f64::INFINITY, f64::min);
        if minimum <= 0.0 {
            return None;
        }
        let spread = magnitude_upper(drive.difference);
        let relative = bounds::divide_upper(spread, minimum);
        if relative > f64::EPSILON {
            return None;
        }
        // The exact logarithmic mean lies between the harmonic and
        // arithmetic means. Their difference is at most spread²/(4*minimum).
        let mean_error = bounds::multiply_upper(bounds::multiply_upper(0.25, spread), relative);
        let duration = bounds::multiply_upper(magnitude_upper(time_s), drive.speed_scale_m_s);
        let residual = affine_mean_residual(
            drive.bounds,
            (self.start_m, self.fine_m),
            (target_m, target_fine_m),
            drive.faces,
            time_s,
            drive.speed_scale_m_s,
        )?;
        let error_m = bounds::add_upper(residual, bounds::multiply_upper(mean_error, duration));
        let error_s = bounds::divide_upper(
            bounds::divide_upper(error_m, minimum),
            drive.speed_scale_m_s,
        );
        error_s.is_finite().then_some(error_s)
    }

    /// Compute the distance residual at the represented clock. This detects a
    /// third word lost by either a quotient at a face or a forward update.
    /// The residual and minimum speed are both in the returned length scale.
    fn constant_residual(
        self,
        arrived_m: Compensated,
        arrived_fine_m: Compensated,
        duration_s: Compensated,
    ) -> (f64, f64, f64) {
        let speed_high = self.start_speed.rounded();
        let speed_low = self.start_speed.residual();
        let speed_scale = self.drive.speed_scale_m_s;
        let use_fine = (speed_high * (speed_scale * FINE_SCALE)).is_finite();
        let widen = if use_fine { FINE_SCALE } else { 1.0 };
        if speed_scale > 1.0 || !use_fine {
            // Physical or widened rates may overflow even when the
            // displacement and every retained coordinate fit. Compare
            // the whole product and all coordinate components first.
            let residual = sum_error_with_scaled_product(
                [
                    arrived_m.rounded(),
                    -self.start_m.rounded(),
                    arrived_m.residual(),
                    -self.start_m.residual(),
                ],
                [
                    arrived_fine_m.rounded(),
                    -self.fine_m.rounded(),
                    arrived_fine_m.residual(),
                    -self.fine_m.residual(),
                ],
                self.start_speed.scaled_by(-1.0),
                duration_s,
                speed_scale,
                use_fine,
            );
            let normalized_lower = (speed_high.abs() - speed_low.abs()).next_down().max(0.0);
            let rate_lower = (normalized_lower * (speed_scale * widen))
                .next_down()
                .max(0.0);
            return (residual.unwrap_or(f64::INFINITY), widen, rate_lower);
        }
        let rate_scale = speed_scale * widen;
        let high = speed_high * rate_scale;
        let low = speed_low * rate_scale;
        let scaled_error = bounds::add_upper(
            bounds::product_error(speed_high, rate_scale),
            bounds::product_error(speed_low, rate_scale),
        );
        let rate_lower = ((high.abs() - low.abs()).next_down() - scaled_error).next_down();
        let major = duration_s.rounded();
        let minor = duration_s.residual();
        let mut residual = bounds::multiply_upper(scaled_error, magnitude_upper(duration_s));
        let terms = [(high, major), (high, minor), (low, major), (low, minor)];
        let [a, b, c, d] = terms.map(|(rate, time)| {
            residual = bounds::add_upper(residual, bounds::product_error(rate, time));
            Compensated::product(-rate, time)
        });
        let (_, distance_error) = bounds::exact_sum([
            arrived_m.rounded() * widen,
            -self.start_m.rounded() * widen,
            arrived_m.residual() * widen,
            -self.start_m.residual() * widen,
            arrived_fine_m.rounded(),
            -self.fine_m.rounded(),
            arrived_fine_m.residual(),
            -self.fine_m.residual(),
            a.rounded(),
            a.residual(),
            b.rounded(),
            b.residual(),
            c.rounded(),
            c.residual(),
            d.rounded(),
            d.residual(),
        ]);
        (
            bounds::add_upper(residual, distance_error),
            widen,
            rate_lower,
        )
    }

    fn retains_increment(
        self,
        arrived_m: Compensated,
        fine_m: Compensated,
        duration_s: Compensated,
    ) -> bool {
        if self.start_speed == Compensated::ZERO || duration_s == Compensated::ZERO {
            return true;
        }
        if arrived_m == self.start_m && fine_m == self.fine_m {
            return false;
        }
        if fine_m != self.fine_m
            && sum_sign(
                [
                    arrived_m.rounded(),
                    -self.start_m.rounded(),
                    arrived_m.residual(),
                    -self.start_m.residual(),
                ],
                [
                    fine_m.rounded(),
                    -self.fine_m.rounded(),
                    fine_m.residual(),
                    -self.fine_m.residual(),
                ],
            )
            .is_eq()
        {
            return false;
        }
        let recorded = arrived_m.minus(self.start_m);
        if self.gradient == 0.0 && arrived_m.rounded() == self.start_m.rounded() {
            let magnitude = self
                .start_m
                .residual()
                .abs()
                .max(arrived_m.residual().abs());
            let spacing = magnitude.next_up() - magnitude;
            if spacing >= f64::MIN_POSITIVE && recorded.rounded().abs() <= spacing {
                return self.constant_residual(arrived_m, fine_m, duration_s).0 == 0.0;
            }
        }
        true
    }

    fn growth_upper(self, duration_s: Compensated, uncertainty_s: f64) -> f64 {
        if self.gradient == 0.0 {
            return 1.0;
        }
        let radius_s = bounds::add_upper(duration_s.residual().abs(), uncertainty_s);
        let exponent_upper = if self.gradient > 0.0 {
            let late_s = bounds::add_upper(duration_s.rounded(), radius_s);
            let scaled = bounds::multiply_upper(late_s, self.drive.speed_scale_m_s);
            bounds::multiply_upper(scaled, self.gradient.next_up())
        } else {
            let early_s = (duration_s.rounded() - radius_s).next_down().max(0.0);
            let scaled = (early_s * self.drive.speed_scale_m_s).next_down().max(0.0);
            (scaled * self.gradient.next_up()).next_up()
        };
        bounds::exp_upper(exponent_upper)
    }

    fn terminal_enclosure_m(
        self,
        duration_s: Compensated,
        start_error_m: f64,
        mut time_errors_s: [f64; 2],
    ) -> [f64; 2] {
        // An initial error grows by the scalar affine flow derivative.
        // The velocity has one sign along the nominal arc, so a clipped
        // arrival can contribute to only one end of the position interval.
        if self.start_speed < Compensated::ZERO {
            time_errors_s.swap(0, 1);
        }
        let errors_m = time_errors_s.map(|error_s| {
            let timing_m = bounds::multiply_upper(
                bounds::multiply_upper(magnitude_upper(self.start_speed), error_s),
                self.drive.speed_scale_m_s,
            );
            bounds::add_upper(start_error_m, timing_m)
        });
        if self.gradient == 0.0 || errors_m == [0.0; 2] {
            return errors_m;
        }
        let growth = self.growth_upper(duration_s, time_errors_s[0].max(time_errors_s[1]));
        errors_m.map(|error_m| bounds::multiply_upper(error_m, growth))
    }

    fn affine_projection_error(
        self,
        arrived_m: Compensated,
        arrived_fine_m: Compensated,
        duration_s: Compensated,
    ) -> [f64; 2] {
        if self.gradient == 0.0
            || self.start_speed == Compensated::ZERO
            || duration_s == Compensated::ZERO
                && (arrived_m, arrived_fine_m) == (self.start_m, self.fine_m)
        {
            return [0.0; 2];
        }
        let error_m = self.inverse_projection_error(arrived_m, arrived_fine_m, duration_s);
        if error_m.is_finite() || self.gradient > 0.0 {
            return [error_m; 2];
        }

        // A stored point can round to the stable equilibrium, where the
        // inverse flight has no finite time. Bound both distances to the
        // equilibrium using |v| / |a| in the same scaled field.
        let drive = self.drive;
        let numerator = |point_m, fine_m| {
            AffineNumerator::new(
                drive.bounds,
                point_m,
                fine_m,
                drive.faces.map(|rate| (rate, 1.0)),
            )
        };
        let Some(start) = numerator(self.start_m, self.fine_m) else {
            return [error_m; 2];
        };
        let Some(sample) = numerator(arrived_m, arrived_fine_m) else {
            return [error_m; 2];
        };
        let difference = drive.difference;
        let minimum_change = (difference.rounded().abs() - difference.residual().abs()).next_down();
        let minimum_gradient = (minimum_change / drive.bounds.size_m).next_down();
        if minimum_gradient <= 0.0 {
            return [error_m; 2];
        }
        let remaining_speed = bounds::multiply_upper(
            start.rounded().abs().next_up(),
            self.growth_upper(duration_s, 0.0),
        );
        if sample.sign().is_eq() {
            let gap_m = bounds::divide_upper(remaining_speed, minimum_gradient);
            // Finite time leaves the true sample on its starting side.
            return if start.sign().is_lt() {
                [0.0, gap_m]
            } else {
                [gap_m, 0.0]
            };
        }
        let speed_sum = bounds::add_upper(sample.rounded().abs().next_up(), remaining_speed);
        [bounds::divide_upper(speed_sum, minimum_gradient); 2]
    }

    fn propagated_error(
        self,
        arrived_m: Compensated,
        arrived_fine_m: Compensated,
        duration_s: Compensated,
        position_error_m: f64,
    ) -> f64 {
        if self.start_speed == Compensated::ZERO && position_error_m == 0.0 {
            return 0.0;
        }
        if self.gradient == 0.0 {
            let (residual, widen, _) =
                self.constant_residual(arrived_m, arrived_fine_m, duration_s);
            return bounds::add_upper(position_error_m, bounds::divide_upper(residual, widen));
        }
        let [below_m, above_m] =
            self.affine_projection_error(arrived_m, arrived_fine_m, duration_s);
        let inherited_m =
            bounds::multiply_upper(position_error_m, self.growth_upper(duration_s, 0.0));
        bounds::add_upper(inherited_m, below_m.max(above_m))
    }

    fn inverse_projection_error(
        self,
        arrived_m: Compensated,
        arrived_fine_m: Compensated,
        duration_s: Compensated,
    ) -> f64 {
        if self.is_short_affine_flight(duration_s) {
            let (residual, widen, _) =
                self.constant_residual(arrived_m, arrived_fine_m, duration_s);
            // The omitted curvature is below the widened lattice.
            return bounds::add_upper(bounds::divide_upper(residual, widen), MIN_METRE);
        }
        // The inverse arrival encloses the forward affine calculation at
        // the nominal duration, including when the coordinate was snapped.
        let Some(FlightTime::Finite(time_s)) = self.time_at(arrived_m, arrived_fine_m) else {
            return f64::INFINITY;
        };
        let gap = time_s.minus(duration_s);
        let clock_error = bounds::add_upper(gap.rounded().abs(), gap.residual().abs());
        let arc_error_s = bounds::add_upper(
            clock_error,
            self.arrival_error(arrived_m, arrived_fine_m, time_s, 0.0),
        );
        let start_speed = magnitude_upper(self.start_speed);
        let speed = bounds::multiply_upper(start_speed, self.growth_upper(duration_s, arc_error_s));
        let drift_m = bounds::multiply_upper(
            bounds::multiply_upper(arc_error_s, self.drive.speed_scale_m_s),
            speed,
        );
        let projected_m = arrived_m.minus(self.start_m).rounded().abs();
        // The inverse flight bounds the affine motion through the stored
        // point. A subnormal projection additionally needs one outward
        // metre quantum so that rounding never supplies a zero radius.
        let projection_m = if projected_m < f64::MIN_POSITIVE
            && (projected_m > 0.0 || arrived_fine_m != self.fine_m)
        {
            MIN_METRE
        } else {
            0.0
        };
        bounds::add_upper(drift_m, projection_m)
    }

    fn synchronized_error(
        self,
        outgoing: CommandedAxis,
        point_m: Compensated,
        point_fine_m: Compensated,
        incoming_error_m: f64,
        phase_error_s: f64,
    ) -> Option<f64> {
        let incoming = self.drive;
        let left = incoming.speed_with_fine(point_m, point_fine_m)?;
        let right = outgoing.speed_with_fine(point_m, point_fine_m)?;
        let scale = incoming.speed_scale_m_s.max(outgoing.speed_scale_m_s);
        let jump = left
            .scaled_by(incoming.speed_scale_m_s / scale)
            .minus(right.scaled_by(outgoing.speed_scale_m_s / scale));
        let velocity_jump_m_s = bounds::multiply_upper(magnitude_upper(jump), scale);
        let old_gradient =
            bounds::multiply_upper(magnitude_upper(incoming.gradient), incoming.speed_scale_m_s);
        let new_gradient =
            bounds::multiply_upper(magnitude_upper(outgoing.gradient), outgoing.speed_scale_m_s);
        let speed_near_crossing_m_s = incoming.speed_upper(left, incoming_error_m, phase_error_s);
        let radius_m = bounds::add_upper(
            incoming_error_m,
            bounds::multiply_upper(speed_near_crossing_m_s, phase_error_s),
        );
        let max_jump_m_s = bounds::add_upper(
            velocity_jump_m_s,
            bounds::multiply_upper(bounds::add_upper(old_gradient, new_gradient), radius_m),
        );
        // Extend the outgoing flow back or forward to the nominal crossing
        // time. The difference from the incoming extension is bounded by
        // the velocity jump over that short interval, with affine growth.
        let extension_m = bounds::multiply_upper(
            bounds::multiply_upper(max_jump_m_s, phase_error_s),
            bounds::exp_upper(bounds::multiply_upper(new_gradient, phase_error_s)),
        );
        Some(bounds::add_upper(incoming_error_m, extension_m))
    }

    fn position_with_fine(self, time_s: Compensated) -> Option<(Compensated, Compensated)> {
        if time_s == Compensated::ZERO || self.start_speed == Compensated::ZERO {
            return Some((self.start_m, self.fine_m));
        }
        if self.gradient != 0.0 {
            if self.is_short_affine_flight(time_s) {
                return self.bounded_short_position(time_s);
            }
            return self.position_after(time_s);
        }
        let speed_scale_m_s = self.drive.speed_scale_m_s;
        // Even a normal displacement can have an FMA residual smaller
        // than one subnormal. Decide on the operands before multiplying.
        if scaled_product_needs_widening(time_s, self.start_speed, speed_scale_m_s) {
            let (position, fine_m) = add_scaled_product(
                self.start_m,
                self.fine_m,
                time_s,
                Compensated::ZERO,
                self.start_speed,
                speed_scale_m_s,
            )?;
            return self.interior(position, fine_m);
        }
        let movement = time_s
            .scaled_by(speed_scale_m_s)
            .multiplied_by(self.start_speed);
        if !movement.rounded().is_finite() || !movement.residual().is_finite() {
            return None;
        }
        let (position, fine_m) = add_position_words(self.start_m, movement, self.fine_m)?;
        self.interior(position, fine_m)
    }

    fn sample_position(
        self,
        time_s: Compensated,
        error_fine_m: f64,
        command_m_s: f64,
        report_offsets: ReportOffsets,
        readouts: impl Fn(Compensated, Compensated) -> [f64; 3],
    ) -> Option<AxisEstimate> {
        if time_s == Compensated::ZERO {
            return Some((self.start_m, self.fine_m, Some(error_fine_m)));
        }
        if self.start_speed != Compensated::ZERO
            && self.gradient < 0.0
            && opposing_face_rates(self.drive.faces.map(Compensated::rounded))
        {
            let gap = self
                .start_speed
                .product_ratio(Compensated::ONE, self.drive.gradient, 1.0);
            if (gap.rounded().abs() <= f64::MIN_POSITIVE || gap.residual().is_subnormal())
                && !self.is_short_affine_flight(time_s)
            {
                // Keep the full equilibrium and gap even when the quotient
                // would erase a fractional quantum in ordinary units.
                let drive = self.drive;
                let exponent = decay_exponent(
                    drive.difference,
                    drive.bounds.size_m,
                    time_s,
                    drive.speed_scale_m_s,
                )?;
                let sample = bounded_decay_position(
                    drive.bounds,
                    (self.start_m, self.fine_m),
                    drive.faces,
                    bounds::decay_attenuation(exponent)?,
                    error_fine_m,
                    (command_m_s, drive.speed_scale_m_s),
                    report_offsets,
                )?;
                let (point, fine) = self.interior(sample.point_m, sample.fine_m)?;
                let observed = readouts(point, fine);
                return (observed[0].to_bits() == sample.readouts[0].to_bits()
                    && observed[1].to_bits() == sample.readouts[1].to_bits()
                    && observed[2] == sample.readouts[2])
                    .then_some((point, fine, Some(sample.error_fine_m)));
            }
        }
        let (point, fine) = self.position_with_fine(time_s)?;
        let retained_error = (self.start_speed == Compensated::ZERO
            && (self.gradient == 0.0 || error_fine_m == 0.0)
            && error_fine_m.is_finite())
        .then_some(error_fine_m);
        Some((point, fine, retained_error))
    }

    fn position_with_retained_time(
        self,
        duration_s: Compensated,
        lifted_s: Compensated,
    ) -> Option<(Compensated, Compensated)> {
        if self.gradient != 0.0
            || !sum_sign(
                [duration_s.rounded(), duration_s.residual()],
                [lifted_s.rounded(), lifted_s.residual()],
            )
            .is_gt()
        {
            return None;
        }
        let (point, fine) = add_scaled_product(
            self.start_m,
            self.fine_m,
            duration_s,
            lifted_s,
            self.start_speed,
            self.drive.speed_scale_m_s,
        )?;
        self.interior(point, fine)
    }

    /// Keep a nominal affine sample only if the retained phase cannot
    /// change a rounded readout or reach another boundary.
    fn affine_terminal_position(
        self,
        duration_s: Compensated,
        lifted_s: Compensated,
        finish_m: Option<Compensated>,
        (error_fine_m, command_m_s): (f64, f64),
        report_offsets: ReportOffsets,
        readouts: impl Fn(Compensated, Compensated) -> [f64; 3],
    ) -> Option<(Compensated, Compensated)> {
        let (point, fine, stable_error) = self.sample_position(
            duration_s,
            error_fine_m,
            command_m_s,
            report_offsets,
            &readouts,
        )?;
        if lifted_s == Compensated::ZERO {
            return Some((point, fine));
        }
        if duration_s <= Compensated::ZERO
            || !sum_sign(
                [duration_s.rounded(), duration_s.residual()],
                [lifted_s.rounded(), lifted_s.residual()],
            )
            .is_gt()
        {
            return None;
        }
        let phase_bound_s = bounds::divide_upper(magnitude_upper(lifted_s), FINE_SCALE);
        let maximum = self
            .drive
            .faces
            .map(magnitude_upper)
            .into_iter()
            .fold(0.0, f64::max);
        let maximum_m_s = bounds::multiply_upper(maximum, self.drive.speed_scale_m_s);
        let radius = bounds::add_upper(
            bounds::multiply_upper(phase_bound_s, maximum_m_s),
            stable_error.map_or(0.0, |error| bounds::divide_upper(error, FINE_SCALE)),
        );
        if !radius.is_finite() {
            return None;
        }
        let (lo_m, lo_fine) = add_position_words(point, Compensated::from_f64(-radius), fine)?;
        let (hi_m, hi_fine) = add_position_words(point, Compensated::from_f64(radius), fine)?;
        self.interior(lo_m, lo_fine)?;
        self.interior(hi_m, hi_fine)?;
        let nominal = readouts(point, fine);
        (readouts(lo_m, lo_fine) == nominal
            && readouts(hi_m, hi_fine) == nominal
            && finish_m.is_none_or(|plane| compare_plane(hi_m, hi_fine, plane).is_lt()))
        .then_some((point, fine))
    }

    fn project_widened(self, movement: Compensated) -> Option<(Compensated, Compensated)> {
        let widened = [
            self.fine_m.rounded(),
            self.fine_m.residual(),
            movement.rounded(),
            movement.residual(),
        ];
        if !widened.into_iter().all(f64::is_finite) {
            return None;
        }
        let rounded = round_sum([], widened);
        if !rounded.is_finite() {
            return None;
        }
        let position = self.start_m.plus(Compensated::from_f64(rounded));
        if !position.rounded().is_finite() || !position.residual().is_finite() {
            return None;
        }
        // The position addition can lose even a representable increment if
        // it falls between adjacent values of the coordinate's low word.
        let fine_m = widened_residual(
            [
                self.start_m.rounded(),
                self.start_m.residual(),
                -position.rounded(),
                -position.residual(),
            ],
            widened,
        )?;
        self.interior(position, fine_m)
    }

    fn bounded_short_position(self, time_s: Compensated) -> Option<(Compensated, Compensated)> {
        let scale = self.drive.speed_scale_m_s;
        let signed_gradient = self.gradient.signum();
        let lower_gradient = self.gradient.abs().next_down();
        let upper_gradient = self.gradient.abs().next_up();
        if !upper_gradient.is_finite() {
            return None;
        }
        let span_m = Compensated::from_f64(self.drive.bounds.size_m);
        let difference = self.drive.difference.scaled_by(-signed_gradient);
        let compared_to_gradient = |estimate| {
            sum_sign_with_scaled_product(
                [difference.rounded(), difference.residual()],
                [],
                Compensated::from_f64(estimate),
                span_m,
                1.0,
            )
        };
        if compared_to_gradient(lower_gradient)?.is_gt()
            || compared_to_gradient(upper_gradient)?.is_lt()
        {
            return None;
        }
        let elapsed_s = time_s.rounded();
        let early_s = if time_s.residual() < 0.0 {
            elapsed_s.next_down()
        } else {
            elapsed_s
        };
        let late_s = if time_s.residual() > 0.0 {
            elapsed_s.next_up()
        } else {
            elapsed_s
        };
        if !late_s.is_finite() {
            return None;
        }
        let correction = |time_s, gradient, upper| {
            if time_s == 0.0 || gradient == 0.0 {
                return Some((Compensated::ZERO, 0));
            }
            let (coefficient, exponent) = Compensated::from_f64(time_s)
                .normalized_scaled_product(Compensated::from_f64(gradient), scale);
            if exponent > -56 {
                return None;
            }
            let midpoint = 0.5_f64;
            let leading = coefficient.rounded();
            let bound = if upper {
                let leading = if coefficient.residual() > 0.0 {
                    leading.next_up()
                } else {
                    leading
                };
                (leading * midpoint.next_up()).next_up()
            } else {
                let leading = if coefficient.residual() < 0.0 {
                    leading.next_down()
                } else {
                    leading
                };
                (leading * midpoint.next_down()).next_down()
            };
            Some((Compensated::from_f64(signed_gradient * bound), exponent))
        };
        // For |x| < 2^-54, ((exp(x) - 1)/x - 1)/x lies between the
        // binary64 neighbors of 1/2. Keep the exponent separate to compare
        // this correction with the full starting-rate residual.
        let near = correction(early_s, lower_gradient, false)?;
        let far = correction(late_s, upper_gradient, true)?;
        let starting_rate = AffineNumerator::new(
            self.drive.bounds,
            self.start_m,
            self.fine_m,
            self.drive.faces.map(|rate| (rate, 1.0)),
        )?;
        let direction = starting_rate.sign();
        if direction.is_eq() {
            return None;
        }
        let speeds = starting_rate.bounded_rate()?;
        let increases_displacement = direction.is_lt() == signed_gradient.is_sign_negative();
        let corrections = if increases_displacement {
            [near, far]
        } else {
            [far, near]
        };
        let (point, fine) = short_affine_position(
            self.start_m,
            self.fine_m,
            time_s,
            speeds,
            scale,
            corrections,
        )?;
        self.interior(point, fine)
    }

    fn interior(
        self,
        position: Compensated,
        fine_m: Compensated,
    ) -> Option<(Compensated, Compensated)> {
        use core::cmp::Ordering;
        let inside = compare_plane(position, fine_m, self.drive.bounds.lower_m)
            == Ordering::Greater
            && compare_plane(position, fine_m, self.drive.bounds.upper_m) == Ordering::Less;
        inside.then_some((position, fine_m))
    }

    fn is_short_affine_flight(self, time_s: Compensated) -> bool {
        let scaled_time = time_s.scaled_by(self.drive.speed_scale_m_s);
        let scaled_duration = magnitude_upper(scaled_time).next_up();
        let exponent =
            bounds::multiply_upper(magnitude_upper(self.drive.gradient), scaled_duration);
        // At this exponent the correction to a subnormal displacement is
        // smaller than one quantum even in the widened units.
        exponent <= MAX_LINEARIZED_EXPONENT
            && bounds::multiply_upper(magnitude_upper(self.start_speed), scaled_duration)
                < f64::MIN_POSITIVE
    }

    fn position_after(self, time_s: Compensated) -> Option<(Compensated, Compensated)> {
        if time_s == Compensated::ZERO || self.start_speed == Compensated::ZERO {
            return Some((self.start_m, self.fine_m));
        }
        let speed_scale_m_s = self.drive.speed_scale_m_s;
        let scaled_time = time_s.scaled_by(speed_scale_m_s);
        if !scaled_time.rounded().is_finite()
            || scaled_time.scaled_by(1.0 / speed_scale_m_s) != time_s
        {
            return self.position_with_unscaled_time(time_s);
        }
        let exponent = self.gradient * scaled_time.rounded();
        if self.drive.retained_face_product && exponent.abs() <= f64::EPSILON {
            let leading = self.start_speed.multiplied_by(scaled_time);
            if leading.rounded().is_normal() {
                // At first order exprel(x) = 1 + x/2. Keep the correction
                // and the leading product's low word through the update.
                let correction = self
                    .drive
                    .gradient
                    .multiplied_by(scaled_time)
                    .scaled_by(0.5);
                let displacement = leading.plus(leading.multiplied_by(correction));
                let (position, fine) = add_position_words(self.start_m, displacement, self.fine_m)?;
                return self.interior(position, fine);
            }
        }
        if scaled_time.rounded().abs() <= 2.0 * f64::MIN_POSITIVE
            && exponent != 0.0
            && exponent.abs() <= 0.5
        {
            let factor = Compensated::from_f64(exponent.exp_m1() / exponent);
            if scaled_product_needs_widening(scaled_time, factor, 1.0) {
                return self.position_with_unscaled_time(time_s);
            }
        }
        let (position_m, fine_m) = if exponent < -0.5 {
            self.decayed_position(scaled_time.scaled_by(self.gradient).rounded())?
        } else {
            let displacement_m = self.affine_displacement(scaled_time, exponent);
            if self.fine_m == Compensated::ZERO {
                (self.start_m.plus(displacement_m), self.fine_m)
            } else {
                add_position_words(self.start_m, displacement_m, self.fine_m)?
            }
        };
        // A moving coordinate can reach a face only through an event.
        self.interior(position_m, fine_m)
    }

    fn position_with_unscaled_time(
        self,
        time_s: Compensated,
    ) -> Option<(Compensated, Compensated)> {
        let scale = self.drive.speed_scale_m_s;
        let gradient = self.drive.gradient;
        let exponent = time_s
            .product_ratio(gradient, Compensated::ONE, scale)
            .rounded();
        let (position_m, fine_m) = if exponent < -0.5 {
            self.decayed_position(exponent)?
        } else if exponent > 0.5 {
            let displacement_m = self.affine_displacement(Compensated::ZERO, exponent);
            add_position_words(self.start_m, displacement_m, self.fine_m)?
        } else {
            let factor = if exponent.abs() <= f64::EPSILON {
                // exprel(s) = 1 + s/2 + O(s²). The small correction may
                // only become representable after multiplying by the rate.
                let (coefficient, power) = time_s.normalized_scaled_product(gradient, scale);
                [(Compensated::ONE, 0), (coefficient, power - 1)]
            } else {
                [
                    (Compensated::from_f64(exponent.exp_m1() / exponent), 0),
                    (Compensated::ZERO, 0),
                ]
            };
            let speeds = AffineNumerator::new(
                self.drive.bounds,
                self.start_m,
                self.fine_m,
                self.drive.faces.map(|rate| (rate, 1.0)),
            )?
            .with_widened_tail()?;
            add_scaled_affine_product(self.start_m, self.fine_m, time_s, speeds, scale, factor)?
        };
        self.interior(position_m, fine_m)
    }

    fn decayed_position(self, exponent: f64) -> Option<(Compensated, Compensated)> {
        let face_m = if self.start_speed > Compensated::ZERO {
            self.drive.bounds.upper_m
        } else {
            self.drive.bounds.lower_m
        };
        let face_speed = self.drive.speed_at(face_m)?;
        let interior_equilibrium =
            opposing_face_rates([self.start_speed.rounded(), face_speed.rounded()]);
        let change = Compensated::from_f64(exponent.exp_m1());
        if interior_equilibrium && change.rounded() > -1.0 {
            // The displacement is v0 * expm1(a*t) / a. Evaluating it
            // from the starting rate preserves a small move near equilibrium.
            let displacement = self
                .start_speed
                .product_ratio(change, self.drive.gradient, 1.0);
            if displacement.rounded().abs() < f64::MIN_POSITIVE {
                return self.project_widened(self.start_speed.product_ratio(
                    change,
                    self.drive.gradient,
                    FINE_SCALE,
                ));
            }
            return add_position_words(self.start_m, displacement, self.fine_m);
        }
        let (equilibrium_m, offset_m) = if interior_equilibrium {
            // Once expm1 has rounded to -1, keep the decaying tail separately.
            let offset_m =
                self.start_speed
                    .product_ratio(Compensated::ONE, self.drive.gradient, 1.0);
            (self.start_m.minus(offset_m), offset_m)
        } else {
            // A zero face rate makes the equilibrium exactly that face.
            let equilibrium_m =
                face_m.minus(face_speed.divided_by_compensated(self.drive.gradient));
            (equilibrium_m, self.start_m.minus(equilibrium_m))
        };
        let (equilibrium_fine_m, gap_fine_m) = if interior_equilibrium {
            // The starting rate already includes the effect of this position tail.
            (self.fine_m, Compensated::ZERO)
        } else {
            (Compensated::ZERO, self.fine_m)
        };
        let attenuation = exponent.exp();
        if attenuation.is_normal()
            && [offset_m, gap_fine_m].into_iter().all(|gap| {
                gap == Compensated::ZERO
                    || !scaled_product_needs_widening(gap, Compensated::from_f64(attenuation), 1.0)
            })
        {
            let fine_m = equilibrium_fine_m.plus(gap_fine_m.scaled_by(attenuation));
            return add_position_words(equilibrium_m, offset_m.scaled_by(attenuation), fine_m);
        }

        // Keep the attenuation's exponent separate so a large gap can
        // stay representable even when the attenuation itself underflows.
        let factor = if attenuation.is_normal() {
            (Compensated::from_f64(attenuation), 0)
        } else {
            let half = Compensated::from_f64((0.5 * exponent).exp());
            if half == Compensated::ZERO {
                return Some((equilibrium_m, equilibrium_fine_m));
            }
            half.normalized_scaled_product(half, 1.0)
        };
        let gap_m = if interior_equilibrium {
            [offset_m.rounded(), offset_m.residual(), 0.0, 0.0]
        } else {
            [
                self.start_m.rounded(),
                -equilibrium_m.rounded(),
                self.start_m.residual(),
                -equilibrium_m.residual(),
            ]
        };
        add_scaled_coordinate_gap(equilibrium_m, equilibrium_fine_m, gap_m, gap_fine_m, factor)
    }

    fn affine_displacement(self, scaled_time: Compensated, exponent: f64) -> Compensated {
        // Each coordinate solves x' = v0 + a(x - x0).
        let factor = if exponent == 0.0 {
            scaled_time.rounded()
        } else if exponent.abs() <= 0.5 {
            scaled_time.rounded() * (exponent.exp_m1() / exponent)
        } else {
            exponent.exp_m1() / self.gradient
        };
        let displacement_m = if factor.is_finite() {
            self.start_speed.scaled_by(factor)
        } else {
            let end_speed = self.evolved_speed(exponent);
            Compensated::from_f64(end_speed)
                .minus(self.start_speed)
                .divided_by(self.gradient)
        };
        if scaled_time.residual() == 0.0 {
            displacement_m
        } else {
            // The residual is a sub-ULP time correction. Its first-order
            // displacement is the velocity at the rounded time times the residual.
            displacement_m.plus(Compensated::product(
                self.evolved_speed(exponent),
                scaled_time.residual(),
            ))
        }
    }

    fn evolved_speed(self, exponent: f64) -> f64 {
        let factor = exponent.exp();
        if factor.is_normal() {
            self.start_speed.rounded() * factor
        } else {
            (self.start_speed.rounded().abs().ln() + exponent)
                .exp()
                .copysign(self.start_speed.rounded())
        }
    }
}

fn add_position_words(
    start_m: Compensated,
    displacement_m: Compensated,
    fine_m: Compensated,
) -> Option<(Compensated, Compensated)> {
    let position = start_m.plus(displacement_m);
    if !position.rounded().is_finite() || !position.residual().is_finite() {
        return None;
    }
    let fine_m = if bounds::sum_error(start_m, displacement_m, position) > 0.0 {
        widened_residual(
            [
                start_m.rounded(),
                start_m.residual(),
                displacement_m.rounded(),
                displacement_m.residual(),
                -position.rounded(),
                -position.residual(),
            ],
            [fine_m.rounded(), fine_m.residual()],
        )?
    } else {
        fine_m
    };
    Some((position, fine_m))
}

fn add_retained_time(
    a: Compensated,
    b: Compensated,
    lifted_s: Compensated,
) -> Option<(Compensated, Compensated)> {
    let sum = a.plus(b);
    if !sum.rounded().is_finite() || !sum.residual().is_finite() {
        return None;
    }
    if bounds::sum_error(a, b, sum) == 0.0 {
        return Some((sum, lifted_s));
    }
    let residual = [
        a.rounded(),
        a.residual(),
        b.rounded(),
        b.residual(),
        -sum.rounded(),
        -sum.residual(),
    ];
    let lifted = widened_residual(residual, [lifted_s.rounded(), lifted_s.residual()])?;
    sum_sign(
        residual,
        [
            lifted_s.rounded(),
            lifted_s.residual(),
            -lifted.rounded(),
            -lifted.residual(),
        ],
    )
    .is_eq()
    .then_some((sum, lifted))
}

fn magnitude_upper(value: Compensated) -> f64 {
    bounds::add_upper(value.rounded().abs(), value.residual().abs())
}

fn signed_gap_m(offset_m: Compensated, fine_m: Compensated, plane_m: Compensated) -> f64 {
    shifted_gap_m(offset_m, fine_m, plane_m, 0.0)
}

fn shifted_gap_m(
    offset_m: Compensated,
    fine_m: Compensated,
    plane_m: Compensated,
    shift_m: f64,
) -> f64 {
    round_sum(
        [
            offset_m.rounded(),
            offset_m.residual(),
            -plane_m.rounded(),
            -plane_m.residual(),
            shift_m,
        ],
        [fine_m.rounded(), fine_m.residual()],
    )
}

#[derive(Clone, Copy)]
struct AxisEvent {
    time: FlightTime,
    plane_m: Compensated,
    finish: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum FlightTime {
    Finite(Compensated),
    OffLattice {
        estimated_s: Compensated,
        lifted_s: Option<Compensated>,
    },
    Unreachable,
    Overflow,
}

impl FlightTime {
    fn finite(self) -> Option<Compensated> {
        match self {
            Self::Finite(time_s) => Some(time_s),
            Self::OffLattice { estimated_s, .. } => Some(estimated_s),
            Self::Unreachable | Self::Overflow => None,
        }
    }

    fn lifted(self) -> Option<Compensated> {
        match self {
            Self::OffLattice { lifted_s, .. } => lifted_s,
            _ => None,
        }
    }
}

fn arrivals_can_tie(
    first: Compensated,
    first_error_s: f64,
    second: Compensated,
    second_error_s: f64,
) -> bool {
    if !(first_error_s.is_finite() && second_error_s.is_finite()) {
        return false;
    }
    let first_lower = rounded_time_edge(first, -first_error_s);
    let first_upper = rounded_time_edge(first, first_error_s);
    let second_lower = rounded_time_edge(second, -second_error_s);
    let second_upper = rounded_time_edge(second, second_error_s);
    same_rounded_event_time(first_upper, second_lower)
        && same_rounded_event_time(first_lower, second_upper)
}

fn separated_arrivals(
    first: Compensated,
    first_error_s: f64,
    second: Compensated,
    second_error_s: f64,
) -> bool {
    bounds::exact_sum([
        second.rounded(),
        -first.rounded(),
        second.residual(),
        -first.residual(),
        -first_error_s,
        -second_error_s,
    ])
    .0 > 0.0
}

fn certified_arrival_order(
    first: Compensated,
    first_error_s: f64,
    second: Compensated,
    second_error_s: f64,
) -> Option<Ordering> {
    let nominal = first.partial_cmp(&second)?;
    if first_error_s == 0.0 && second_error_s == 0.0 {
        return Some(nominal);
    }
    match nominal {
        Ordering::Less if separated_arrivals(first, first_error_s, second, second_error_s) => {
            Some(Ordering::Less)
        }
        Ordering::Greater if separated_arrivals(second, second_error_s, first, first_error_s) => {
            Some(Ordering::Greater)
        }
        _ => None,
    }
}

fn rounded_time_edge(time_s: Compensated, shift_s: f64) -> f64 {
    if shift_s == 0.0 {
        return time_s.rounded();
    }
    let outward = if shift_s > 0.0 {
        f64::next_up
    } else {
        f64::next_down
    };
    let covers = |value_s: f64| {
        let neighbour_s = outward(value_s);
        let half_spacing_s = 0.5 * (neighbour_s - value_s);
        let gap_s = bounds::exact_sum([
            time_s.rounded(),
            -value_s,
            time_s.residual(),
            shift_s,
            -half_spacing_s,
        ])
        .0;
        gap_s * shift_s.signum() < 0.0
            || (gap_s == 0.0 && (half_spacing_s == 0.0 || value_s.to_bits() & 1 == 0))
    };
    let estimate_s = time_s.plus(Compensated::from_f64(shift_s)).rounded();
    let neighbour_s = outward(estimate_s);
    if covers(estimate_s) {
        estimate_s
    } else if covers(neighbour_s) {
        neighbour_s
    } else {
        f64::INFINITY.copysign(shift_s)
    }
}

fn deadline_order(
    clock_s: Compensated,
    flight_s: Compensated,
    hold_s: Compensated,
    error_s: f64,
) -> (Ordering, bool) {
    // Compare in the clock where the flight was evaluated. The subtraction
    // that places both times in the current cell can lose their common tail.
    let difference = [
        clock_s.rounded(),
        -hold_s.rounded(),
        flight_s.rounded(),
        clock_s.residual(),
        -hold_s.residual(),
        flight_s.residual(),
    ];
    let sign = bounds::exact_sum(difference).0;
    let Some(order) = sign.partial_cmp(&0.0) else {
        return (Ordering::Greater, false);
    };
    if error_s == 0.0 {
        return (order, true);
    }
    if !error_s.is_finite() || order.is_eq() {
        return (order, false);
    }
    let [a, b, c, d, e, f] = difference.map(|term| term * sign.signum());
    let certified = bounds::exact_sum([a, b, c, d, e, f, -error_s]).0 > 0.0;
    (order, certified)
}

fn certifies_horizon_tie(
    hold_start_s: Compensated,
    flight_start_s: Compensated,
    flight_s: Compensated,
    horizon_s: f64,
    error_s: f64,
) -> bool {
    if !error_s.is_finite() {
        return false;
    }
    let [first_s, last_s] = horizon_tie_bounds(horizon_s);
    let a = hold_start_s.rounded();
    let b = flight_start_s.rounded();
    let c = flight_s.rounded();
    let d = hold_start_s.residual();
    let e = flight_start_s.residual();
    let f = flight_s.residual();
    sum_sign([a, -first_s, b, c, d, e, f, -error_s], []).is_ge()
        && sum_sign([last_s, -a, -b, -c, -d, -e, -f, -error_s], []).is_ge()
}

fn dyadic_horizon_tie(flight: DyadicFlight, start_s: Compensated, horizon_s: f64) -> Option<bool> {
    let mark = |edge_s| {
        let (local_s, lifted_s) = add_retained_time(
            Compensated::from_f64(edge_s),
            start_s.scaled_by(-1.0),
            Compensated::ZERO,
        )?;
        Some(DyadicFlight::clock_mark_lifted(local_s, lifted_s))
    };
    let [first_s, last_s] = horizon_tie_bounds(horizon_s);
    Some(flight.order(mark(first_s)?).is_ge() && flight.order(mark(last_s)?).is_le())
}

fn horizon_tie_bounds(horizon_s: f64) -> [f64; 2] {
    let bits = horizon_s.to_bits();
    [
        f64::from_bits(bits.saturating_sub(EVENT_TIME_ULPS)),
        f64::from_bits((bits + EVENT_TIME_ULPS).min(f64::MAX.to_bits())),
    ]
}

fn same_rounded_event_time(first_s: f64, second_s: f64) -> bool {
    first_s.is_finite()
        && second_s.is_finite()
        && (first_s == second_s
            || (first_s > 0.0
                && second_s > 0.0
                && first_s.to_bits().abs_diff(second_s.to_bits()) <= EVENT_TIME_ULPS))
}

struct Incidence {
    faces: [Option<Face>; 3],
    cells: [Option<Cell>; 8],
}

fn incident_face(
    axis: usize,
    bounds: CellAxis,
    offset_m: Compensated,
    fine_m: Compensated,
) -> Option<Face> {
    let [lower, upper] = Face::PAIRS[axis];
    if compare_plane(offset_m, fine_m, bounds.lower_m).is_eq() {
        Some(lower)
    } else if compare_plane(offset_m, fine_m, bounds.upper_m).is_eq() {
        Some(upper)
    } else {
        None
    }
}

impl Incidence {
    fn can_supply_terminal(
        flow: &Flow,
        cell: Cell,
        current: [Option<Face>; 3],
        arriving: [Option<Face>; 3],
    ) -> bool {
        // Include every combination of a parked coordinate and a predicted
        // face. Two fluid-facing arrivals can share an incident solid.
        (0..8).any(|mask| {
            let faces = std::array::from_fn(|axis| {
                if mask & (1 << axis) == 0 {
                    current[axis]
                } else {
                    arriving[axis]
                }
            });
            Self::from_faces(flow.grid(), cell, faces)
                .contact(flow, cell, false)
                .is_some()
        })
    }

    #[cfg(test)]
    fn at(grid: Grid, position: Position, field: [AxisField; 3]) -> Self {
        let faces = std::array::from_fn(|axis| {
            incident_face(
                axis,
                field[axis].bounds,
                position.offsets_m[axis],
                position.fine_m[axis],
            )
        });
        Self::from_faces(grid, position.cell, faces)
    }

    fn from_faces(grid: Grid, cell: Cell, faces: [Option<Face>; 3]) -> Self {
        // A solid can meet the path only at an edge or corner. Check the
        // entire incident set, including cells diagonally opposite the source.
        let cells = std::array::from_fn(|mask| {
            let mut neighbor = cell;
            for (axis, face) in faces.into_iter().enumerate() {
                if mask & (1 << axis) == 0 {
                    continue;
                }
                let face = face.filter(|&face| grid.has_neighbor(cell, face))?;
                if face == Face::PAIRS[axis][0] {
                    neighbor[axis] -= 1;
                } else {
                    neighbor[axis] += 1;
                }
            }
            Some(neighbor)
        });
        Self { faces, cells }
    }

    fn contact(&self, flow: &Flow, cell: Cell, finished: bool) -> Option<Contact> {
        let grid = flow.grid();
        let wall = self.faces[1..]
            .iter()
            .flatten()
            .copied()
            .find(|&face| !grid.has_neighbor(cell, face));
        if let Some(face) = wall {
            return Some(Contact::Wall(face));
        }
        let solid = self.cells.into_iter().flatten().find(|&neighbor| {
            grid.index(neighbor)
                .is_some_and(|index| flow.domain().solid_mask()[index])
        });
        if let Some(neighbor) = solid {
            return Some(Contact::Solid(neighbor));
        }
        if finished {
            return Some(Contact::Finish);
        }
        self.faces[0]
            .filter(|&face| !grid.has_neighbor(cell, face))
            .map(Contact::Exit)
    }

    fn split_arrivals(
        &self,
        flow: &Flow,
        candidates: [bool; 3],
        finished: bool,
        has_contact: bool,
        order: [[Option<Ordering>; 3]; 3],
        can_tie: impl Fn(usize, usize) -> bool,
    ) -> Result<Option<[bool; 3]>, ProbeError> {
        let group = (0..3)
            .filter(|&axis| candidates[axis])
            .fold(0, |mask, axis| mask | (1 << axis));
        let has_axis = |mask: usize, axis| mask & (1_usize << axis) != 0;
        let all_pairs = |test: &dyn Fn(usize, usize) -> bool| {
            (0..3).filter(|&axis| candidates[axis]).all(|axis| {
                (axis + 1..3)
                    .filter(|&other| candidates[other])
                    .all(|other| test(axis, other))
            })
        };
        if all_pairs(&|a, b| order[a][b] == Some(Ordering::Equal)) {
            return Ok(None);
        }
        let ordered = |a, b, test: fn(Option<Ordering>) -> bool| {
            (0..3).filter(|&axis| has_axis(a, axis)).all(|axis| {
                (0..3)
                    .filter(|&other| has_axis(b, other))
                    .all(|other| test(order[axis][other]))
            })
        };

        let cell = self.cells[0].expect("the source voxel is incident");
        let traversable = |arriving| {
            self.without_faces(group ^ arriving)
                .contact(flow, cell, finished && has_axis(arriving, 0))
                .is_none()
        };
        let mut earlier = None;
        let mut may_cross_first = false;
        for arriving in 1..group {
            if arriving & !group != 0 {
                continue;
            }
            let later = group ^ arriving;
            let can_arrive_together =
                ordered(arriving, arriving, |pair| pair.is_none_or(Ordering::is_eq));
            let can_arrive_first =
                ordered(arriving, later, |pair| pair.is_none_or(Ordering::is_lt));
            if !can_arrive_together || !can_arrive_first {
                continue;
            }
            may_cross_first |= traversable(arriving);
            if earlier.is_none() && ordered(arriving, later, |pair| pair == Some(Ordering::Less)) {
                earlier = Some(arriving);
            }
        }

        let select = |mask| Some(std::array::from_fn(|axis| has_axis(mask, axis)));
        let unresolved = ProbeError::UnrepresentableMotion { cell };
        // An earlier crossing changes the sample or the field from which
        // the remaining arrivals must be predicted.
        if !has_contact || may_cross_first {
            return earlier.map(select).ok_or(unresolved);
        }

        let later_crossings = (0..3)
            .filter(|&axis| candidates[axis])
            .filter(|&axis| {
                (0..3).any(|other| candidates[other] && order[other][axis] == Some(Ordering::Less))
            })
            .map(|axis| {
                (0..3)
                    .filter(|&other| {
                        candidates[other] && order[axis][other] == Some(Ordering::Equal)
                    })
                    .fold(0, |coarrival, other| coarrival | (1 << other))
            })
            .filter(|&coarrival| traversable(coarrival))
            .fold(0, |mask, coarrival| mask | coarrival);
        if later_crossings != 0 {
            // An unresolved coarrival could reach a solid shared only
            // by the two faces. Keep that uncertainty atomic.
            if !ordered(later_crossings, later_crossings, |pair| pair.is_some())
                && !traversable(later_crossings)
            {
                return Err(unresolved);
            }
            // Remove a later internal face from the terminal sample and
            // keep contenders through its arrival. Later contenders need
            // a prediction in the outgoing voxel.
            let mut retained = group ^ later_crossings;
            for crossing in (0..3).filter(|&axis| has_axis(later_crossings, axis)) {
                for axis in (0..3).filter(|&axis| has_axis(group ^ later_crossings, axis)) {
                    match order[crossing][axis] {
                        Some(Ordering::Less) => retained &= !(1 << axis),
                        Some(Ordering::Equal | Ordering::Greater) => {}
                        None => return Err(unresolved),
                    }
                }
            }
            return Ok(select(retained));
        }
        if !all_pairs(&can_tie) {
            return earlier.map(select).ok_or(unresolved);
        }
        Ok(None)
    }

    fn without_faces(&self, removed: usize) -> Self {
        Self {
            faces: std::array::from_fn(|axis| {
                if removed & (1 << axis) == 0 {
                    self.faces[axis]
                } else {
                    None
                }
            }),
            cells: std::array::from_fn(|mask| {
                if mask & removed == 0 {
                    self.cells[mask]
                } else {
                    None
                }
            }),
        }
    }

    fn continuation(
        &self,
        flow: &Flow,
        position: Position,
        action_m_s: Point,
    ) -> Result<Cell, ProbeError> {
        let mut continuation = None;
        for candidate in self.cells.into_iter().flatten() {
            let Some(field) = cell_field(flow, candidate) else {
                continue;
            };
            let mut enters = true;
            for (axis, face) in self.faces.into_iter().enumerate() {
                if face.is_none() {
                    continue;
                }
                let coordinate_m = position.offsets_m[axis];
                let drive = CommandedAxis::new(field[axis], action_m_s[axis])
                    .ok_or(position.numeric_error())?;
                let speed = drive
                    .speed_at(coordinate_m)
                    .ok_or(position.numeric_error())?;
                let bounds = drive.bounds;
                // A zero normal keeps the previous side of that face. A
                // nonzero one-sided trace must point into the candidate voxel.
                enters &= if speed == Compensated::ZERO {
                    candidate[axis] == position.cell[axis]
                } else {
                    (coordinate_m == bounds.lower_m) == (speed > Compensated::ZERO)
                };
            }
            if enters && continuation.replace(candidate).is_some() {
                return Err(ProbeError::AmbiguousContinuation {
                    cell: position.cell,
                });
            }
        }
        continuation.ok_or(ProbeError::AmbiguousContinuation {
            cell: position.cell,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Domain, Probe, ProbeConfig, ProbeTerminal, SolverOptions, solve};

    #[test]
    fn an_interior_barrier_keeps_the_certified_starting_side() {
        let grid = Grid::new([0.0; 3], [2, 1, 1], 1.0).unwrap();
        let flight = AxisMotion::new(
            AxisField {
                bounds: grid.cell_axis(0),
                normalized_speeds: [1.0, -1.0],
                inlet_speed_m_s: 1.0,
            },
            Compensated::from_f64(0.25),
            0.0,
        )
        .unwrap();
        let plane_m = Compensated::from_f64(0.5);
        let limit_s = Compensated::ONE;
        assert_eq!(
            flight.time_at(plane_m, Compensated::ZERO),
            Some(FlightTime::Unreachable)
        );
        assert!(
            flight
                .time_at(
                    Compensated::from_f64(0.5_f64.next_down()),
                    Compensated::ZERO
                )
                .unwrap()
                .finite()
                .is_some()
        );
        assert!(flight.stays_clear(Some(plane_m), Compensated::ZERO, limit_s, 0.0, 0.125));
        assert!(!flight.stays_clear(Some(plane_m), Compensated::ZERO, limit_s, 0.0, 0.25));
    }

    #[test]
    fn an_unstable_nominal_equilibrium_requires_wall_clearance_before_a_finish() {
        let grid = Grid::new([0.0; 3], [2, 2, 1], 1.0).unwrap();
        let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
        let mut flow = solve(domain, 1.0, SolverOptions::default()).unwrap();
        for x in 0..2 {
            flow.correction[grid.index([x, 1, 0]).unwrap()] = 1.0;
        }
        let config = ProbeConfig {
            start_m: [0.25, 0.5, 0.5],
            finish_x_m: 0.75,
            target_y_m: 0.5,
            gate_half_width_m: 0.25,
            max_lateral_velocity_m_s: 1.0,
            tick_s: 1.0,
            horizon_s: 1.0,
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        let initial = probe.observe();
        let lateral = AxisMotion::new(
            cell_field(&flow, initial.cell).unwrap()[1],
            Compensated::from_f64(0.5),
            -0.5,
        )
        .unwrap();
        assert_eq!(lateral.event(None).unwrap().time, FlightTime::Unreachable);

        // y' = y - 0.5. The lower edge at 0.125 can hit the wall at
        // ln(4/3) seconds before the nominal X finish at 0.5 seconds.
        probe.position.errors_m[1] = 0.375;
        for _ in 0..2 {
            assert_eq!(
                probe.step(-0.5),
                Err(ProbeError::UnrepresentableMotion { cell: initial.cell })
            );
            assert_eq!(probe.observe(), initial);
        }
        // The narrower box starts at least 0.375 m from either face.
        // Even the maximum face speed can only cover 0.25 m before X.
        probe.position.errors_m[1] = 0.125;
        let finish = probe.step(-0.5).unwrap();
        assert_eq!(finish.elapsed_s, 0.5);
        assert_eq!(finish.effort_m, 0.25);
        assert_eq!(
            finish.outcome.unwrap().terminal,
            ProbeTerminal::Finished { gate_hit: true }
        );

        let mut narrow = Probe::new(
            &flow,
            ProbeConfig {
                gate_half_width_m: 0.0625,
                ..config
            },
        )
        .unwrap();
        narrow.position.errors_m[1] = 0.125;
        // Wall clearance still holds, but admissible positions include
        // both the centre and misses at the finish.
        for _ in 0..2 {
            assert_eq!(
                narrow.step(-0.5),
                Err(ProbeError::UnrepresentableMotion { cell: initial.cell })
            );
            assert_eq!(narrow.observe(), initial);
            assert_eq!(narrow.effort.metres(), 0.0);
        }
    }

    fn converging_lateral_trace(inlet_m_s: f64) -> Flow {
        let grid = Grid::new([0.0, -1.0, 0.0], [2, 3, 1], 1.0).unwrap();
        let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
        let mut flow = solve(domain, inlet_m_s, SolverOptions::default()).unwrap();
        for x in 0..2 {
            flow.correction[grid.index([x, 0, 0]).unwrap()] = -2048.0;
            flow.correction[grid.index([x, 2, 0]).unwrap()] = -2048.0;
        }
        flow
    }

    #[test]
    fn a_rounded_equilibrium_keeps_finite_bounds_across_a_decision() {
        let flow = converging_lateral_trace(2.0_f64.powi(-12));
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [0.125, 0.875, 0.5],
                finish_x_m: 1.25,
                target_y_m: 0.75,
                gate_half_width_m: 0.125,
                max_lateral_velocity_m_s: 1.0,
                tick_s: 2000.0,
                horizon_s: 2100.0,
            },
        )
        .unwrap();
        let first = probe.step(0.25).unwrap();
        assert_eq!(first.position_m[1], 0.75);
        assert!(first.outcome.is_none());
        assert_eq!(first.effort_m, 500.0);
        assert!(probe.position.errors_m[1].is_finite());
        let timeout = probe.step(0.25).unwrap();
        assert_eq!(timeout.position_m[1], 0.75);
        assert_eq!(timeout.elapsed_s, 2100.0);
        assert_eq!(timeout.effort_m, 525.0);
        assert_eq!(timeout.outcome.unwrap().terminal, ProbeTerminal::TimedOut);
    }

    #[test]
    fn a_rounded_affine_equilibrium_cannot_supply_an_ambiguous_gate_hit() {
        let inlet_m_s = 2.0_f64.powi(-12);
        let flow = converging_lateral_trace(inlet_m_s);
        let finish_s = 2000.0_f64;
        let command_m_s = 0.25;
        for horizon_s in [2100.0, finish_s.next_down()] {
            for (start_y_m, width_m, hit) in [
                (0.875, 0.625, None),
                (0.625, 0.625, Some(true)),
                (0.875, 0.625_f64.next_up(), Some(true)),
                (0.875, 0.625_f64.next_down(), Some(false)),
            ] {
                let mut probe = Probe::new(
                    &flow,
                    ProbeConfig {
                        start_m: [0.125, start_y_m, 0.5],
                        finish_x_m: 0.125 + inlet_m_s * finish_s,
                        target_y_m: 0.125 - 2.0_f64.powi(-54),
                        gate_half_width_m: width_m,
                        max_lateral_velocity_m_s: 1.0,
                        tick_s: horizon_s,
                        horizon_s,
                    },
                )
                .unwrap();
                let before = probe.observe();
                assert_eq!(before.ambient_velocity_m_s[1], 0.5 - start_y_m);
                // The reported gap is the midpoint 0.625 + 2^-54.
                // The real trajectory still approaches from its starting side.
                let step = probe.step(command_m_s);
                if let Some(gate_hit) = hit {
                    let state = step.unwrap();
                    assert_eq!(state.position_m[1], 0.75);
                    assert_eq!(state.elapsed_s, finish_s.min(horizon_s));
                    assert_eq!(state.effort_m, command_m_s * state.elapsed_s);
                    let outcome = state.outcome.unwrap();
                    assert_eq!(outcome.target_error_m, 0.625);
                    assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit });
                } else {
                    assert_eq!(
                        step,
                        Err(ProbeError::UnrepresentableMotion { cell: before.cell })
                    );
                    assert_eq!(probe.observe(), before);
                    assert_eq!(probe.effort.metres(), 0.0);
                    assert_eq!(probe.step(command_m_s), step);
                }
            }
        }
    }

    #[test]
    fn a_nondyadic_finish_encloses_the_final_affine_decay() {
        let flow = converging_lateral_trace(3.0 * 2.0_f64.powi(-12));
        // Y' = 2.25 - 3Y along a finish of 7/3 s. The exact error is
        // exp(-7)/8, slightly above the projected error below.
        let projected_error_m = 0.000_113_985_245_694_309_12;
        for start_y_m in [0.625, 0.875] {
            for (width_m, hit) in [
                (projected_error_m, None),
                (2.0 * projected_error_m, Some(true)),
                (0.5 * projected_error_m, Some(false)),
            ] {
                let mut probe = Probe::new(
                    &flow,
                    ProbeConfig {
                        start_m: [0.125, start_y_m, 0.5],
                        finish_x_m: 0.125 + 7.0 * 2.0_f64.powi(-12),
                        target_y_m: 0.75,
                        gate_half_width_m: width_m,
                        max_lateral_velocity_m_s: 1.0,
                        tick_s: 3.0,
                        horizon_s: 3.0,
                    },
                )
                .unwrap();
                let before = probe.observe();
                let step = probe.step(0.75);
                if let Some(gate_hit) = hit {
                    let state = step.unwrap();
                    assert_eq!(state.elapsed_s, 7.0 / 3.0);
                    assert_eq!(state.effort_m, 7.0 / 4.0);
                    let outcome = state.outcome.unwrap();
                    assert_eq!(outcome.target_error_m, projected_error_m);
                    assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit });
                } else {
                    assert_eq!(
                        step,
                        Err(ProbeError::UnrepresentableMotion { cell: before.cell })
                    );
                    assert_eq!(probe.observe(), before);
                    assert_eq!(probe.effort.metres(), 0.0);
                }
            }
        }
    }

    #[test]
    fn crossing_synchronization_uses_the_tangential_fine_coordinate() {
        let grid = Grid::new([0.0; 3], [2, 1, 1], 1.0).unwrap();
        let stationary = AxisField {
            bounds: grid.cell_axis(0),
            normalized_speeds: [0.0; 2],
            inlet_speed_m_s: 4.0,
        };
        let point_m = Compensated::from_f64(0.5);
        let incoming = [AxisMotion::new(stationary, point_m, 0.0).unwrap(); 3];
        let outgoing = [
            stationary,
            AxisField {
                normalized_speeds: [-1.0, 1.0],
                ..stationary
            },
            stationary,
        ];
        for sign in [-1.0, 0.0, 1.0] {
            let arrived = Position {
                offsets_m: [point_m; 3],
                fine_m: [
                    Compensated::ZERO,
                    Compensated::from_f64(sign * 0.25 * (MIN_METRE * FINE_SCALE)),
                    Compensated::ZERO,
                ],
                errors_m: [0.0; 3],
                errors_fine_m: [Some(0.0); 3],
                cell: [0; 3],
            };
            let aligned = arrived
                .synchronize_crossing(incoming, outgoing, [0.0; 3], 0.25)
                .unwrap();
            // The outgoing equilibrium is 0.5. Its speed at the full
            // point is +/- 2 quanta/s. A quarter-second extension moves
            // either tail by (exp(2) - 1) / 4 quanta, between one and two.
            if sign == 0.0 {
                assert_eq!(aligned.errors_m[1], 0.0);
            } else {
                assert!(aligned.errors_m[1] >= 2.0 * MIN_METRE);
            }
            assert_eq!(aligned.errors_m[0], 0.0);
            assert_eq!(aligned.errors_m[2], 0.0);
        }
    }

    #[test]
    fn a_gate_enclosure_rounds_both_sides_of_the_complete_terminal_error() {
        let start_y_m = 0.125 - 2.0_f64.powi(-54);
        for sign in [-1.0, 1.0] {
            let origin_y_m = if sign < 0.0 { -2.0 } else { 0.0 };
            let grid = Grid::new([0.0, origin_y_m, 0.0], [2, 2, 1], 1.0).unwrap();
            for rate in [1.0, 3.0] {
                let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
                let flow = solve(domain, rate, SolverOptions::default()).unwrap();
                for (radius, width, hit) in [
                    (0.0, 0.5, Some(true)),
                    (MIN_METRE, 0.5, None),
                    (MIN_METRE, 0.5_f64.next_down(), Some(false)),
                    (MIN_METRE, 0.5_f64.next_up(), Some(true)),
                ] {
                    let mut probe = Probe::new(
                        &flow,
                        ProbeConfig {
                            start_m: [0.125, sign * start_y_m, 0.5],
                            finish_x_m: 0.625,
                            target_y_m: sign * 1.125,
                            gate_half_width_m: width,
                            max_lateral_velocity_m_s: rate,
                            tick_s: 0.75,
                            horizon_s: 1.0,
                        },
                    )
                    .unwrap();
                    probe.position.errors_m[1] = radius;
                    let before = probe.observe();
                    let step = probe.step(sign * rate);
                    if let Some(gate_hit) = hit {
                        let finished = step.unwrap();
                        assert_eq!(finished.elapsed_s, 0.5 / rate);
                        assert_eq!(finished.effort_m, 0.5);
                        assert_eq!(finished.position_m[1], sign * 0.625);
                        let outcome = finished.outcome.unwrap();
                        assert_eq!(outcome.target_error_m, 0.5);
                        assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit });
                    } else {
                        // The exact gap is the midpoint 0.5 + 2^-54. A
                        // one-quantum radius straddles it for either sign.
                        assert_eq!(
                            step,
                            Err(ProbeError::UnrepresentableMotion { cell: before.cell })
                        );
                        assert_eq!(probe.observe(), before);
                        assert_eq!(probe.effort.metres(), 0.0);
                    }
                }
            }
        }
    }

    #[test]
    fn a_horizon_gate_encloses_arrivals_on_the_reached_side_of_the_cutoff() {
        let grid = Grid::new([0.0; 3], [2, 1, 1], 2.0).unwrap();
        let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
        let flow = solve(domain, 1.0, SolverOptions::default()).unwrap();
        let cutoff_s = 1.5_f64;
        let ulp_s = cutoff_s.next_up() - cutoff_s;
        for (offset, radius, target, width, can_score) in [
            (3.0, 0.5, 1.0, 0.125, true),
            (1.0, 2.0, 1.0, 0.125, false),
            (1.0, 2.0, 1.0, 0.25, true),
            (1.0, 2.0, 0.75, 0.125, true),
        ] {
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    start_m: [0.25, 0.5, 0.5],
                    finish_x_m: 0.25 + cutoff_s + offset * ulp_s,
                    target_y_m: target,
                    gate_half_width_m: width,
                    max_lateral_velocity_m_s: 0.25,
                    tick_s: cutoff_s,
                    horizon_s: cutoff_s,
                },
            )
            .unwrap();
            probe.position.errors_m[0] = radius * ulp_s;
            let before = probe.observe();
            // The first interval is strictly after H and all paths use H.
            // The second straddles H, and early paths miss the narrow gate.
            // At the opposite gate edge early paths all remain inside.
            let step = probe.step(0.25);
            if can_score {
                let finished = step.unwrap();
                assert_eq!(finished.elapsed_s, cutoff_s);
                assert_eq!(finished.effort_m, 0.375);
                let outcome = finished.outcome.unwrap();
                assert_eq!(outcome.target_error_m, 0.125);
                assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
            } else {
                assert_eq!(
                    step,
                    Err(ProbeError::UnrepresentableMotion { cell: before.cell })
                );
                assert_eq!(probe.observe(), before);
                assert_eq!(probe.effort.metres(), 0.0);
            }
        }
    }

    #[test]
    fn the_exact_arrival_enclosure_can_end_at_an_inclusive_gate_midpoint() {
        let grid = Grid::new([0.0; 3], [2, 2, 1], 1.0).unwrap();
        for rate in [1.0, 3.0] {
            let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
            let flow = solve(domain, rate, SolverOptions::default()).unwrap();
            for (start_y_m, direction) in [(0.25, 1.0), (0.75, -1.0)] {
                for target_y_m in [0.375, 0.625] {
                    let mut probe = Probe::new(
                        &flow,
                        ProbeConfig {
                            start_m: [0.125, start_y_m, 0.5],
                            finish_x_m: 0.625,
                            target_y_m,
                            gate_half_width_m: 0.125,
                            max_lateral_velocity_m_s: rate * 0.5,
                            tick_s: 1.0,
                            horizon_s: 1.0,
                        },
                    )
                    .unwrap();
                    // Y covers half the uncertain X distance. Its maximum
                    // possible error is a midpoint that rounds to 0.125 m.
                    probe.position.errors_m[0] = 2.0_f64.powi(-55);
                    let state = probe.step(direction * rate * 0.5).unwrap();
                    assert_eq!(state.position_m[1], 0.5);
                    assert_eq!(state.elapsed_s, 0.5 / rate);
                    assert_eq!(state.effort_m, 0.25);
                    let outcome = state.outcome.unwrap();
                    assert_eq!(outcome.target_error_m, 0.125);
                    assert_eq!(outcome.terminal, ProbeTerminal::Finished { gate_hit: true });
                }
            }
        }
    }

    #[test]
    fn an_overflowed_lateral_flight_is_checked_through_the_earlier_finish() {
        let grid = Grid::new([0.0; 3], [2, 1, 1], 1.0).unwrap();
        let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
        let flow = solve(domain, 1.0, SolverOptions::default()).unwrap();
        let command = -MIN_METRE;
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [0.25, 0.5, 0.5],
                finish_x_m: 0.75,
                target_y_m: 0.5,
                gate_half_width_m: 0.5,
                max_lateral_velocity_m_s: MIN_METRE,
                tick_s: f64::MAX,
                horizon_s: f64::MAX,
            },
        )
        .unwrap();
        let start = probe.observe();
        let lateral = AxisMotion::new(
            cell_field(&flow, start.cell).unwrap()[1],
            Compensated::from_f64(0.5),
            command,
        )
        .unwrap();
        assert_eq!(lateral.event(None).unwrap().time, FlightTime::Overflow);
        let bounded_error_m = 0.5_f64.next_down();
        // The nearest Y position can reach the wall during the full hold.
        assert!(!lateral.stays_clear(
            None,
            Compensated::ZERO,
            Compensated::from_f64(f64::MAX),
            0.0,
            bounded_error_m
        ));
        probe.position.errors_m[1] = 0.5;
        assert_eq!(
            probe.step(command),
            Err(ProbeError::UnrepresentableMotion { cell: start.cell })
        );
        assert_eq!(probe.observe(), start);
        probe.position.errors_m[1] = bounded_error_m;
        let finish = probe.step(command).unwrap();
        assert_eq!(finish.elapsed_s, 0.5);
        assert_eq!(
            finish.outcome.unwrap().terminal,
            ProbeTerminal::Finished { gate_hit: true }
        );

        let inward = AxisMotion::new(
            cell_field(&flow, start.cell).unwrap()[1],
            Compensated::ZERO,
            MIN_METRE,
        )
        .unwrap();
        assert!(inward.stays_clear(
            None,
            Compensated::ZERO,
            Compensated::from_f64(0.5),
            0.0,
            0.125
        ));
    }

    #[test]
    fn coarriving_late_internal_faces_can_touch_a_diagonal_solid() {
        let tick_s = 2.0_f64.powi(-20).next_up();
        let edge_m = (3.0 * tick_s).next_up();
        let grid = Grid::new([0.0; 3], [3, 2, 1], edge_m).unwrap();
        let blocked = [1, 1, 0];
        let mut solid = vec![false; grid.cell_count()];
        solid[grid.index(blocked).unwrap()] = true;
        let domain = Domain::new(grid, solid).unwrap();
        let mut flow = solve(domain, 1.0, SolverOptions::default()).unwrap();
        flow.correction.fill(0.0);
        let config = ProbeConfig {
            start_m: [tick_s, 2.0 * tick_s, tick_s],
            finish_x_m: 2.0 * edge_m,
            target_y_m: 0.5 * edge_m,
            gate_half_width_m: 0.25 * edge_m,
            max_lateral_velocity_m_s: 1.0,
            tick_s,
            horizon_s: 2.0 * tick_s,
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        probe.step(0.0).unwrap();
        let tied = probe.step(1.0).unwrap();
        assert_eq!(tied.cell, [0, 0, 0]);
        assert_eq!(tied.elapsed_s, config.horizon_s);
        assert_eq!(tied.effort_m, tick_s);
        assert_eq!(tied.position_m, [edge_m, edge_m, tick_s]);
        assert_eq!(
            tied.outcome.unwrap().terminal,
            ProbeTerminal::Solid { cell: blocked }
        );

        probe.reset();
        let decision = probe.step(MIN_METRE).unwrap();
        assert_eq!(
            probe.step(1.0),
            Err(ProbeError::UnrepresentableMotion {
                cell: decision.cell
            })
        );
        assert_eq!(probe.observe(), decision);
    }

    #[test]
    fn a_horizon_tie_after_a_crossing_uses_the_outgoing_incidence() {
        let grid = Grid::new([0.0; 3], [4, 2, 1], 0.25).unwrap();
        let mut solid = vec![false; grid.cell_count()];
        solid[grid.index([2, 0, 0]).unwrap()] = true;
        let mut flow = solve(
            Domain::new(grid, solid).unwrap(),
            1.0,
            SolverOptions::default(),
        )
        .unwrap();
        flow.correction.fill(0.0);
        flow.correction[grid.index([0, 0, 0]).unwrap()] = 1.0;

        // X is stationary in the lower lane. At the Y seam it starts
        // moving toward a finish one horizon ULP later in the open lane.
        let seam_s = 0.25_f64;
        for tick_s in [0.125, 0.1875, seam_s] {
            for (horizon_s, ties) in [(seam_s.next_down(), false), (seam_s, true)] {
                let mut probe = Probe::new(
                    &flow,
                    ProbeConfig {
                        start_m: [0.5_f64.next_down(), 0.125, 0.125],
                        finish_x_m: 0.5,
                        target_y_m: 0.25,
                        gate_half_width_m: 0.0625,
                        max_lateral_velocity_m_s: 0.5,
                        tick_s,
                        horizon_s,
                    },
                )
                .unwrap();
                let observed = loop {
                    let sample = probe.step(0.5).unwrap();
                    if sample.outcome.is_some() {
                        break sample;
                    }
                };
                let expected = if ties {
                    ProbeTerminal::Finished { gate_hit: true }
                } else {
                    ProbeTerminal::TimedOut
                };
                assert_eq!(observed.outcome.unwrap().terminal, expected);
                assert_eq!(observed.elapsed_s, horizon_s);
                assert_eq!(observed.cell, [1, usize::from(ties), 0]);
            }
        }
    }

    #[test]
    fn three_ordered_arrivals_can_share_a_two_word_estimate() {
        let origin_z_m = -1.1_f64;
        let start_x_m = -(origin_z_m + 1.0);
        let grid = Grid::new([0.0, -start_x_m, origin_z_m], [3, 2, 3], 1.0).unwrap();
        let mut flow = solve(
            Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
            1.0,
            SolverOptions::default(),
        )
        .unwrap();
        for (index, correction) in flow.correction.iter_mut().enumerate() {
            *correction = grid.cell_at_index(index)[2] as f64 - 1.0;
        }
        let tiny_m = 2.0_f64.powi(-200);
        for (y, z, row) in [(2.0, 1.0, 1), (1.0, 2.0, 1), (1.0, 1.0, 1), (0.0, 1.0, 0)] {
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    start_m: [start_x_m, y * tiny_m, z * tiny_m],
                    finish_x_m: 1.0,
                    target_y_m: 1.0 - start_x_m,
                    gate_half_width_m: 0.25,
                    max_lateral_velocity_m_s: 1.0,
                    tick_s: 1.5,
                    horizon_s: 1.5,
                },
            )
            .unwrap();
            let observed = probe.step(1.0).unwrap();
            assert_eq!(observed.cell, [0, row, 2], "Y priority {y}, Z priority {z}");
            assert_eq!(observed.elapsed_s, 1.0 - start_x_m);
            assert_eq!(observed.effort_m, observed.elapsed_s);
            assert_eq!(
                observed.outcome.unwrap().terminal,
                ProbeTerminal::Finished { gate_hit: true }
            );
        }
    }

    #[test]
    fn a_later_internal_face_keeps_wall_priority_in_a_finish_tie() {
        let grid = Grid::new([0.0; 3], [3, 1, 3], 1.0).unwrap();
        let mut flow = solve(
            Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
            1.0,
            SolverOptions::default(),
        )
        .unwrap();
        for (index, correction) in flow.correction.iter_mut().enumerate() {
            *correction = grid.cell_at_index(index)[2] as f64 - 1.0;
        }
        let earliest_s = 0.25_f64;
        let ulp_s = earliest_s.next_up() - earliest_s;
        for z_offset in [4.0, 8.0] {
            let z_m = 1.75 - z_offset * ulp_s;
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    start_m: [0.25, 0.75 - 2.0 * ulp_s, z_m],
                    finish_x_m: 0.5,
                    target_y_m: 0.875,
                    gate_half_width_m: 0.125,
                    max_lateral_velocity_m_s: 1.0,
                    tick_s: 0.5,
                    horizon_s: 0.5,
                },
            )
            .unwrap();
            let observed = probe.step(1.0).unwrap();
            assert_eq!(
                observed.outcome.unwrap().terminal,
                ProbeTerminal::Wall { face: Face::YMax }
            );
            assert_eq!(observed.outcome.unwrap().score, 0.0);
            assert_eq!(observed.elapsed_s, earliest_s);
            assert_eq!(observed.effort_m, earliest_s);
            assert_eq!(observed.cell, [0, 0, 1]);
            assert_eq!(observed.position_m, [0.5, 1.0, z_m + earliest_s]);
        }
    }

    #[test]
    fn a_departed_face_cannot_supply_contact_at_a_distinct_zero_rounded_phase() {
        let grid = Grid::new([-1.0, -2.0, -2.0], [3, 4, 4], 1.0).unwrap();
        let mut solid = vec![false; grid.cell_count()];
        solid[grid.index([1, 1, 2]).unwrap()] = true;
        let mut flow = solve(
            Domain::new(grid, solid).unwrap(),
            4.0,
            SolverOptions::default(),
        )
        .unwrap();
        for (index, correction) in flow.correction.iter_mut().enumerate() {
            *correction = grid.cell_at_index(index)[2] as f64;
        }
        // Y arrives at q/4. The later X/Z coarrival at q/2 cannot
        // touch the solid on the Y side that the trajectory already left.
        let config = ProbeConfig {
            start_m: [-2.0 * MIN_METRE, -MIN_METRE, -2.0 * MIN_METRE],
            finish_x_m: 0.5,
            target_y_m: 0.5,
            gate_half_width_m: 0.25,
            max_lateral_velocity_m_s: 4.0,
            tick_s: 0.25,
            horizon_s: 0.25,
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        let observed = probe.step(4.0).unwrap();
        assert_eq!(observed.cell, [1, 2, 2]);
        assert_eq!(observed.position_m, [0.5; 3]);
        assert_eq!(observed.elapsed_s, 0.125);
        assert_eq!(observed.effort_m, 0.5);
        assert_eq!(
            observed.outcome.unwrap().terminal,
            ProbeTerminal::Finished { gate_hit: true }
        );

        let mut simultaneous = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [-2.0 * MIN_METRE; 3],
                ..config
            },
        )
        .unwrap();
        let initial = simultaneous.observe();
        // A genuine shared arrival touches the corner solid, and its
        // positive terminal duration cannot be published at this clock.
        assert_eq!(
            simultaneous.step(4.0),
            Err(ProbeError::UnrepresentableMotion { cell: initial.cell })
        );
        assert_eq!(simultaneous.observe(), initial);
    }

    #[test]
    fn a_zero_rounded_seam_can_share_an_affine_tangent_but_requires_its_continuity() {
        let grid = Grid::new([-1.0, 0.0, 0.0], [3, 2, 1], 1.0).unwrap();
        let mut flow = solve(
            Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
            4.0,
            SolverOptions::default(),
        )
        .unwrap();
        let config = ProbeConfig {
            start_m: [-MIN_METRE, 0.5, 0.5],
            finish_x_m: 0.5,
            target_y_m: 0.75,
            gate_half_width_m: 0.25,
            max_lateral_velocity_m_s: 1.0,
            tick_s: 0.25,
            horizon_s: 0.25,
        };
        for x in 0..3 {
            flow.correction[grid.index([x, 1, 0]).unwrap()] = 1.0;
        }
        let mut uniform = Probe::new(&flow, config).unwrap();
        let finish = uniform.step(0.0).unwrap();
        assert_eq!(finish.cell, [1, 0, 0]);
        assert_eq!(finish.elapsed_s, 0.125);
        assert_eq!(finish.position_m[1], 0.5 * 0.5_f64.exp());

        flow.correction[grid.index([1, 1, 0]).unwrap()] = 0.0;
        let mut jump = Probe::new(&flow, config).unwrap();
        let initial = jump.observe();
        assert_eq!(
            jump.step(0.0),
            Err(ProbeError::UnrepresentableMotion { cell: initial.cell })
        );
        assert_eq!(jump.observe(), initial);
    }

    #[test]
    fn a_zero_rounded_seam_cannot_reuse_a_tangent_with_shifted_bounds() {
        let grid = Grid::new([-2.0, -2.0, 0.0], [4, 4, 1], 1.0).unwrap();
        let epsilon = 2.0_f64.powi(-55);
        let lateral_rate_m_s = 4.0 * epsilon;
        for (sign, parked_y) in [(1.0, 2), (-1.0, 1)] {
            let mut flow = solve(
                Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
                4.0,
                SolverOptions::default(),
            )
            .unwrap();
            for (index, correction) in flow.correction.iter_mut().enumerate() {
                let [x, y, _] = grid.cell_at_index(index);
                let y = if sign > 0.0 { y } else { 3 - y };
                *correction = match y {
                    0 => 0.0,
                    1 => epsilon,
                    _ if x < 2 => 2.0 * epsilon,
                    _ => epsilon,
                };
            }
            let parked_cell = [1, parked_y, 0];
            let diagonal_cell = [2, 3 - parked_y, 0];
            assert_eq!(
                cell_field(&flow, parked_cell).unwrap()[1].normalized_speeds,
                cell_field(&flow, diagonal_cell).unwrap()[1].normalized_speeds
            );
            let mut probe = Probe::new(
                &flow,
                ProbeConfig {
                    start_m: [-5.0 * MIN_METRE, -sign * MIN_METRE, 0.5],
                    finish_x_m: 0.5,
                    target_y_m: 0.0,
                    gate_half_width_m: 0.25,
                    max_lateral_velocity_m_s: 1.0,
                    tick_s: MIN_METRE,
                    horizon_s: 4.0 * MIN_METRE,
                },
            )
            .unwrap();
            // The first hold reaches Y = 0 and leaves X one quantum short
            // of its face. The second command parks Y until X reaches its
            // face at a quarter quantum and selects the diagonal voxel.
            let decision = probe.step(sign * (1.0 - lateral_rate_m_s)).unwrap();
            assert_eq!(decision.cell, parked_cell);
            assert_eq!(decision.position_m, [-MIN_METRE, 0.0, 0.5]);
            assert_eq!(decision.ambient_velocity_m_s[1], sign * lateral_rate_m_s);
            assert_eq!(
                probe.step(-sign * lateral_rate_m_s),
                Err(ProbeError::UnrepresentableMotion { cell: parked_cell })
            );
            assert_eq!(probe.observe(), decision);
        }
    }

    #[test]
    fn the_later_coarrival_at_a_diagonal_solid_wins_a_finish_tie() {
        let grid = Grid::new([0.0; 3], [4, 4, 4], 1.0).unwrap();
        let finish_s = 0.25_f64;
        let tie_gap_m = f64::from_bits(finish_s.to_bits() + EVENT_TIME_ULPS) - finish_s;
        for (y_sign, y_neighbor) in [(1.0, 2), (-1.0, 0)] {
            for (z_sign, z_neighbor) in [(1.0, 2), (-1.0, 0)] {
                let cell = [1; 3];
                let diagonal = [1, y_neighbor, z_neighbor];
                let mut solid = vec![false; grid.cell_count()];
                solid[grid.index(diagonal).unwrap()] = true;
                let mut flow = solve(
                    Domain::new(grid, solid).unwrap(),
                    1.0,
                    SolverOptions::default(),
                )
                .unwrap();
                for (index, correction) in flow.correction.iter_mut().enumerate() {
                    *correction = z_sign * (grid.cell_at_index(index)[2] as f64 - 1.0);
                }
                assert!(flow.is_fluid([1, y_neighbor, 1]) && flow.is_fluid([1, 1, z_neighbor]));
                let y_face_m = if y_sign > 0.0 { 2.0 } else { 1.0 };
                let z_face_m = if z_sign > 0.0 { 2.0 } else { 1.0 };
                let mut probe = Probe::new(
                    &flow,
                    ProbeConfig {
                        start_m: [
                            1.25,
                            y_face_m - y_sign * (finish_s + tie_gap_m),
                            z_face_m - z_sign * (finish_s + tie_gap_m),
                        ],
                        finish_x_m: 1.5,
                        target_y_m: 1.5,
                        gate_half_width_m: 0.5,
                        max_lateral_velocity_m_s: 1.0,
                        tick_s: 0.5,
                        horizon_s: 0.5,
                    },
                )
                .unwrap();
                let observed = probe.step(y_sign).unwrap();
                let outcome = observed.outcome.unwrap();
                assert_eq!(outcome.terminal, ProbeTerminal::Solid { cell: diagonal });
                assert_eq!(outcome.score, 0.0);
                assert_eq!(observed.cell, cell);
                assert_eq!(observed.position_m, [1.5, y_face_m, z_face_m]);
                assert_eq!(observed.elapsed_s, finish_s);
                assert_eq!(observed.effort_m, finish_s);
            }
        }
    }

    #[test]
    fn an_above_range_constant_rate_can_continue_through_two_short_holds() {
        let grid = Grid::new([0.0; 3], [3, 3, 1], 1.0).unwrap();
        let inlet_m_s = 2.0_f64.powi(980);
        let mut flow = solve(
            Domain::new(grid, vec![false; grid.cell_count()]).unwrap(),
            inlet_m_s,
            SolverOptions::default(),
        )
        .unwrap();
        for (index, correction) in flow.correction.iter_mut().enumerate() {
            *correction = grid.cell_at_index(index)[1] as f64 - 1.0;
        }
        let tick_s = f64::from_bits(1 << 24);
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [0.25, 1.25, 0.5],
                finish_x_m: 0.5,
                target_y_m: 1.25,
                gate_half_width_m: 0.25,
                max_lateral_velocity_m_s: f64::MAX,
                tick_s,
                horizon_s: 2.0 * tick_s,
            },
        )
        .unwrap();
        let first = probe.step(f64::MAX).unwrap();
        assert_eq!(first.elapsed_s, tick_s);
        assert_eq!(first.position_m[1], 1.25 + f64::MAX * tick_s);
        assert!(first.outcome.is_none());
        let second = probe.step(f64::MAX).unwrap();
        assert_eq!(second.elapsed_s, 2.0 * tick_s);
        assert_eq!(second.effort_m, f64::MAX * second.elapsed_s);
        assert_eq!(second.position_m[1], 1.25 + second.effort_m);
        assert_eq!(second.outcome.unwrap().terminal, ProbeTerminal::TimedOut);
    }

    #[test]
    fn a_scaled_large_rate_rounds_subnormal_flight_time_once() {
        let unit_m = 2.0_f64.powi(-54);
        let grid = Grid::new([0.0; 3], [2, 1, 1], 64.0 * unit_m).unwrap();
        let speed_m_s = 1.5 * 2.0_f64.powi(1023);
        let motion = AxisMotion::new(
            AxisField {
                bounds: grid.cell_axis(0),
                normalized_speeds: [1.0; 2],
                inlet_speed_m_s: speed_m_s,
            },
            Compensated::from_f64(31.0 * unit_m),
            speed_m_s,
        )
        .unwrap();
        // A gap of 33 * 2^-54 m at 3 * 2^1023 m/s arrives after
        // 11/8 subnormal time units. Rounding in scale-two units first
        // would make the reported duration two units.
        let time = motion.event(None).unwrap().time;
        assert_eq!(time.finite(), Some(Compensated::from_f64(MIN_METRE)));
        assert_eq!(
            time.lifted(),
            Some(Compensated::from_f64(
                11.0 * (0.125 * FINE_SCALE) * MIN_METRE
            ))
        );
    }

    #[test]
    fn terminal_contenders_survive_only_before_or_at_an_internal_crossing() {
        let grid = Grid::new([0.0; 3], [4, 3, 3], 1.0).unwrap();
        let cell = [1; 3];
        for (early, late, internal) in [
            (0, 1, 2),
            (0, 2, 1),
            (1, 0, 2),
            (1, 2, 0),
            (2, 0, 1),
            (2, 1, 0),
        ] {
            let mut solid = vec![false; grid.cell_count()];
            for axis in [early, late] {
                let mut neighbor = cell;
                neighbor[axis] += 1;
                solid[grid.index(neighbor).unwrap()] = true;
            }
            let flow = solve(
                Domain::new(grid, solid).unwrap(),
                1.0,
                SolverOptions::default(),
            )
            .unwrap();
            let position = Position {
                offsets_m: [Compensated::from_f64(2.0); 3],
                fine_m: [Compensated::ZERO; 3],
                errors_m: [0.0; 3],
                errors_fine_m: [Some(0.0); 3],
                cell,
            };
            let incidence = Incidence::at(grid, position, cell_field(&flow, cell).unwrap());
            for ([a, b, c], retained) in [
                ([0_u64, 2, 4], [true, true, false]),
                ([0, 2, 2], [true; 3]),
                ([0, 0, 2], [true, true, false]),
                ([0, 4, 2], [true, false, false]),
                ([0, 2, 0], [true; 3]),
                ([2, 4, 0], [false, false, true]),
                ([0, 0, 0], [true; 3]),
            ] {
                let mut arrivals = [0; 3];
                arrivals[early] = a;
                arrivals[late] = b;
                arrivals[internal] = c;
                let order = std::array::from_fn(|x| {
                    std::array::from_fn(|y| Some(arrivals[x].cmp(&arrivals[y])))
                });
                let split = incidence
                    .split_arrivals(&flow, [true; 3], false, true, order, |x, y| {
                        arrivals[x].abs_diff(arrivals[y]) <= EVENT_TIME_ULPS
                    })
                    .unwrap()
                    .unwrap_or([true; 3]);
                assert_eq!([split[early], split[late], split[internal]], retained);
            }
        }
    }

    #[test]
    fn later_face_pairs_share_incidence_only_at_a_certified_coarrival() {
        let grid = Grid::new([0.0; 3], [4, 3, 3], 1.0).unwrap();
        let cell = [1; 3];
        for (early, a, b) in [(0, 1, 2), (1, 0, 2), (2, 0, 1)] {
            let mut early_neighbor = cell;
            early_neighbor[early] += 1;
            let mut diagonal = cell;
            diagonal[a] += 1;
            diagonal[b] += 1;
            for blocked in [false, true] {
                let mut solid = vec![false; grid.cell_count()];
                solid[grid.index(early_neighbor).unwrap()] = true;
                solid[grid.index(diagonal).unwrap()] = blocked;
                let flow = solve(
                    Domain::new(grid, solid).unwrap(),
                    1.0,
                    SolverOptions::default(),
                )
                .unwrap();
                let position = Position {
                    offsets_m: [Compensated::from_f64(2.0); 3],
                    fine_m: [Compensated::ZERO; 3],
                    errors_m: [0.0; 3],
                    errors_fine_m: [Some(0.0); 3],
                    cell,
                };
                let incidence = Incidence::at(grid, position, cell_field(&flow, cell).unwrap());
                let early_only = Some(std::array::from_fn(|axis| axis == early));
                for (later_order, expected) in [
                    (
                        Some(Ordering::Equal),
                        Ok(if blocked { None } else { early_only }),
                    ),
                    (Some(Ordering::Less), Ok(early_only)),
                    (Some(Ordering::Greater), Ok(early_only)),
                    (
                        None,
                        if blocked {
                            Err(ProbeError::UnrepresentableMotion { cell })
                        } else {
                            Ok(early_only)
                        },
                    ),
                ] {
                    let order = std::array::from_fn(|left| {
                        std::array::from_fn(|right| {
                            if left == right {
                                Some(Ordering::Equal)
                            } else if left == early {
                                Some(Ordering::Less)
                            } else if right == early {
                                Some(Ordering::Greater)
                            } else if left == a {
                                later_order
                            } else {
                                later_order.map(Ordering::reverse)
                            }
                        })
                    });
                    let selected =
                        incidence.split_arrivals(&flow, [true; 3], false, true, order, |_, _| true);
                    assert_eq!(
                        selected, expected,
                        "early axis {early}, blocked {blocked}, later order {later_order:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_horizon_tie_encloses_both_edges_of_the_arrival_interval() {
        let horizon_s = 1.5_f64;
        let ulp_s = horizon_s.next_up() - horizon_s;
        for (offset, radius, ties) in [
            (-3, 6.0, false),
            (3, 6.0, false),
            (-2, 2.0, true),
            (2, 2.0, true),
            (0, 4.0, true),
            (-2, 2.0_f64.next_up(), false),
            (2, 2.0_f64.next_up(), false),
        ] {
            let event_s = f64::from_bits(horizon_s.to_bits().checked_add_signed(offset).unwrap());
            assert_eq!(
                certifies_horizon_tie(
                    Compensated::ZERO,
                    Compensated::ZERO,
                    Compensated::from_f64(event_s),
                    horizon_s,
                    radius * ulp_s,
                ),
                ties,
                "offset {offset}, radius {radius}"
            );
        }
        let horizon_s = f64::from_bits(f64::MAX.to_bits() - EVENT_TIME_ULPS);
        let first_s = f64::from_bits(horizon_s.to_bits() - EVENT_TIME_ULPS);
        assert!(certifies_horizon_tie(
            Compensated::from_f64(0.5 * first_s),
            Compensated::from_f64(0.25 * first_s),
            Compensated::from_f64(0.25 * first_s),
            horizon_s,
            0.0,
        ));
    }

    #[test]
    fn an_exact_horizon_tie_checks_residuals_at_both_window_edges() {
        let horizon_s = 1.5_f64;
        let ulp_s = horizon_s.next_up() - horizon_s;
        for direction in [-1.0, 1.0] {
            let edge_s = horizon_s + direction * 4.0 * ulp_s;
            for (offset, expected) in [(-0.25, true), (0.0, true), (0.25, false)] {
                let arrival = Compensated::sum(edge_s, direction * offset * ulp_s);
                assert_eq!(arrival.rounded(), edge_s);
                assert_eq!(
                    certifies_horizon_tie(
                        Compensated::ZERO,
                        Compensated::ZERO,
                        arrival,
                        horizon_s,
                        0.0
                    ),
                    expected
                );
            }
        }
    }

    #[test]
    fn a_finish_cannot_waive_the_deadline_with_only_one_edge_in_the_tie_window() {
        let grid = Grid::new([0.0; 3], [2, 1, 1], 2.0).unwrap();
        let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
        let flow = solve(domain, 1.0, SolverOptions::default()).unwrap();
        let tick_s = 1.5_f64;
        let ulp_s = tick_s.next_up() - tick_s;
        for ends_at_horizon in [false, true] {
            for (offset, radius, fits) in [
                (-3.0, 6.0, false),
                (3.0, 6.0, false),
                (-1.0, 2.0, true),
                (1.0, 2.0, true),
            ] {
                let nominal_s = tick_s + offset * ulp_s;
                let mut probe = Probe::new(
                    &flow,
                    ProbeConfig {
                        start_m: [0.25, 1.0, 1.0],
                        finish_x_m: 0.25 + nominal_s,
                        target_y_m: 1.0,
                        gate_half_width_m: 0.5,
                        max_lateral_velocity_m_s: 1.0,
                        tick_s,
                        horizon_s: if ends_at_horizon { tick_s } else { 2.0 },
                    },
                )
                .unwrap();
                probe.position.errors_m[0] = radius * ulp_s;
                let before = probe.observe();
                if ends_at_horizon && fits {
                    let after = probe.step(0.0).unwrap();
                    assert_eq!(after.elapsed_s, nominal_s.min(tick_s));
                    assert_eq!(
                        after.outcome.unwrap().terminal,
                        ProbeTerminal::Finished { gate_hit: true }
                    );
                } else {
                    assert_eq!(
                        probe.step(0.0),
                        Err(ProbeError::UnrepresentableMotion { cell: before.cell })
                    );
                    assert_eq!(probe.observe(), before);
                }
            }
        }
    }

    #[test]
    fn an_unresolved_crossing_cannot_select_the_finish_sample() {
        let grid = Grid::new([0.0; 3], [3, 2, 1], 0.25).unwrap();
        let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
        let flow = solve(domain, 1.0, SolverOptions::default()).unwrap();
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                start_m: [0.0625, 0.125, 0.125],
                finish_x_m: 0.1875_f64.next_up(),
                target_y_m: 0.1875,
                gate_half_width_m: 0.0625,
                max_lateral_velocity_m_s: 1.0,
                tick_s: 0.25,
                horizon_s: 1.0,
            },
        )
        .unwrap();
        // The carried radius admits positions both above and below the seam
        // at the finish. Those paths disagree on the voxel and gate result.
        probe.position.errors_m[1] = 2.0_f64.powi(-55).next_up();
        let initial = probe.observe();
        for _ in 0..2 {
            assert_eq!(probe.step(1.0), Err(probe.position.numeric_error()));
            assert_eq!(probe.observe(), initial);
        }
        let retried = probe.step(0.25).unwrap();
        assert_eq!(retried.cell, initial.cell);
        assert_eq!(retried.effort_m, 0.25 * retried.elapsed_s);
        assert_eq!(
            retried.outcome.unwrap().terminal,
            ProbeTerminal::Finished { gate_hit: true }
        );
    }

    #[test]
    fn a_near_tie_can_change_solid_incidence_with_an_unchanged_trace() {
        let grid = Grid::new([0.0; 3], [3, 2, 1], 0.25).unwrap();
        let mut solid = vec![false; grid.cell_count()];
        solid[grid.index([1, 1, 0]).unwrap()] = true;
        let mut flow = solve(
            Domain::new(grid, solid).unwrap(),
            1.0,
            SolverOptions::default(),
        )
        .unwrap();
        // Prescribe the same rates on both sides of the X face in the lower row.
        flow.correction.fill(0.0);
        let start_y_m = 0.125_f64.next_down();
        let config = ProbeConfig {
            start_m: [0.375, start_y_m, 0.125],
            finish_x_m: 0.625,
            target_y_m: 0.375,
            gate_half_width_m: 0.0625,
            max_lateral_velocity_m_s: 1.0,
            tick_s: 0.1875,
            horizon_s: 0.5,
        };
        let mut probe = Probe::new(&flow, config).unwrap();
        let reached = probe.step(1.0).unwrap();
        assert_eq!(reached.cell, [2, 1, 0]);
        assert!(reached.outcome.is_none());

        let initial = probe.reset();
        // The carried radius now admits either order, and only one avoids the solid.
        probe.position.errors_m[1] = 2.0 * (0.125 - start_y_m);
        for _ in 0..2 {
            assert_eq!(
                probe.step(1.0),
                Err(ProbeError::UnrepresentableMotion { cell: initial.cell })
            );
            assert_eq!(probe.observe(), initial);
        }
        let retried = probe.step(0.0).unwrap();
        assert_eq!(retried.cell, [2, 0, 0]);
        assert_eq!(retried.elapsed_s, config.tick_s);
        assert_eq!(retried.effort_m, 0.0);
    }

    #[test]
    fn an_overflowed_flight_uses_the_nearest_admissible_position() {
        let grid = Grid::new([0.0; 3], [2, 1, 1], 2.0).unwrap();
        let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
        let inlet_m_s = f64::from_bits(1 << 50); // 2^-1024
        let flow = solve(domain, inlet_m_s, SolverOptions::default()).unwrap();
        let nominal = Position::start(&flow, [0.5, 1.0, 1.0]).unwrap();
        let plane_m = Compensated::from_f64(1.5);
        let horizon_s = Compensated::from_f64(f64::MAX);
        let motion = AxisMotion::new(
            cell_field(&flow, nominal.cell).unwrap()[0],
            nominal.offsets_m[0],
            0.0,
        )
        .unwrap();
        assert_eq!(
            motion.time_at(plane_m, Compensated::ZERO),
            Some(FlightTime::Overflow)
        );
        let margin_m = 2.0_f64.powi(-53);
        // At the largest finite deadline the exact travel is 1 - 2^-53 m.
        // A radius of 2^-53 m admits a contact exactly at the cutoff.
        for ends_at_horizon in [false, true] {
            for (radius_m, can_advance) in [
                (0.0, true),
                (margin_m.next_down(), true),
                (margin_m, false),
                (margin_m.next_up(), false),
                (2.0 * margin_m, false),
            ] {
                let mut position = nominal;
                position.errors_m[0] = radius_m;
                let result = advance(
                    &flow,
                    position,
                    0.0,
                    FinishGate {
                        x_offset_m: plane_m,
                        target_y_offset_m: Compensated::ZERO,
                        half_width_m: 1.0,
                    },
                    horizon_s,
                    Compensated::ZERO,
                    ends_at_horizon.then_some(horizon_s.rounded()),
                );
                if can_advance {
                    let result = result.unwrap();
                    assert!(result.contact.is_none());
                    assert_eq!(result.duration_s, horizon_s);
                    assert_eq!(result.position.cell, nominal.cell);
                    assert!(
                        compare_plane(
                            result.position.x_offset_m(),
                            result.position.fine_m[0],
                            plane_m
                        )
                        .is_lt()
                    );
                } else {
                    assert_eq!(result.err(), Some(nominal.numeric_error()));
                }
            }
        }
        let elapsed_s = Compensated::from_f64(2.0_f64.powi(972));
        assert!(motion.stays_clear(Some(plane_m), elapsed_s, horizon_s, 0.0, 2.0 * margin_m));

        let reflected = AxisField {
            bounds: grid.cell_axis(0),
            normalized_speeds: [-1.0; 2],
            inlet_speed_m_s: inlet_m_s,
        };
        let motion = AxisMotion::new(reflected, Compensated::from_f64(1.5), 0.0).unwrap();
        let plane_m = Compensated::from_f64(0.5);
        assert_eq!(
            motion.time_at(plane_m, Compensated::ZERO),
            Some(FlightTime::Overflow)
        );
        assert!(motion.stays_short_of(plane_m, -1.0, horizon_s, margin_m.next_down()));
        assert!(!motion.stays_short_of(plane_m, -1.0, horizon_s, 2.0 * margin_m));
    }

    #[test]
    fn a_nominally_unreachable_flight_can_have_an_unresolved_direction() {
        let grid = Grid::new([0.0; 3], [2, 1, 1], 2.0).unwrap();
        let field = AxisField {
            bounds: grid.cell_axis(0),
            normalized_speeds: [0.0, -1.0],
            inlet_speed_m_s: 1.0,
        };
        let motion = AxisMotion::new(field, Compensated::ONE, 0.0).unwrap();
        assert_eq!(
            motion.time_at(Compensated::ZERO, Compensated::ZERO),
            Some(FlightTime::Unreachable)
        );
        assert!(motion.direction_resolved(0.25));
        assert!(!motion.direction_resolved(1.0));

        let unstable = AxisField {
            normalized_speeds: [-1.0, 1.0],
            ..field
        };
        let parked = AxisMotion::new(unstable, Compensated::ONE, 0.0).unwrap();
        assert_eq!(parked.event(None).unwrap().time, FlightTime::Unreachable);
        assert!(parked.direction_resolved(0.0));
        assert!(!parked.direction_resolved(MIN_METRE));
    }

    #[test]
    fn constant_commanded_face_time_keeps_the_speed_residual() {
        let grid = Grid::new([0.0; 3], [2, 1, 1], 0.25).unwrap();
        let field = AxisField {
            bounds: grid.cell_axis(0),
            normalized_speeds: [1.0; 2],
            inlet_speed_m_s: 1.0,
        };
        let decision_s = Compensated::from_f64(0.125);
        let perturbation_m_s = 2.0_f64.powi(-55);
        for (command, expected) in [
            (-perturbation_m_s, core::cmp::Ordering::Greater),
            (0.0, core::cmp::Ordering::Equal),
            (perturbation_m_s, core::cmp::Ordering::Less),
        ] {
            let motion = AxisMotion::new(field, Compensated::from_f64(0.125), command).unwrap();
            let face_s = motion.event(None).unwrap().time.finite().unwrap();
            assert_eq!(face_s.rounded(), decision_s.rounded());
            assert_eq!(face_s.partial_cmp(&decision_s), Some(expected));
        }
    }

    #[test]
    fn a_rational_cell_fraction_keeps_exact_cancellation_and_signed_residuals() {
        let grid = Grid::new([0.0; 3], [2, 1, 1], 0.375).unwrap();
        let field = AxisField {
            bounds: grid.cell_axis(0),
            normalized_speeds: [0.0, 3.0],
            inlet_speed_m_s: 1.0,
        };
        let drive = CommandedAxis::new(field, -1.0).unwrap();
        for residual in [-f64::from_bits(1), 0.0, f64::from_bits(1)] {
            let offset_m = Compensated::sum(0.125, residual);
            assert_eq!(drive.speed_at(offset_m).unwrap().rounded(), 8.0 * residual);
        }
    }

    #[test]
    fn decay_retains_the_offset_on_either_side_of_an_equilibrium() {
        let grid = Grid::new([0.0; 3], [2, 1, 1], 1.0).unwrap();
        let duration_s = Compensated::from_f64(40.0);
        for (speeds, start, equilibrium, command) in [
            ([0.0, -1.0], 0.5, 0.0, 0.0),
            ([1.0, 0.0], 0.5, 1.0, 0.0),
            ([0.5, -0.5], 0.125, 0.25, -0.25),
            ([0.5, -0.5], 0.875, 0.25, -0.25),
        ] {
            let field = AxisField {
                bounds: grid.cell_axis(0),
                normalized_speeds: speeds,
                inlet_speed_m_s: 1.0,
            };
            let motion = AxisMotion::new(field, Compensated::from_f64(start), command).unwrap();
            let (arrived, _) = motion.position_after(duration_s).unwrap();
            let offset = arrived.minus(Compensated::from_f64(equilibrium)).rounded();
            let expected_offset = (start - equilibrium) * (-40.0_f64).exp();
            assert!((offset / expected_offset - 1.0).abs() <= 4.0 * f64::EPSILON);
        }
    }

    #[test]
    fn decay_preserves_a_representable_offset_after_attenuation_underflows() {
        let edge_m = 2.0_f64.powi(500);
        let grid = Grid::new([0.0; 3], [2, 1, 1], edge_m).unwrap();
        let field = AxisField {
            bounds: grid.cell_axis(0),
            normalized_speeds: [0.0, -1.0],
            inlet_speed_m_s: edge_m,
        };
        let initial_gap_m = edge_m * 0.5;
        let motion = AxisMotion::new(field, Compensated::from_f64(initial_gap_m), 0.0).unwrap();
        let duration_s = 800.0_f64;
        assert_eq!((-duration_s).exp(), 0.0);
        let gap_m = motion
            .position_after(Compensated::from_f64(duration_s))
            .unwrap()
            .0
            .rounded();
        let expected_gap_m = (initial_gap_m.ln() - duration_s).exp();
        assert!(gap_m > 0.0);
        // The independent logarithmic formula rounds an exponent of magnitude
        // O(duration_s) before exponentiating it.
        assert!((gap_m / expected_gap_m - 1.0).abs() <= 4.0 * f64::EPSILON * duration_s);
        assert!(
            motion
                .position_after(Compensated::from_f64(2000.0))
                .is_none()
        );
    }

    #[test]
    fn decay_keeps_widened_gaps_on_both_sides_of_an_impermeable_face() {
        for (edge_m, duration_s, gap_quanta) in [
            (1.0, 744.0, 0.388_204_723_843_779_1),
            (1.0, 780.0, 9.004_497_197_640_458e-17),
            (1.0, 788.088_541_669_361_7, 2.764_715_539_838_036_4e-20),
            (2.0_f64.powi(500), 1120.0, 6.446_640_498_369_363e-14),
        ] {
            let grid = Grid::new([0.0; 3], [2, 1, 1], edge_m).unwrap();
            for (rates, start_m, face_m, side) in [
                ([0.0, -1.0], 0.25 * edge_m, 0.0, Ordering::Greater),
                ([1.0, 0.0], 0.75 * edge_m, edge_m, Ordering::Less),
            ] {
                let field = AxisField {
                    bounds: grid.cell_axis(0),
                    normalized_speeds: rates,
                    inlet_speed_m_s: edge_m,
                };
                let face_m = Compensated::from_f64(face_m);
                let motion = AxisMotion::new(field, Compensated::from_f64(start_m), 0.0).unwrap();
                let (offset_m, fine_m) = motion
                    .position_after(Compensated::from_f64(duration_s))
                    .unwrap();
                assert_eq!(offset_m, face_m);
                assert_eq!(compare_plane(offset_m, fine_m, face_m), side);
                // Compare (edge / 4) * exp(-duration) in ordinary quanta,
                // allowing one quantum of the widened lattice.
                let observed = fine_m.rounded().abs() / (MIN_METRE * FINE_SCALE);
                let accuracy = 8.0 * f64::EPSILON * gap_quanta + FINE_SCALE.recip();
                assert!((observed - gap_quanta).abs() <= accuracy);
            }
        }
    }

    #[test]
    fn decay_preserves_a_subnormal_gap_at_a_face_with_a_low_word() {
        let edge_m = 0.25_f64.next_up();
        let grid = Grid::new([0.0; 3], [5, 1, 1], edge_m).unwrap();
        for (index, rates, start_m, sign) in
            [(2, [1.0, 0.0], 0.625, -1.0), (3, [0.0, -1.0], 0.875, 1.0)]
        {
            let bounds = grid.cell_axis(index);
            let face = grid.plane_offset_m(3);
            assert_ne!(face.residual(), 0.0);
            let field = AxisField {
                bounds,
                normalized_speeds: rates,
                inlet_speed_m_s: edge_m,
            };
            let motion = AxisMotion::new(field, Compensated::from_f64(start_m), 0.0).unwrap();
            let duration_s = Compensated::from_f64(710.0);
            let (at_m, fine_m) = motion.position_after(duration_s).unwrap();
            assert_eq!(at_m, face);
            assert_eq!(fine_m.rounded().signum(), sign);
            let gap_m = (fine_m.rounded() / FINE_SCALE).abs();
            assert!((5.5e-310..5.7e-310).contains(&gap_m));

            assert_eq!(
                motion.time_at(face, Compensated::ZERO),
                Some(FlightTime::Unreachable)
            );
            let arrival_s = motion.time_at(at_m, fine_m).unwrap().finite().unwrap();
            assert!((arrival_s.rounded() - duration_s.rounded()).abs() < 1.0e-10);
            let error_m = motion.propagated_error(at_m, fine_m, duration_s, 0.0);
            assert!(error_m < gap_m * 1.0e-7);

            let next = AxisMotion::with_fine(field, at_m, fine_m, 0.0).unwrap();
            for hold_s in [0.25, 1.0] {
                let hold = Compensated::from_f64(hold_s);
                assert!(next.stays_clear(None, Compensated::ZERO, hold, 0.0, error_m));
                let (next_m, next_fine_m) = next.position_after(hold).unwrap();
                assert_eq!(next_m, face);
                let next_gap = (next_fine_m.rounded() / FINE_SCALE).abs();
                assert!((next_gap / gap_m - (-hold_s).exp()).abs() < 1.0e-12);
                let next_error_m = next.propagated_error(next_m, next_fine_m, hold, error_m);
                assert!(next_error_m < next_gap * 1.0e-7);
            }
        }
    }
}
