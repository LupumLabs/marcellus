use super::field::{Cell, Geometry, TraceField, commanded_rates};
use super::guard::check_guard_before;
use super::interval::{AffineEnvelope, Interval};
use super::{
    EpisodeWords, FirstGateEpisode, FirstGateField, FirstGateTransferError, GateFinishBounds,
    TransferFailure, TransferGuard, TransferPanel, TransferPath, TransferSide, TransferWindow,
    TransferWork,
};
use crate::domain::FaceConnection;
use crate::{Domain, Face};

#[cfg(test)]
mod tests;

#[derive(Clone, Copy)]
struct State {
    cell: Cell,
    hold: usize,
    clock: Interval,
    position: [Interval; 3],
}

pub(super) fn check_path(
    episode: FirstGateEpisode<'_>,
    words: &EpisodeWords,
    input: FirstGateField<'_>,
    geometry: Geometry,
    side: TransferSide,
    panel_limit: usize,
) -> Result<TransferPath, FirstGateTransferError> {
    let mut state = State {
        cell: [0; 3],
        hold: 0,
        clock: Interval::point(0.0),
        position: episode.start_m.map(Interval::point),
    };
    let mut work = TransferWork::default();
    let mut proof = || {
        state.cell = geometry.start_cell(words.start)?;
        geometry.check_corridor(input.domain, words.corridor, &mut work)?;
        let mut field = TraceField::new(input, episode.inlet_speed_m_s)?;
        let mut panels = Vec::new();
        let mut effort_prefix = Interval::point(0.0);
        let mut hold_start = 0.0;
        loop {
            if work.attempted_panels == panel_limit {
                return Err(TransferFailure::PanelLimit);
            }
            work.attempted_panels += 1;
            let hold = episode.holds[state.hold];
            let bounds = geometry.cell_bounds(state.cell);
            let ambient_rates = field.rates(state.cell, &mut work)?;
            let rates = commanded_rates(ambient_rates, hold.lateral_velocity_m_s)?;
            let axes = [
                AxisFlow::new(bounds[0], rates[0])?,
                AxisFlow::new(bounds[1], rates[1])?,
                AxisFlow::new(bounds[2], rates[2])?,
            ];
            let mut candidates = candidates(episode, geometry, input.domain, state, bounds, axes)?;
            let first = select_guard(&mut candidates, &mut work)?;
            let elapsed = Interval::new(first.duration_s[0], first.duration_s[1])
                .ok_or(TransferFailure::UnprovedGuard { window: first })?;
            if !matches!(
                first.guard,
                TransferGuard::Finish | TransferGuard::Hold | TransferGuard::FluidFace(_)
            ) {
                return Err(TransferFailure::CompetingTerminal { guard: first.guard });
            }
            let end = panel_end(episode, state, bounds, axes, first.guard, elapsed)?;
            let swept = core::array::from_fn(|axis| state.position[axis].hull(end.position[axis]));
            for (axis, interval) in swept.into_iter().enumerate() {
                let [lower, upper] = episode.corridor_m[axis];
                if !(lower < interval.lower && interval.upper < upper) {
                    return Err(TransferFailure::SweptClearance {
                        axis,
                        swept_m: interval.endpoints(),
                    });
                }
            }
            let axial_floor = axes[0]
                .lower
                .velocity(swept[0].lower)
                .ok_or(TransferFailure::ArithmeticRange)?
                .lower
                .min(
                    axes[0]
                        .lower
                        .velocity(swept[0].upper)
                        .ok_or(TransferFailure::ArithmeticRange)?
                        .lower,
                );
            if axial_floor <= 0.0 {
                return Err(TransferFailure::NonpositiveAxialSpeed {
                    lower_m_s: axial_floor,
                });
            }

            let mut next = end;
            let mut crossing_floor = None;
            match first.guard {
                TransferGuard::FluidFace(face) => {
                    let index = geometry.grid.index(state.cell).unwrap();
                    let FaceConnection::Shared(neighbor) =
                        input.domain.face_connection(index, face)
                    else {
                        return Err(TransferFailure::UnresolvedContinuation { face });
                    };
                    next.cell = geometry.grid.cell_at_index(neighbor);
                    let outgoing = commanded_rates(
                        field.rates(next.cell, &mut work)?,
                        hold.lateral_velocity_m_s,
                    )?;
                    let axis = face as usize / 2;
                    let side = face as usize % 2;
                    let incoming = rates[axis][side];
                    let outgoing = outgoing[axis][1 - side];
                    // Shared faces carry the same exact common-oriented normal
                    // rate by the graph face law, including the held Y command.
                    let normal_floor = if side == 1 {
                        incoming.lower.min(outgoing.lower)
                    } else {
                        -incoming.upper.max(outgoing.upper)
                    };
                    if normal_floor <= 0.0 {
                        return Err(TransferFailure::UnresolvedContinuation { face });
                    }
                    crossing_floor = Some(normal_floor);
                }
                TransferGuard::Hold => {
                    effort_prefix = effort_at(
                        effort_prefix,
                        hold_start,
                        hold.lateral_velocity_m_s,
                        end.clock,
                    )?;
                    hold_start = hold.until_s;
                    next.hold += 1;
                }
                _ => {}
            }

            panels.push(TransferPanel {
                cell: state.cell,
                hold: state.hold,
                start_time_s: state.clock.endpoints(),
                end_time_s: end.clock.endpoints(),
                swept_m: swept.map(Interval::endpoints),
                axial_speed_lower_m_s: axial_floor,
                crossing_speed_lower_m_s: crossing_floor,
                first,
                competitors: candidates,
            });
            work.accepted_panels += 1;
            if first.guard == TransferGuard::Finish {
                let effort = effort_at(
                    effort_prefix,
                    hold_start,
                    hold.lateral_velocity_m_s,
                    end.clock,
                )?;
                let finish = GateFinishBounds {
                    time_s: end.clock.endpoints(),
                    y_m: end.position[1].endpoints(),
                    effort_m: effort.endpoints(),
                };
                return Ok(TransferPath {
                    finish,
                    panels,
                    work,
                });
            }
            state = next;
        }
    };
    proof().map_err(|reason| FirstGateTransferError::Path {
        side,
        cell: state.cell,
        hold: state.hold,
        reason,
        work: Box::new(work),
    })
}

fn effort_at(
    prefix: Interval,
    hold_start: f64,
    command: f64,
    clock: Interval,
) -> Result<Interval, TransferFailure> {
    clock
        .sub(Interval::point(hold_start))
        .and_then(|time| time.clip(0.0, f64::INFINITY))
        .and_then(|elapsed| elapsed.mul(Interval::point(command.abs())))
        .and_then(|effort| prefix.add(effort))
        .ok_or(TransferFailure::ArithmeticRange)
}

#[derive(Clone, Copy)]
struct AxisFlow {
    lower: AffineEnvelope,
    upper: AffineEnvelope,
}

impl AxisFlow {
    fn new(bounds: [f64; 2], [a, b]: [Interval; 2]) -> Result<Self, TransferFailure> {
        let envelope =
            |rates| AffineEnvelope::new(bounds, rates).ok_or(TransferFailure::ArithmeticRange);
        Ok(Self {
            lower: envelope([a.lower, b.lower])?,
            upper: envelope([a.upper, b.upper])?,
        })
    }

    fn first_root(
        self,
        q: Interval,
        target: f64,
        positive: bool,
        cap: f64,
    ) -> Result<Option<[f64; 2]>, TransferFailure> {
        let (fast, start_fast, slow, start_slow) = if positive {
            (self.upper, q.upper, self.lower, q.lower)
        } else {
            (self.lower, q.lower, self.upper, q.upper)
        };
        let Some([lower, _]) = fast
            .root(start_fast, target, positive, cap)
            .ok_or(TransferFailure::ArithmeticRange)?
        else {
            return Ok(None);
        };
        let upper = slow
            .root(start_slow, target, positive, cap)
            .ok_or(TransferFailure::ArithmeticRange)?
            .map_or(f64::INFINITY, |root| root[1]);
        Ok(Some([lower, upper]))
    }

    fn at_event(self, start: Interval, time: Interval) -> Result<Interval, TransferFailure> {
        // Scalar affine velocity preserves the sign of the initial derivative.
        // Thus extrema in the time window occur at its endpoints, and scalar
        // comparison orders the lower and upper initial-state envelopes.
        let range = |curve: AffineEnvelope, state| {
            Some(
                curve
                    .evolve(state, time.lower)?
                    .hull(curve.evolve(state, time.upper)?),
            )
        };
        let lower = range(self.lower, start.lower)
            .ok_or(TransferFailure::ArithmeticRange)?
            .lower;
        let upper = range(self.upper, start.upper)
            .ok_or(TransferFailure::ArithmeticRange)?
            .upper;
        Interval::new(lower, upper).ok_or(TransferFailure::ArithmeticRange)
    }
}

fn candidates(
    episode: FirstGateEpisode<'_>,
    geometry: Geometry,
    domain: &Domain,
    state: State,
    bounds: [[f64; 2]; 3],
    axes: [AxisFlow; 3],
) -> Result<Vec<TransferWindow>, TransferFailure> {
    let clock = |target| {
        Interval::point(target)
            .sub(state.clock)
            .and_then(|time| time.clip(0.0, f64::INFINITY))
            .ok_or(TransferFailure::ArithmeticRange)
    };
    let deadline = clock(episode.horizon_s)?;
    let mut cap = deadline.upper;
    let mut guards = Vec::with_capacity(9);
    guards.push(TransferWindow {
        guard: TransferGuard::Deadline,
        duration_s: deadline.endpoints(),
    });
    if state.hold + 1 < episode.holds.len() {
        let until = episode.holds[state.hold].until_s;
        let hold = clock(until)?;
        // The current affine mode need only cover possible arrivals through
        // the earlier clock guard, including arrivals exactly at that guard.
        cap = cap.min(hold.upper);
        guards.push(TransferWindow {
            guard: TransferGuard::Hold,
            duration_s: hold.endpoints(),
        });
    }
    if episode.finish_x_m <= bounds[0][1] {
        if state.position[0].upper >= episode.finish_x_m {
            return Err(TransferFailure::UnprovedGuard {
                window: TransferWindow {
                    guard: TransferGuard::Finish,
                    duration_s: [0.0, f64::INFINITY],
                },
            });
        }
        if let Some(duration_s) =
            axes[0].first_root(state.position[0], episode.finish_x_m, true, cap)?
        {
            guards.push(TransferWindow {
                guard: TransferGuard::Finish,
                duration_s,
            });
        }
    }
    let index = geometry.grid.index(state.cell).unwrap();
    // Every bounding face is tested, including reverse transverse crossings.
    for (axis, pair) in Face::PAIRS.into_iter().enumerate() {
        for (side, face) in pair.into_iter().enumerate() {
            let Some(duration_s) =
                axes[axis].first_root(state.position[axis], bounds[axis][side], side == 1, cap)?
            else {
                continue;
            };
            let guard = match domain.face_connection(index, face) {
                FaceConnection::Shared(_) => TransferGuard::FluidFace(face),
                FaceConnection::Inlet | FaceConnection::Outlet => TransferGuard::OpenEnd(face),
                FaceConnection::Sealed if geometry.grid.has_neighbor(state.cell, face) => {
                    TransferGuard::Solid(face)
                }
                FaceConnection::Sealed => TransferGuard::Wall(face),
            };
            guards.push(TransferWindow { guard, duration_s });
        }
    }
    Ok(guards)
}

fn select_guard(
    candidates: &mut Vec<TransferWindow>,
    work: &mut TransferWork,
) -> Result<TransferWindow, TransferFailure> {
    let mut index = 0;
    let mut selected = candidates
        .first()
        .ok_or(TransferFailure::ArithmeticRange)?
        .words()?;
    for (other_index, &other) in candidates.iter().enumerate().skip(1) {
        let other = other.words()?;
        if (other.lower, other.priority) < (selected.lower, selected.priority) {
            index = other_index;
            selected = other;
        }
    }
    let first = candidates.remove(index);
    let mut alternatives = 1;
    let mut overlap = None;
    for &other in candidates.iter() {
        work.guard_comparisons += 1;
        if !check_guard_before(selected, other.words()?) {
            alternatives += 1;
            overlap.get_or_insert(other);
        }
    }
    work.max_pending_alternatives = work.max_pending_alternatives.max(alternatives);
    if let Some(other) = overlap {
        return Err(TransferFailure::AmbiguousGuard { first, other });
    }
    if !first.duration_s[1].is_finite() {
        return Err(TransferFailure::UnprovedGuard { window: first });
    }
    Ok(first)
}

fn panel_end(
    episode: FirstGateEpisode<'_>,
    state: State,
    bounds: [[f64; 2]; 3],
    axes: [AxisFlow; 3],
    guard: TransferGuard,
    elapsed: Interval,
) -> Result<State, TransferFailure> {
    let until = episode.holds[state.hold].until_s;
    let mut next = state;
    next.clock = if guard == TransferGuard::Hold {
        Interval::point(until)
    } else {
        state
            .clock
            .add(elapsed)
            .and_then(|clock| clock.clip(0.0, until))
            .ok_or(TransferFailure::ArithmeticRange)?
    };
    for axis in 0..3 {
        next.position[axis] = axes[axis]
            .at_event(state.position[axis], elapsed)?
            .clip(bounds[axis][0], bounds[axis][1])
            .ok_or(TransferFailure::ArithmeticRange)?;
    }
    match guard {
        TransferGuard::Finish => next.position[0] = Interval::point(episode.finish_x_m),
        TransferGuard::FluidFace(face) => {
            let axis = face as usize / 2;
            next.position[axis] = Interval::point(bounds[axis][face as usize % 2]);
        }
        _ => {}
    }
    Ok(next)
}
