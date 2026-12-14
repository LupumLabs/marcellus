//! First-finish certificates for separated physical-time guards.

mod field;
mod guard;
mod interval;
mod junction;
mod junction_words;
mod path;

use core::fmt;

use self::field::{Geometry, word};
use self::interval::Interval;
use super::FirstGateCell;
use crate::{Domain, Face, LocalVelocityImpedanceError, LocalVelocityPrimal, VelocityComponent};

pub use self::junction::{
    EdgeJunctionCertificate, EdgeJunctionContact, EdgeJunctionError, EdgeJunctionNormal,
    EdgeJunctionSector, certify_edge_junction,
};

const MAX_PANELS: usize = 1_024;

/// A command held until an absolute physical time, from the previous hold or zero.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TransferHold {
    pub until_s: f64,
    pub lateral_velocity_m_s: f64,
}

/// One physical episode shared by both reconstructions.
#[derive(Clone, Copy, Debug)]
pub struct FirstGateEpisode<'a> {
    /// The start must lie in the interior of both the corridor and its voxel on each grid.
    pub start_m: [f64; 3],
    pub finish_x_m: f64,
    pub horizon_s: f64,
    pub inlet_speed_m_s: f64,
    /// An open box whose closure lies strictly inside the common tunnel and meets only active voxels.
    pub corridor_m: [[f64; 2]; 3],
    /// Ends increase strictly, and the last end equals the horizon.
    pub holds: &'a [TransferHold],
}

/// The six face endpoint witnesses for a named supplying voxel.
#[derive(Clone, Copy, Debug)]
pub struct TransferTraceCell<'a> {
    pub cell: [usize; 3],
    pub witness: FirstGateCell<'a>,
}

/// Reusable graph and checked primal evidence, with proposed local face radii.
#[derive(Clone, Copy, Debug)]
pub struct FirstGateField<'a> {
    pub domain: &'a Domain,
    pub primal: &'a LocalVelocityPrimal<'a, 'a>,
    /// Entries are unique and sorted lexicographically by [x, y, z].
    /// The checker requires all incoming and outgoing cells it visits.
    pub cells: &'a [TransferTraceCell<'a>],
}

/// Outward SI intervals at a path's own first finish or the difference of two finishes.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GateFinishBounds {
    pub time_s: [f64; 2],
    pub y_m: [f64; 2],
    pub effort_m: [f64; 2],
}

/// Class of a finish with respect to an inclusive Y gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GateDecision {
    Hit,
    MissBelow,
    MissAbove,
    Unresolved,
}

/// Geometry and physical-clock guards considered by the transfer checker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransferGuard {
    Wall(Face),
    Solid(Face),
    Finish,
    OpenEnd(Face),
    Deadline,
    Hold,
    FluidFace(Face),
}

impl TransferGuard {
    fn priority(self) -> u8 {
        match self {
            Self::Wall(_) => 0,
            Self::Solid(_) => 1,
            Self::Finish => 2,
            Self::OpenEnd(_) => 3,
            Self::Deadline => 4,
            Self::Hold | Self::FluidFace(_) => 5,
        }
    }
}

/// One eligible event in local elapsed seconds from the panel's incoming state.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TransferWindow {
    pub guard: TransferGuard,
    /// An infinite upper endpoint represents a possible but unproved contact.
    pub duration_s: [f64; 2],
}

impl TransferWindow {
    fn words(self) -> Result<guard::GuardWindow, TransferFailure> {
        let [lower, upper] = self.duration_s;
        if !lower.is_finite() || lower < 0.0 || upper.is_nan() || upper < lower {
            return Err(TransferFailure::ArithmeticRange);
        }
        // Positive binary64 encodings are ordered as unsigned words. Both
        // zero signs must map to the same word for exact terminal ties.
        let bits = |x: f64| if x == 0.0 { 0 } else { x.to_bits() };
        Ok(guard::GuardWindow {
            lower: bits(lower),
            upper: bits(upper),
            priority: self.guard.priority(),
        })
    }
}

/// An accepted continuous arc and the earliest event which bounds it.
#[derive(Clone, Debug, PartialEq)]
pub struct TransferPanel {
    pub cell: [usize; 3],
    pub hold: usize,
    pub start_time_s: [f64; 2],
    pub end_time_s: [f64; 2],
    pub swept_m: [[f64; 2]; 3],
    pub axial_speed_lower_m_s: f64,
    /// Lower bound on the oriented normal speed at an internal crossing.
    pub crossing_speed_lower_m_s: Option<f64>,
    /// The selected event and every remaining possible competitor.
    pub first: TransferWindow,
    pub competitors: Vec<TransferWindow>,
}

/// Geometry, trace and event work for one member of the pair.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TransferWork {
    pub corridor_cells: usize,
    pub trace_cells: usize,
    pub trace_attempts: usize,
    pub canonical_face_rows: usize,
    pub attempted_panels: usize,
    pub accepted_panels: usize,
    pub guard_comparisons: usize,
    pub max_pending_alternatives: usize,
}

/// A checked path to the first finish and its continuous arc coverage.
#[derive(Debug, PartialEq)]
pub struct TransferPath {
    pub finish: GateFinishBounds,
    pub panels: Vec<TransferPanel>,
    pub work: TransferWork,
}

/// Two certified first finishes for different reconstructions of one episode.
#[derive(Debug, PartialEq)]
pub struct FirstGateTransfer {
    coarse: TransferPath,
    fine: TransferPath,
    fine_minus_coarse: GateFinishBounds,
}

impl FirstGateTransfer {
    pub fn coarse(&self) -> &TransferPath {
        &self.coarse
    }

    pub fn fine(&self) -> &TransferPath {
        &self.fine
    }

    pub fn fine_minus_coarse(&self) -> GateFinishBounds {
        self.fine_minus_coarse
    }

    /// Reuses the same trajectory coverage for a new gate. Results are in coarse, fine order.
    pub fn classify(&self, [lower, upper]: [f64; 2]) -> Option<[GateDecision; 2]> {
        Interval::new(lower, upper)?;
        let classify = |[a, b]: [f64; 2]| {
            if lower <= a && b <= upper {
                GateDecision::Hit
            } else if b < lower {
                GateDecision::MissBelow
            } else if a > upper {
                GateDecision::MissAbove
            } else {
                GateDecision::Unresolved
            }
        };
        Some([
            classify(self.coarse.finish.y_m),
            classify(self.fine.finish.y_m),
        ])
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransferSide {
    Coarse,
    Fine,
}

/// A failure to establish the next arc or its continuation.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum TransferFailure {
    UnrepresentableGeometry,
    InvalidStart,
    CorridorOutsideTunnel,
    CorridorInactive {
        cell: [usize; 3],
    },
    PrimalDomainMismatch,
    InvalidTraceInventory,
    MissingTrace {
        cell: [usize; 3],
    },
    LocalVelocity {
        cell: [usize; 3],
        component: VelocityComponent,
        error: LocalVelocityImpedanceError,
    },
    ArithmeticRange,
    PanelLimit,
    AmbiguousGuard {
        first: TransferWindow,
        other: TransferWindow,
    },
    UnprovedGuard {
        window: TransferWindow,
    },
    CompetingTerminal {
        guard: TransferGuard,
    },
    SweptClearance {
        axis: usize,
        swept_m: [f64; 2],
    },
    NonpositiveAxialSpeed {
        lower_m_s: f64,
    },
    UnresolvedContinuation {
        face: Face,
    },
}

/// An unsuccessful transfer establishes no paired first-finish classification.
#[derive(Clone, Debug, PartialEq)]
pub enum FirstGateTransferError {
    InvalidEpisode,
    DifferentTunnels,
    Path {
        side: TransferSide,
        cell: [usize; 3],
        hold: usize,
        reason: TransferFailure,
        work: Box<TransferWork>,
    },
    DifferenceOutOfRange,
}

impl fmt::Display for FirstGateTransferError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "first gate transfer refused ({self:?})")
    }
}

impl std::error::Error for FirstGateTransferError {}

struct EpisodeWords {
    start: [i64; 3],
    corridor: [[i64; 2]; 3],
}

impl FirstGateEpisode<'_> {
    fn validate(self) -> Result<EpisodeWords, FirstGateTransferError> {
        use FirstGateTransferError::InvalidEpisode;
        let word = |coordinate| word(coordinate).map_err(|_| InvalidEpisode);
        if !(self.horizon_s.is_finite() && self.horizon_s > 0.0)
            || !(self.inlet_speed_m_s.is_finite() && self.inlet_speed_m_s > 0.0)
            || self.holds.last().map(|hold| hold.until_s) != Some(self.horizon_s)
        {
            return Err(InvalidEpisode);
        }
        let mut last = 0.0;
        for hold in self.holds {
            if !hold.until_s.is_finite()
                || hold.until_s <= last
                || !hold.lateral_velocity_m_s.is_finite()
            {
                return Err(InvalidEpisode);
            }
            last = hold.until_s;
        }
        let [x, y, z] = self.start_m;
        let start = [word(x)?, word(y)?, word(z)?];
        let finish = word(self.finish_x_m)?;
        let mut corridor = [[0; 2]; 3];
        for (axis, words) in corridor.iter_mut().enumerate() {
            let [lower, upper] = self.corridor_m[axis];
            *words = [word(lower)?, word(upper)?];
            if !(words[0] < start[axis] && start[axis] < words[1]) {
                return Err(InvalidEpisode);
            }
        }
        if !(start[0] < finish && finish < corridor[0][1]) {
            return Err(InvalidEpisode);
        }
        Ok(EpisodeWords { start, corridor })
    }
}

/// Certifies two first finishes using independently checked cell arcs in physical time.
///
/// Geometry uses exact words over [`crate::FIRST_GATE_LENGTH_DENOMINATOR`].
/// Endpoint velocities are checked against each supplying cell and primal.
/// An accepted arc has strictly positive axial speed, strict corridor
/// clearance and a proved first guard. Exact singleton physical-terminal
/// ties use terminal priority. Unresolved guard orders and departures refuse.
/// Each member feeds its own absolute hold offset into the guard checker.
/// The two paths share a limit of 1,024 attempted panels.
pub fn certify_first_gate_transfer(
    episode: FirstGateEpisode<'_>,
    coarse: FirstGateField<'_>,
    fine: FirstGateField<'_>,
) -> Result<FirstGateTransfer, FirstGateTransferError> {
    let words = episode.validate()?;
    let geometry = |side, domain: &Domain| {
        Geometry::new(domain.grid()).map_err(|reason| FirstGateTransferError::Path {
            side,
            cell: [0; 3],
            hold: 0,
            reason,
            work: Box::default(),
        })
    };
    let coarse_geometry = geometry(TransferSide::Coarse, coarse.domain)?;
    let fine_geometry = geometry(TransferSide::Fine, fine.domain)?;
    if coarse_geometry.origin != fine_geometry.origin
        || coarse_geometry.upper != fine_geometry.upper
    {
        return Err(FirstGateTransferError::DifferentTunnels);
    }
    let coarse = path::check_path(
        episode,
        &words,
        coarse,
        coarse_geometry,
        TransferSide::Coarse,
        MAX_PANELS,
    )?;
    let remaining = MAX_PANELS - coarse.work.attempted_panels;
    let fine = path::check_path(
        episode,
        &words,
        fine,
        fine_geometry,
        TransferSide::Fine,
        remaining,
    )?;
    let difference = |[fine_low, fine_high]: [f64; 2], [coarse_low, coarse_high]: [f64; 2]| {
        Interval::new(fine_low, fine_high)
            .and_then(|fine| {
                fine.sub(Interval {
                    lower: coarse_low,
                    upper: coarse_high,
                })
            })
            .ok_or(FirstGateTransferError::DifferenceOutOfRange)
    };
    let time = difference(fine.finish.time_s, coarse.finish.time_s)?;
    let y = difference(fine.finish.y_m, coarse.finish.y_m)?;
    let mut effort = difference(fine.finish.effort_m, coarse.finish.effort_m)?;
    let coarse_hold = coarse.panels.last().unwrap().hold;
    if coarse_hold == fine.panels.last().unwrap().hold {
        // The exact common effort prefix cancels when both finish in one hold.
        let speed = episode.holds[coarse_hold].lateral_velocity_m_s.abs();
        effort = time
            .mul(Interval::point(speed))
            .and_then(|same_hold| effort.clip(same_hold.lower, same_hold.upper))
            .ok_or(FirstGateTransferError::DifferenceOutOfRange)?;
    }
    Ok(FirstGateTransfer {
        coarse,
        fine,
        fine_minus_coarse: GateFinishBounds {
            time_s: time.endpoints(),
            y_m: y.endpoints(),
            effort_m: effort.endpoints(),
        },
    })
}
