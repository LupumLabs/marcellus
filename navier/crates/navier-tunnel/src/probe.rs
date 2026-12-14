mod effort;
mod first_gate;
mod motion;
mod transfer;

#[cfg(test)]
mod tests;

use core::fmt;

use crate::grid::precision::{Compensated, rounding::round_sum};
use crate::{Face, Flow};

use effort::Effort;
pub use first_gate::{
    FIRST_GATE_LENGTH_DENOMINATOR, FirstGateCell, FirstGateCertificate, FirstGateRefusal,
    FirstGateRequest,
};
use motion::{Contact, FinishGate, Position};
pub use transfer::{
    EdgeJunctionCertificate, EdgeJunctionContact, EdgeJunctionError, EdgeJunctionNormal,
    EdgeJunctionSector, FirstGateEpisode, FirstGateField, FirstGateTransfer,
    FirstGateTransferError, GateDecision, GateFinishBounds, TransferFailure, TransferGuard,
    TransferHold, TransferPanel, TransferPath, TransferSide, TransferTraceCell, TransferWindow,
    TransferWork, certify_edge_junction, certify_first_gate_transfer,
};

const MAX_TICKS: u64 = 1 << f64::MANTISSA_DIGITS;

/// Physical setup and action timing for an ideal kinematic probe.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ProbeConfig {
    /// Initial position. It must be strictly inside an active fluid voxel so
    /// the initial tangential velocity has a unique trace.
    pub start_m: [f64; 3],
    /// Downstream finish plane, beyond the start and at or before the outlet.
    /// Using [`crate::Grid::upper_m`] for X selects the nominal outlet plane.
    pub finish_x_m: f64,
    /// Center of the finish gate. The gate spans all fluid heights in Z.
    pub target_y_m: f64,
    /// The gate includes both Y endpoints and must fit between the Y walls.
    pub gate_half_width_m: f64,
    /// Symmetric limit on the commanded Y velocity, in metres per second.
    pub max_lateral_velocity_m_s: f64,
    /// Time between control decisions, in seconds.
    pub tick_s: f64,
    /// Episode deadline, in seconds. It can cut the last tick short.
    pub horizon_s: f64,
}

/// The physical event that ended the episode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbeTerminal {
    /// Reached the finish plane. The gate includes its endpoints at the
    /// precision of the reported target error.
    Finished { gate_hit: bool },
    /// Touched an exterior side wall.
    Wall { face: Face },
    /// Touched a solid voxel, including at an edge or corner.
    Solid { cell: [usize; 3] },
    /// Reached an open end of the tunnel without finishing.
    Exited { face: Face },
    /// Reached the horizon without a physical terminal event.
    TimedOut,
}

/// Terminal result and undiscounted episode return.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ProbeOutcome {
    pub terminal: ProbeTerminal,
    /// Absolute Y distance from the gate center at termination, in metres.
    /// This rounded distance is compared inclusively to the gate half-width.
    pub target_error_m: f64,
    /// A gate hit earns `1 + (gate_accuracy + effort_economy) / 2`.
    /// Gate accuracy falls linearly from 1 at the center to 0 at the gate
    /// edge. Effort economy falls linearly from 1 at zero effort to 0 at
    /// `max_lateral_velocity_m_s * horizon_s`. A gate miss earns half of one
    /// minus the target error divided by tunnel width. Other outcomes earn 0.
    pub score: f64,
}

/// Full probe state at a control decision or terminal event.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ProbeObservation {
    /// Position rounded to world coordinates. `cell` and `outcome` retain
    /// their meaning even when an interior position rounds onto a face.
    pub position_m: [f64; 3],
    /// Ambient interpolated velocity from `cell`, in metres per second.
    pub ambient_velocity_m_s: [f64; 3],
    /// Active fluid voxel supplying the one-sided ambient trace at a face.
    /// At a physical terminal event this is the voxel approached from.
    pub cell: [usize; 3],
    /// Elapsed time rounded to binary64 after applying the hold.
    pub elapsed_s: f64,
    /// Rounded time integral of the absolute commanded Y velocity, in metres.
    pub effort_m: f64,
    pub outcome: Option<ProbeOutcome>,
}

/// A rejected setup or step. Step errors leave the observation unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbeError {
    InvalidStart,
    InvalidFinishPlane,
    InvalidGate,
    InvalidActionLimit,
    InvalidTiming,
    UnrepresentableEffort,
    InvalidAction,
    EpisodeTerminated,
    FaceEventLimit,
    AmbiguousContinuation { cell: [usize; 3] },
    UnrepresentableMotion { cell: [usize; 3] },
}

impl fmt::Display for ProbeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidStart => write!(f, "the start must be strictly inside an active voxel"),
            Self::InvalidFinishPlane => write!(
                f,
                "the finish must be downstream of the start and at or before the outlet"
            ),
            Self::InvalidGate => write!(f, "the nonempty finish gate must fit between the Y walls"),
            Self::InvalidActionLimit => {
                write!(f, "the lateral velocity limit must be finite and positive")
            }
            Self::InvalidTiming => write!(f, "the tick and horizon must be finite and positive"),
            Self::UnrepresentableEffort => write!(
                f,
                "the maximum effort must be finite and positive in metres"
            ),
            Self::InvalidAction => write!(
                f,
                "the command is nonfinite or exceeds the lateral velocity limit"
            ),
            Self::EpisodeTerminated => {
                write!(f, "reset the probe before stepping a terminated episode")
            }
            Self::FaceEventLimit => write!(
                f,
                "the step exceeds the limit of {} voxel transitions",
                motion::MAX_FACE_EVENTS
            ),
            Self::AmbiguousContinuation { cell } => write!(
                f,
                "the velocity traces do not select a unique continuation from {cell:?}"
            ),
            Self::UnrepresentableMotion { cell } => write!(
                f,
                "the motion from {cell:?} cannot be resolved at f64 precision"
            ),
        }
    }
}

impl std::error::Error for ProbeError {}

/// A finite-horizon point probe moving in a fixed three-dimensional tunnel flow.
///
/// Its velocity is the interpolated ambient velocity plus the commanded Y
/// velocity. Commands stay constant between decisions. Integration uses
/// the grid's nominal cell spacing with offsets relative to its origin. It
/// solves the affine field in each voxel and checks face contacts before
/// advancing into the next voxel. A wall or obstacle touch wins a tie with
/// the finish, and a physical terminal event wins a tie with the horizon.
/// In-cell event times up to four binary64 values apart can tie. The horizon
/// tie window uses the episode clock and the voxel reached by the horizon.
/// At an ordinary decision, only events reached during the hold are eligible.
/// A nonterminal crossing leaves any unused hold in the outgoing voxel.
/// Distinct internal crossings are processed in their certified order.
/// A grouped internal crossing requires proof of a common arrival.
/// A step can be refused if geometry or progress cannot be resolved at that
/// precision or if an edge has no unique outgoing velocity trace.
#[derive(Debug)]
pub struct Probe<'flow> {
    flow: &'flow Flow,
    config: ProbeConfig,
    initial: ProbeObservation,
    initial_position: Position,
    observation: ProbeObservation,
    position: Position,
    ticks: u64,
    effort: Effort,
    finish_x_offset_m: Compensated,
    target_y_offset_m: Compensated,
    tunnel_width_m: f64,
}

impl<'flow> Probe<'flow> {
    pub fn new(flow: &'flow Flow, config: ProbeConfig) -> Result<Self, ProbeError> {
        let grid = flow.grid();
        let position = Position::start(flow, config.start_m)?;
        let ambient_velocity_m_s = position.ambient_velocity_m_s(flow)?;
        let upper_x_m = grid.upper_m()[0];
        let outlet_x_offset_m = grid.plane_offset_m(grid.dimensions()[0]);
        if !config.finish_x_m.is_finite() || config.finish_x_m > upper_x_m {
            return Err(ProbeError::InvalidFinishPlane);
        }
        let finish_x_offset_m = if config.finish_x_m == upper_x_m {
            outlet_x_offset_m
        } else {
            grid.offset_m(0, config.finish_x_m)
        };
        if finish_x_offset_m <= position.x_offset_m() || finish_x_offset_m > outlet_x_offset_m {
            return Err(ProbeError::InvalidFinishPlane);
        }
        if !finite_positive(config.gate_half_width_m) || !config.target_y_m.is_finite() {
            return Err(ProbeError::InvalidGate);
        }
        let tunnel_width_m = grid.plane_offset_m(grid.dimensions()[1]);
        let target_y_offset_m = grid.offset_m(1, config.target_y_m);
        let gate_width_m = Compensated::from_f64(config.gate_half_width_m);
        if gate_width_m > target_y_offset_m
            || gate_width_m > tunnel_width_m.minus(target_y_offset_m)
        {
            return Err(ProbeError::InvalidGate);
        }
        if !finite_positive(config.max_lateral_velocity_m_s) {
            return Err(ProbeError::InvalidActionLimit);
        }
        if !finite_positive(config.tick_s) || !finite_positive(config.horizon_s) {
            return Err(ProbeError::InvalidTiming);
        }
        let effort = Effort::new(config.max_lateral_velocity_m_s, config.horizon_s)
            .ok_or(ProbeError::UnrepresentableEffort)?;
        let initial = ProbeObservation {
            position_m: config.start_m,
            ambient_velocity_m_s,
            cell: position.cell,
            elapsed_s: 0.0,
            effort_m: 0.0,
            outcome: None,
        };
        Ok(Self {
            flow,
            config,
            initial,
            initial_position: position,
            observation: initial,
            position,
            ticks: 0,
            effort,
            finish_x_offset_m,
            target_y_offset_m,
            tunnel_width_m: tunnel_width_m.rounded(),
        })
    }

    /// The immutable ambient field and geometry used by this episode.
    pub fn flow(&self) -> &'flow Flow {
        self.flow
    }

    pub fn config(&self) -> ProbeConfig {
        self.config
    }

    pub fn observe(&self) -> ProbeObservation {
        self.observation
    }

    /// Restores the same position, clock, and effort as construction.
    pub fn reset(&mut self) -> ProbeObservation {
        self.ticks = 0;
        self.effort.reset();
        self.observation = self.initial;
        self.position = self.initial_position;
        self.observation
    }

    /// Applies one signed lateral velocity command, in metres per second.
    /// Commands outside the configured range are errors. A terminal event
    /// shortens the hold and requires a reset before the next command.
    pub fn step(&mut self, lateral_velocity_m_s: f64) -> Result<ProbeObservation, ProbeError> {
        let previous = self.observation;
        if previous.outcome.is_some() {
            return Err(ProbeError::EpisodeTerminated);
        }
        if !self.accepts_command(lateral_velocity_m_s) {
            return Err(ProbeError::InvalidAction);
        }

        let ticks = self.ticks + 1;
        let clock_error = ProbeError::UnrepresentableMotion {
            cell: previous.cell,
        };
        if ticks > MAX_TICKS {
            return Err(clock_error);
        }
        // An exactly represented integer times the configured tick has an
        // exact two-word product: its low bit is on the binary64 lattice.
        // An overflowing product is beyond any finite horizon.
        let start_s = Compensated::product(self.ticks as f64, self.config.tick_s);
        let decision_s = Compensated::product(ticks as f64, self.config.tick_s);
        let horizon_s = Compensated::from_f64(self.config.horizon_s);
        let ends_at_horizon = decision_s >= horizon_s;
        let (deadline_s, hold_s) = if ends_at_horizon {
            // After the first decision, the horizon is at most one tick
            // away. Its difference from the high clock word is exact by
            // Sterbenz's lemma. The first hold starts at zero.
            let remaining = Compensated::sum(horizon_s.rounded(), -start_s.rounded());
            if remaining.residual() != 0.0 {
                return Err(clock_error);
            }
            (
                horizon_s,
                Compensated::sum(remaining.rounded(), -start_s.residual()),
            )
        } else {
            (decision_s, Compensated::from_f64(self.config.tick_s))
        };
        if hold_s <= Compensated::ZERO {
            return Err(clock_error);
        }
        let advance = motion::advance(
            self.flow,
            self.position,
            lateral_velocity_m_s,
            FinishGate {
                x_offset_m: self.finish_x_offset_m,
                target_y_offset_m: self.target_y_offset_m,
                half_width_m: self.config.gate_half_width_m,
            },
            hold_s,
            start_s,
            ends_at_horizon.then_some(self.config.horizon_s),
        )?;
        if advance.contact.is_none() && !ends_at_horizon {
            advance.position.verify_continuation()?;
        }
        let projected = advance.projected_terminal.as_ref();
        let elapsed_s = if let Some(projected) = projected {
            projected.elapsed_s
        } else if advance.duration_s == hold_s && advance.lifted_s == Compensated::ZERO {
            deadline_s.rounded()
        } else {
            rounded_elapsed_s(start_s, advance.duration_s, advance.lifted_s)
        };
        if !elapsed_s.is_finite()
            || advance.has_positive_duration && elapsed_s <= previous.elapsed_s
        {
            return Err(clock_error);
        }
        let ambient_velocity_m_s = advance.position.ambient_velocity_m_s(self.flow)?;
        let target_error_m = if let Some(projected) = projected {
            self.effort
                .record_projected_terminal(lateral_velocity_m_s, projected.flight)
                .ok_or(clock_error)?;
            projected.target_error_m
        } else {
            self.effort
                .record(lateral_velocity_m_s, advance.duration_s, advance.lifted_s);
            advance.position.target_error_m(self.target_y_offset_m)
        };
        let terminal = match advance.contact {
            Some(Contact::Finish) => Some(ProbeTerminal::Finished {
                gate_hit: target_error_m <= self.config.gate_half_width_m,
            }),
            Some(Contact::Wall(face)) => Some(ProbeTerminal::Wall { face }),
            Some(Contact::Solid(cell)) => Some(ProbeTerminal::Solid { cell }),
            Some(Contact::Exit(face)) => Some(ProbeTerminal::Exited { face }),
            None if ends_at_horizon => Some(ProbeTerminal::TimedOut),
            None => None,
        };
        let outcome = terminal.map(|terminal| ProbeOutcome {
            terminal,
            target_error_m,
            score: match terminal {
                ProbeTerminal::Finished { gate_hit: true } => {
                    let accuracy = 1.0 - target_error_m / self.config.gate_half_width_m;
                    let economy = 1.0 - self.effort.fraction();
                    1.0 + 0.5 * (accuracy + economy)
                }
                ProbeTerminal::Finished { gate_hit: false } => {
                    0.5 * (1.0 - target_error_m / self.tunnel_width_m)
                }
                _ => 0.0,
            },
        });
        let observation = ProbeObservation {
            position_m: projected.map_or_else(
                || advance.position.point_m(self.flow.grid()),
                |projected| projected.point_m,
            ),
            ambient_velocity_m_s,
            cell: advance.position.cell,
            elapsed_s,
            effort_m: self.effort.metres(),
            outcome,
        };
        self.observation = observation;
        self.position = advance.position;
        self.ticks = ticks;
        Ok(observation)
    }

    fn accepts_command(&self, lateral_velocity_m_s: f64) -> bool {
        lateral_velocity_m_s.is_finite()
            && lateral_velocity_m_s.abs() <= self.config.max_lateral_velocity_m_s
    }
}

fn rounded_elapsed_s(
    previous_s: Compensated,
    duration_s: Compensated,
    lifted_s: Compensated,
) -> f64 {
    round_sum(
        [
            previous_s.rounded(),
            previous_s.residual(),
            duration_s.rounded(),
            duration_s.residual(),
        ],
        [lifted_s.rounded(), lifted_s.residual()],
    )
}

fn finite_positive(value: f64) -> bool {
    value.is_finite() && value > 0.0
}
