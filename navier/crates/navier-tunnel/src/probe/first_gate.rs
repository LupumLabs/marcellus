use core::fmt;

use super::{Probe, ProbeError, ProbeObservation, ProbeTerminal};
use crate::{
    AxisBounds, Domain, FirstEventInput, FirstEventRefusal, FirstFinishClass, Grid,
    LOCAL_VELOCITY_SCALE, LocalVelocityBounds, LocalVelocityImpedance, LocalVelocityImpedanceError,
    LocalVelocityPrimal, LocalVelocityTrace, VelocityComponent, check_first_event,
};

/// Length words count `1 / 2^24` metre. Velocity words use the same unit per second.
pub const FIRST_GATE_LENGTH_DENOMINATOR: i64 = 1 << 24;

const COMPONENTS: [VelocityComponent; 3] = [
    VelocityComponent::X,
    VelocityComponent::Y,
    VelocityComponent::Z,
];

/// Local velocity witnesses for one voxel of the corridor.
#[derive(Clone, Copy, Debug)]
pub struct FirstGateCell<'a> {
    /// Radii over [`LOCAL_VELOCITY_SCALE`] for X, Y and Z, checked at both faces.
    pub radii: [u32; 3],
    /// Prepared impedances in the same order. `None` uses the direct bound.
    pub impedances: [Option<&'a LocalVelocityImpedance<'a>>; 3],
}

/// Evidence for a single held command from the initial probe state.
#[derive(Clone, Copy, Debug)]
pub struct FirstGateRequest<'a> {
    /// A prepared primal for this probe's domain. It can be reused for other gates.
    pub primal: &'a LocalVelocityPrimal<'a, 'a>,
    /// Consecutive X voxels starting at the initial voxel. Y and Z stay in that row.
    pub cells: &'a [FirstGateCell<'a>],
    /// A certificate tick lasts `1 / time_denominator` second.
    /// The configured horizon must be an exact positive `u32` number of these ticks.
    pub time_denominator: u32,
    /// The first finish must occur at or after this positive tick.
    pub earliest_tick: u32,
    /// The finish must occur by this tick, within the first hold and before the horizon.
    pub latest_tick: u32,
}

/// A checked first finish for the exact discrete flow and the matching native replay.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FirstGateCertificate {
    class: FirstFinishClass,
    bounds: FirstEventInput,
    native_observation: ProbeObservation,
}

impl FirstGateCertificate {
    pub fn class(&self) -> FirstFinishClass {
        self.class
    }

    /// The exact discrete checker input. Length and velocity words use
    /// [`FIRST_GATE_LENGTH_DENOMINATOR`], and the time unit is one second.
    pub fn bounds(&self) -> FirstEventInput {
        self.bounds
    }

    /// The observed terminal state from a binary64 replay of the same held command.
    pub fn native_observation(&self) -> ProbeObservation {
        self.native_observation
    }
}

/// A refusal leaves the exact first-gate classification unestablished by this call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FirstGateRefusal {
    NotAtEpisodeStart,
    InvalidAction,
    InvalidCorridor,
    InactiveCell {
        cell: [usize; 3],
    },
    UnrepresentableWords,
    UnrepresentableHorizon,
    BeyondFirstHold,
    PrimalDomainMismatch,
    LocalVelocity {
        cell: [usize; 3],
        component: VelocityComponent,
        error: LocalVelocityImpedanceError,
    },
    FirstEvent(FirstEventRefusal),
    Replay(ProbeError),
    ReplayTerminal {
        expected: FirstFinishClass,
        terminal: Option<ProbeTerminal>,
    },
    ReplayTimeOutsideBracket,
}

impl fmt::Display for FirstGateRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotAtEpisodeStart => f.write_str("the probe must be in its initial state"),
            Self::InvalidAction => ProbeError::InvalidAction.fmt(f),
            Self::InvalidCorridor => f.write_str("the active row must span an interior finish"),
            Self::InactiveCell { cell } => write!(f, "corridor voxel {cell:?} is inactive"),
            Self::UnrepresentableWords => {
                f.write_str("the geometry or velocity does not fit the certificate word format")
            }
            Self::UnrepresentableHorizon => {
                f.write_str("the horizon needs an exact positive tick on the certificate clock")
            }
            Self::BeyondFirstHold => f.write_str("the certificate bracket exceeds the first hold"),
            Self::PrimalDomainMismatch => {
                f.write_str("the primal was prepared for a different domain")
            }
            Self::LocalVelocity {
                cell,
                component,
                error,
            } => {
                write!(
                    f,
                    "checking {component:?} velocity in {cell:?} failed: {error}"
                )
            }
            Self::FirstEvent(error) => write!(f, "first-event check refused: {error:?}"),
            Self::Replay(error) => write!(f, "native replay failed: {error}"),
            Self::ReplayTerminal { expected, terminal } => {
                write!(
                    f,
                    "native replay ended with {terminal:?}, expected {expected:?}"
                )
            }
            Self::ReplayTimeOutsideBracket => {
                f.write_str("the native finish time lies outside the certificate bracket")
            }
        }
    }
}

impl std::error::Error for FirstGateRefusal {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::LocalVelocity { error, .. } => Some(error),
            Self::Replay(error) => Some(error),
            _ => None,
        }
    }
}

impl Probe<'_> {
    /// Certifies a first gate hit or miss for the exact discrete field, then
    /// checks the class and published finish time on a fresh native replay.
    ///
    /// Starts, grid origins and cell size, interior finish, gate centre and
    /// half width, inlet speed, and command must be exact signed length or
    /// velocity words over [`FIRST_GATE_LENGTH_DENOMINATOR`]. The corridor
    /// consists of an active row with strictly positive X motion and strict
    /// clearance from its sides. Within each voxel the field is affine. At a
    /// shared X face the probe crosses transversely into the next named trace.
    /// The command applies through the bracket even if a finish stops it early.
    /// The original probe stays at its initial state.
    pub fn certify_first_gate(
        &self,
        lateral_velocity_m_s: f64,
        request: FirstGateRequest<'_>,
    ) -> Result<FirstGateCertificate, FirstGateRefusal> {
        if self.ticks != 0 {
            return Err(FirstGateRefusal::NotAtEpisodeStart);
        }
        if !self.accepts_command(lateral_velocity_m_s) {
            return Err(FirstGateRefusal::InvalidAction);
        }
        let domain = self.flow.domain();
        if !request.primal.matches_domain(domain) {
            return Err(FirstGateRefusal::PrimalDomainMismatch);
        }

        let horizon_tick = checked_horizon(self, request)?;
        let command = length_word(lateral_velocity_m_s)?;
        let inlet = length_word(self.flow.inlet_speed_m_s)?;
        let grid = self.flow.grid();
        let first = self.initial.cell;
        if request.cells.is_empty() || request.cells.len() > grid.dimensions()[0] - first[0] {
            return Err(FirstGateRefusal::InvalidCorridor);
        }
        let limit = [first[0] + request.cells.len(), first[1] + 1, first[2] + 1];
        let mut axes = corridor_axes(grid, self.config.start_m, first, limit)?;
        let finish = length_word(self.config.finish_x_m)?;
        if self.config.finish_x_m == grid.upper_m()[0]
            || finish <= axes[0].start
            || finish >= axes[0].corridor_upper
        {
            return Err(FirstGateRefusal::InvalidCorridor);
        }
        let target = length_word(self.config.target_y_m)?;
        let half_width = length_word(self.config.gate_half_width_m)?;
        let gate_lower = target
            .checked_sub(half_width)
            .ok_or(FirstGateRefusal::UnrepresentableWords)?;
        let gate_upper = target
            .checked_add(half_width)
            .ok_or(FirstGateRefusal::UnrepresentableWords)?;

        let hull = endpoint_hull(domain, first, request)?;
        for (axis, bounds) in axes.iter_mut().enumerate() {
            let command = if axis == 1 { command } else { 0 };
            [bounds.velocity_lower, bounds.velocity_upper] =
                total_velocity_words(hull[axis], inlet, command)?;
        }
        let [x, y, z] = axes;
        let bounds = FirstEventInput {
            x,
            y,
            z,
            finish,
            gate_lower,
            gate_upper,
            time_denominator: i64::from(request.time_denominator),
            earliest_tick: i64::from(request.earliest_tick),
            latest_tick: i64::from(request.latest_tick),
            horizon_tick: i64::from(horizon_tick),
        };
        let class = check_first_event(bounds).map_err(FirstGateRefusal::FirstEvent)?;
        let native_observation = self.check_replay(lateral_velocity_m_s, request, class)?;
        Ok(FirstGateCertificate {
            class,
            bounds,
            native_observation,
        })
    }

    fn check_replay(
        &self,
        lateral_velocity_m_s: f64,
        request: FirstGateRequest<'_>,
        class: FirstFinishClass,
    ) -> Result<ProbeObservation, FirstGateRefusal> {
        let observation = Probe::new(self.flow, self.config)
            .and_then(|mut probe| probe.step(lateral_velocity_m_s))
            .map_err(FirstGateRefusal::Replay)?;
        let terminal = observation.outcome.map(|outcome| outcome.terminal);
        if terminal
            != Some(ProbeTerminal::Finished {
                gate_hit: class == FirstFinishClass::GateHit,
            })
        {
            return Err(FirstGateRefusal::ReplayTerminal {
                expected: class,
                terminal,
            });
        }
        let denominator = request.time_denominator;
        if tick_offset(observation.elapsed_s, denominator, request.earliest_tick) < 0.0
            || tick_offset(observation.elapsed_s, denominator, request.latest_tick) > 0.0
        {
            return Err(FirstGateRefusal::ReplayTimeOutsideBracket);
        }
        Ok(observation)
    }
}

fn checked_horizon(
    probe: &Probe<'_>,
    request: FirstGateRequest<'_>,
) -> Result<u32, FirstGateRefusal> {
    let denominator = request.time_denominator;
    if denominator == 0 {
        return Err(FirstGateRefusal::FirstEvent(
            FirstEventRefusal::NonpositiveTimeDenominator,
        ));
    }
    let seconds = probe.config.horizon_s;
    let scaled = seconds * f64::from(denominator);
    if !(1.0..=f64::from(u32::MAX)).contains(&scaled) || scaled.fract() != 0.0 {
        return Err(FirstGateRefusal::UnrepresentableHorizon);
    }
    let horizon = scaled as u32;
    if tick_offset(seconds, denominator, horizon) != 0.0 {
        return Err(FirstGateRefusal::UnrepresentableHorizon);
    }
    if request.earliest_tick == 0
        || request.earliest_tick > request.latest_tick
        || request.latest_tick >= horizon
    {
        return Err(FirstGateRefusal::FirstEvent(
            FirstEventRefusal::InvalidTimeWindow,
        ));
    }
    if tick_offset(probe.config.tick_s, denominator, request.latest_tick) < 0.0 {
        return Err(FirstGateRefusal::BeyondFirstHold);
    }
    Ok(horizon)
}

fn tick_offset(seconds: f64, denominator: u32, tick: u32) -> f64 {
    // A positive scaled time near a positive integer tick has at most 85
    // significant bits, so a nonzero fused difference cannot underflow.
    seconds.mul_add(f64::from(denominator), -f64::from(tick))
}

pub(super) fn length_word(value: f64) -> Result<i64, FirstGateRefusal> {
    // Scaling by a power of two preserves the exact value whenever it fits.
    let word = value * FIRST_GATE_LENGTH_DENOMINATOR as f64;
    let min = i64::MIN as f64;
    if !(min..-min).contains(&word) || word.fract() != 0.0 {
        return Err(FirstGateRefusal::UnrepresentableWords);
    }
    Ok(word as i64)
}

fn corridor_axes(
    grid: Grid,
    start: [f64; 3],
    first: [usize; 3],
    limit: [usize; 3],
) -> Result<[AxisBounds; 3], FirstGateRefusal> {
    let size = length_word(grid.cell_size_m())?;
    let origin = grid.origin_m();
    let mut axes = [AxisBounds {
        start: 0,
        corridor_lower: 0,
        corridor_upper: 0,
        velocity_lower: 0,
        velocity_upper: 0,
    }; 3];
    for (axis, bounds) in axes.iter_mut().enumerate() {
        let origin = i128::from(length_word(origin[axis])?);
        let plane = |index| {
            i64::try_from(origin + i128::from(size) * index as i128)
                .map_err(|_| FirstGateRefusal::UnrepresentableWords)
        };
        bounds.start = length_word(start[axis])?;
        bounds.corridor_lower = plane(first[axis])?;
        bounds.corridor_upper = plane(limit[axis])?;
        if bounds.start <= bounds.corridor_lower || bounds.start >= plane(first[axis] + 1)? {
            return Err(FirstGateRefusal::InvalidCorridor);
        }
    }
    Ok(axes)
}

fn endpoint_hull(
    domain: &Domain,
    [x, y, z]: [usize; 3],
    request: FirstGateRequest<'_>,
) -> Result<[[i128; 2]; 3], FirstGateRefusal> {
    let primal = request.primal;
    let mut hull = [[i128::MAX, i128::MIN]; 3];
    for (offset, evidence) in request.cells.iter().enumerate() {
        let cell = [x + offset, y, z];
        if !domain.is_fluid(cell) {
            return Err(FirstGateRefusal::InactiveCell { cell });
        }
        for (axis, component) in COMPONENTS.into_iter().enumerate() {
            let radius = evidence.radii[axis];
            // Each named Cartesian component interpolates just its own two
            // faces. Include both traces of every internal corridor face.
            for fraction in [0, LOCAL_VELOCITY_SCALE] {
                let mut fractions = [LOCAL_VELOCITY_SCALE / 2; 3];
                fractions[axis] = fraction;
                let trace = LocalVelocityTrace { cell, fractions };
                let result = if let Some(impedance) = evidence.impedances[axis] {
                    primal.certify_with_impedance(trace, component, radius, impedance)
                } else {
                    primal.certify(trace, component, radius).map_err(Into::into)
                };
                let [lower, upper] = result
                    .map_err(|error| FirstGateRefusal::LocalVelocity {
                        cell,
                        component,
                        error,
                    })?
                    .numerators();
                hull[axis][0] = hull[axis][0].min(lower);
                hull[axis][1] = hull[axis][1].max(upper);
            }
        }
    }
    Ok(hull)
}

fn total_velocity_words(
    [lower, upper]: [i128; 2],
    inlet: i64,
    command: i64,
) -> Result<[i64; 2], FirstGateRefusal> {
    let denominator = LocalVelocityBounds::DENOMINATOR;
    let command = i128::from(command) * denominator;
    let scaled = |endpoint: i128| {
        endpoint
            .checked_mul(i128::from(inlet))
            .and_then(|ambient| ambient.checked_add(command))
            .ok_or(FirstGateRefusal::UnrepresentableWords)
    };
    let lower = scaled(lower)?.div_euclid(denominator);
    let upper = scaled(upper)?;
    let upper = upper.div_euclid(denominator) + i128::from(upper.rem_euclid(denominator) != 0);
    Ok([
        i64::try_from(lower).map_err(|_| FirstGateRefusal::UnrepresentableWords)?,
        i64::try_from(upper).map_err(|_| FirstGateRefusal::UnrepresentableWords)?,
    ])
}
