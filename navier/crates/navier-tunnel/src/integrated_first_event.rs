use crate::first_event::{FirstEventRefusal, FirstFinishClass};

/// One axis of the nominal motion, open corridor, and displacement bound.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegratedAxisBounds {
    pub start: i64,
    pub corridor_lower: i64,
    pub corridor_upper: i64,
    /// The slope of the nominal path, including any held command on this axis.
    pub velocity: i64,
    /// A bound on integrated absolute velocity error, in length units.
    pub radius: u64,
}

/// Fixed-point operands for a conditional first-finish certificate.
///
/// Positions and radii share a positive length unit. Velocities use it per time
/// unit. Each tick lasts `1 / time_denominator` time units. The finish is on X.
/// The closed Y gate requires `gate_lower <= gate_upper`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegratedFirstEventInput {
    pub x: IntegratedAxisBounds,
    pub y: IntegratedAxisBounds,
    pub z: IntegratedAxisBounds,
    pub finish: i64,
    pub gate_lower: i64,
    pub gate_upper: i64,
    pub time_denominator: u32,
    pub earliest_tick: u32,
    pub latest_tick: u32,
    pub horizon_tick: u32,
}

/// Certify first finish-plane contact, including tangency on a path that may reverse.
/// Require a nonzero `time_denominator` and `earliest_tick <= latest_tick <= horizon_tick`.
/// The whole nominal X tube from zero through `earliest_tick` must be strictly
/// below `finish`. The lower X bound at `latest_tick` must reach or exceed `finish`.
/// Starting above the plane fails this bracket with `UnbracketedFinish`. The swept
/// tube must stay strictly in the open corridor through `latest_tick`. A hit requires
/// the full bracket Y interval in the closed gate. A miss requires it strictly to one side.
/// Horizon contact has priority over timeout. A refusal leaves the physical outcome undecided.
///
/// Supply a continuous path from `start` and an open, active-fluid corridor
/// inside the tunnel clear of solid. Total velocity along the actual path
/// integrates to displacement on covered prefixes before stopping. Give the
/// path through `latest_tick` or until the horizon or a physical event. Each axis cap
/// must be integrable on `[0, latest_tick / time_denominator]` and nonnegative almost
/// everywhere there, including outside the corridor or after stopping. Its integral
/// there must be at most the radius. The cap bounds absolute error from nominal velocity
/// almost everywhere in time on the running trace inside the corridor during that interval.
pub fn check_integrated_first_event(
    input: IntegratedFirstEventInput,
) -> Result<FirstFinishClass, FirstEventRefusal> {
    if input.time_denominator == 0 {
        return Err(FirstEventRefusal::NonpositiveTimeDenominator);
    }
    if input.earliest_tick > input.latest_tick || input.latest_tick > input.horizon_tick {
        return Err(FirstEventRefusal::InvalidTimeWindow);
    }
    if !finish_bracketed(input) {
        return Err(FirstEventRefusal::UnbracketedFinish);
    }
    if !inside_axis(input.x, input.latest_tick, input.time_denominator)
        || !inside_axis(input.y, input.latest_tick, input.time_denominator)
        || !inside_axis(input.z, input.latest_tick, input.time_denominator)
    {
        return Err(FirstEventRefusal::UncertifiedCorridor);
    }
    classify_gate(input)
}

fn scale(word: i64, multiplier: u32) -> i128 {
    (word as i128) * (multiplier as i128)
}

fn axis_interval(
    axis: IntegratedAxisBounds,
    first: u32,
    last: u32,
    denominator: u32,
) -> (i128, i128) {
    // Signed products have magnitude below 2^95, and the radius product is
    // below 2^96. Each partial sum and each endpoint has magnitude below 2^97.
    let start = scale(axis.start, denominator);
    let radius = (axis.radius as i128) * (denominator as i128);
    let first = scale(axis.velocity, first);
    let last = scale(axis.velocity, last);
    let (low, high) = if first <= last {
        (first, last)
    } else {
        (last, first)
    };
    (start + low - radius, start + high + radius)
}

fn finish_bracketed(input: IntegratedFirstEventInput) -> bool {
    let denominator = input.time_denominator;
    let finish = scale(input.finish, denominator);
    let (_, early_upper) = axis_interval(input.x, 0, input.earliest_tick, denominator);
    let (latest_lower, _) =
        axis_interval(input.x, input.latest_tick, input.latest_tick, denominator);
    early_upper < finish && finish <= latest_lower
}

fn inside_axis(axis: IntegratedAxisBounds, latest: u32, denominator: u32) -> bool {
    let (low, high) = axis_interval(axis, 0, latest, denominator);
    scale(axis.corridor_lower, denominator) < low && high < scale(axis.corridor_upper, denominator)
}

fn classify_gate(input: IntegratedFirstEventInput) -> Result<FirstFinishClass, FirstEventRefusal> {
    if input.gate_lower > input.gate_upper {
        return Err(FirstEventRefusal::InvalidGateBounds);
    }
    let denominator = input.time_denominator;
    let gate_lower = scale(input.gate_lower, denominator);
    let gate_upper = scale(input.gate_upper, denominator);
    let (low, high) = axis_interval(input.y, input.earliest_tick, input.latest_tick, denominator);
    if gate_lower <= low && high <= gate_upper {
        Ok(FirstFinishClass::GateHit)
    } else if high < gate_lower || gate_upper < low {
        Ok(FirstFinishClass::GateMiss)
    } else {
        Err(FirstEventRefusal::UncertifiedGate)
    }
}
