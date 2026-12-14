/// One component of the initial position, open corridor, and total velocity enclosure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AxisBounds {
    pub start: i64,
    pub corridor_lower: i64,
    pub corridor_upper: i64,
    pub velocity_lower: i64,
    pub velocity_upper: i64,
}

/// Integer operands for a conditional first-finish certificate.
///
/// Use one positive length unit for all positions and one positive time unit.
/// Velocity words count length units per time unit. A tick represents
/// `1 / time_denominator` time units. `finish` is the finish plane's X
/// coordinate. `gate_lower` and `gate_upper` bound Y at the crossing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FirstEventInput {
    pub x: AxisBounds,
    pub y: AxisBounds,
    pub z: AxisBounds,
    pub finish: i64,
    pub gate_lower: i64,
    pub gate_upper: i64,
    pub time_denominator: i64,
    pub earliest_tick: i64,
    pub latest_tick: i64,
    pub horizon_tick: i64,
}

/// The common classification at the first finish-plane contact.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FirstFinishClass {
    GateHit,
    GateMiss,
}

/// The condition that prevented an arithmetic certificate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FirstEventRefusal {
    NonpositiveTimeDenominator,
    InvalidTimeWindow,
    InvalidForwardVelocity,
    InvalidVelocityBounds,
    UnbracketedFinish,
    UncertifiedCorridor,
    InvalidGateBounds,
    UncertifiedGate,
}

/// Check the crossing bracket, open-corridor exclusion, and inclusive gate.
/// A refusal leaves the corresponding certificate condition unproved.
///
/// Supply an active-fluid corridor strictly inside the tunnel, clear of solid contact.
/// For each admissible trajectory, at almost every time in `[0, end time)` through
/// the latest time while inside the corridor, bound the total velocity used in the
/// displacement integral, including the held command and any selected shared-face trace.
///
/// Each trajectory is continuous from the supplied start at time zero through
/// its nonnegative end time. Before that end time, total velocity is integrable
/// on each subinterval and its componentwise integral gives displacement.
/// If it ends before the horizon, the last available point must lie on the finish
/// plane, a tunnel wall, an open end, or in the closure of the occupied solid.
pub fn check_first_event(input: FirstEventInput) -> Result<FirstFinishClass, FirstEventRefusal> {
    if input.time_denominator <= 0 {
        return Err(FirstEventRefusal::NonpositiveTimeDenominator);
    }
    if input.earliest_tick <= 0
        || input.earliest_tick > input.latest_tick
        || input.latest_tick >= input.horizon_tick
    {
        return Err(FirstEventRefusal::InvalidTimeWindow);
    }
    if input.x.velocity_lower <= 0 {
        return Err(FirstEventRefusal::InvalidForwardVelocity);
    }
    if input.x.velocity_lower > input.x.velocity_upper
        || input.y.velocity_lower > input.y.velocity_upper
        || input.z.velocity_lower > input.z.velocity_upper
    {
        return Err(FirstEventRefusal::InvalidVelocityBounds);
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

fn wide_product(word: i64, multiplier: i64) -> i128 {
    i128::from(word) * i128::from(multiplier)
}

fn scaled_endpoint(start: i64, velocity: i64, tick: i64, denominator: i64) -> i128 {
    // Validated ticks and the denominator are in 0..=i64::MAX. Each product
    // has magnitude at most 2^63 * (2^63 - 1), so their sum fits in i128.
    wide_product(start, denominator) + wide_product(velocity, tick)
}

fn lower_endpoint(start: i64, velocity: i64, earliest: i64, latest: i64, denominator: i64) -> i128 {
    let tick = if velocity < 0 { latest } else { earliest };
    scaled_endpoint(start, velocity, tick, denominator)
}

fn upper_endpoint(start: i64, velocity: i64, earliest: i64, latest: i64, denominator: i64) -> i128 {
    let tick = if velocity < 0 { earliest } else { latest };
    scaled_endpoint(start, velocity, tick, denominator)
}

fn inside_axis(axis: AxisBounds, latest: i64, denominator: i64) -> bool {
    let lower = lower_endpoint(axis.start, axis.velocity_lower, 0, latest, denominator);
    let upper = upper_endpoint(axis.start, axis.velocity_upper, 0, latest, denominator);
    wide_product(axis.corridor_lower, denominator) < lower
        && upper < wide_product(axis.corridor_upper, denominator)
}

fn finish_bracketed(input: FirstEventInput) -> bool {
    let finish = wide_product(input.finish, input.time_denominator);
    let at_earliest = scaled_endpoint(
        input.x.start,
        input.x.velocity_upper,
        input.earliest_tick,
        input.time_denominator,
    );
    let at_latest = scaled_endpoint(
        input.x.start,
        input.x.velocity_lower,
        input.latest_tick,
        input.time_denominator,
    );
    at_earliest <= finish && finish <= at_latest
}

fn classify_gate(input: FirstEventInput) -> Result<FirstFinishClass, FirstEventRefusal> {
    if input.gate_lower > input.gate_upper {
        return Err(FirstEventRefusal::InvalidGateBounds);
    }
    let gate_lower = wide_product(input.gate_lower, input.time_denominator);
    let gate_upper = wide_product(input.gate_upper, input.time_denominator);
    let terminal_lower = lower_endpoint(
        input.y.start,
        input.y.velocity_lower,
        input.earliest_tick,
        input.latest_tick,
        input.time_denominator,
    );
    let terminal_upper = upper_endpoint(
        input.y.start,
        input.y.velocity_upper,
        input.earliest_tick,
        input.latest_tick,
        input.time_denominator,
    );
    if gate_lower <= terminal_lower && terminal_upper <= gate_upper {
        Ok(FirstFinishClass::GateHit)
    } else if terminal_upper < gate_lower || gate_upper < terminal_lower {
        Ok(FirstFinishClass::GateMiss)
    } else {
        Err(FirstEventRefusal::UncertifiedGate)
    }
}
