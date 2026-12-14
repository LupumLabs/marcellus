use navier_tunnel::{
    AxisBounds, FirstEventInput, FirstEventRefusal, FirstFinishClass, check_first_event,
};

fn axis(
    start: i64,
    corridor_lower: i64,
    corridor_upper: i64,
    velocity_lower: i64,
    velocity_upper: i64,
) -> AxisBounds {
    AxisBounds {
        start,
        corridor_lower,
        corridor_upper,
        velocity_lower,
        velocity_upper,
    }
}

fn bracket() -> FirstEventInput {
    FirstEventInput {
        x: axis(0, -1, 5, 1, 2),
        y: axis(0, -5, 5, -1, 1),
        z: axis(0, -5, 5, -1, 1),
        finish: 2,
        gate_lower: -2,
        gate_upper: 2,
        time_denominator: 1,
        earliest_tick: 1,
        latest_tick: 2,
        horizon_tick: 3,
    }
}

#[test]
fn empty_corridor_with_held_command() {
    // Positions are in 10^-4 metres, velocities in those length units per second.
    // lcm(2005, 1995, 5) ticks per second encodes the exact three times.
    let input = FirstEventInput {
        x: axis(145, 100, 3800, 19950, 20050),
        y: axis(-178, -250, 100, 950, 1050),
        z: axis(615, 500, 730, -50, 50),
        finish: 3705,
        gate_lower: -40,
        gate_upper: 40,
        time_denominator: 799_995,
        earliest_tick: 142_044,
        latest_tick: 142_756,
        horizon_tick: 319_998,
    };
    assert_eq!(check_first_event(input), Ok(FirstFinishClass::GateHit));
}

#[test]
fn inclusive_finish_and_gate_ties() {
    assert_eq!(check_first_event(bracket()), Ok(FirstFinishClass::GateHit));

    let point = FirstEventInput {
        x: axis(0, -1, 5, 1, 1),
        y: axis(0, -5, 5, 0, 0),
        z: axis(0, -5, 5, 0, 0),
        earliest_tick: 2,
        gate_lower: 0,
        gate_upper: 0,
        ..bracket()
    };
    assert_eq!(check_first_event(point), Ok(FirstFinishClass::GateHit));
}

#[test]
fn signed_terminal_corners_and_gate_separation() {
    for (y, lower, upper) in [
        (axis(0, -5, 5, -2, -1), -4, -1),
        (axis(0, -5, 5, 1, 2), 1, 4),
    ] {
        let input = FirstEventInput { y, ..bracket() };
        for (gate_lower, gate_upper, expected) in [
            (lower, upper, Ok(FirstFinishClass::GateHit)),
            (upper + 1, upper + 2, Ok(FirstFinishClass::GateMiss)),
            (lower - 2, lower - 1, Ok(FirstFinishClass::GateMiss)),
            (upper, upper + 1, Err(FirstEventRefusal::UncertifiedGate)),
            (lower - 1, lower, Err(FirstEventRefusal::UncertifiedGate)),
            (
                lower + 1,
                upper - 1,
                Err(FirstEventRefusal::UncertifiedGate),
            ),
            (upper, lower, Err(FirstEventRefusal::InvalidGateBounds)),
        ] {
            assert_eq!(
                check_first_event(FirstEventInput {
                    gate_lower,
                    gate_upper,
                    ..input
                }),
                expected
            );
        }
    }
}

#[test]
fn every_corridor_face_requires_strict_clearance() {
    let mut ties = [bracket(); 6];
    ties[0].x.corridor_lower = 0;
    ties[1].x.corridor_upper = 4;
    ties[2].y.corridor_lower = -2;
    ties[3].y.corridor_upper = 2;
    ties[4].z.corridor_lower = -2;
    ties[5].z.corridor_upper = 2;
    for input in ties {
        assert_eq!(
            check_first_event(input),
            Err(FirstEventRefusal::UncertifiedCorridor)
        );
    }
}

#[test]
fn rejects_invalid_time_and_unbracketed_crossings() {
    let mut input = bracket();
    for denominator in [0, -1, i64::MIN] {
        input.time_denominator = denominator;
        assert_eq!(
            check_first_event(input),
            Err(FirstEventRefusal::NonpositiveTimeDenominator)
        );
    }
    input = bracket();
    input.horizon_tick = 2;
    assert_eq!(
        check_first_event(input),
        Err(FirstEventRefusal::InvalidTimeWindow)
    );
    input = bracket();
    input.earliest_tick = 0;
    assert_eq!(
        check_first_event(input),
        Err(FirstEventRefusal::InvalidTimeWindow)
    );
    input.earliest_tick = 3;
    assert_eq!(
        check_first_event(input),
        Err(FirstEventRefusal::InvalidTimeWindow)
    );
    input.earliest_tick = 2;
    assert_eq!(
        check_first_event(input),
        Err(FirstEventRefusal::UnbracketedFinish)
    );
    input = bracket();
    input.finish = 3;
    assert_eq!(
        check_first_event(input),
        Err(FirstEventRefusal::UnbracketedFinish)
    );
}

#[test]
fn requires_forward_and_ordered_velocity_bounds_on_all_axes() {
    let mut input = bracket();
    input.x.velocity_lower = 0;
    assert_eq!(
        check_first_event(input),
        Err(FirstEventRefusal::InvalidForwardVelocity)
    );

    let mut inversions = [bracket(); 3];
    inversions[0].x.velocity_lower = 3;
    inversions[1].y.velocity_lower = 2;
    inversions[2].z.velocity_lower = 2;
    for input in inversions {
        assert_eq!(
            check_first_event(input),
            Err(FirstEventRefusal::InvalidVelocityBounds)
        );
    }
}

#[test]
fn extreme_words_and_ticks_use_wide_exact_products_and_sums() {
    let min = i64::MIN;
    let max = i64::MAX;
    let extreme_velocities = axis(0, min, max, min, max);
    let exact = FirstEventInput {
        x: axis(0, -1, 2, max, max),
        y: extreme_velocities,
        z: extreme_velocities,
        finish: 1,
        gate_lower: -2,
        gate_upper: 2,
        time_denominator: max,
        earliest_tick: 1,
        latest_tick: 1,
        horizon_tick: max,
    };
    assert_eq!(check_first_event(exact), Ok(FirstFinishClass::GateHit));

    for extreme in [min, max] {
        let near_limit = FirstEventInput {
            x: axis(0, -1, 2, 1, 1),
            y: axis(extreme, min, max, extreme, extreme),
            time_denominator: max - 1,
            earliest_tick: max - 1,
            latest_tick: max - 1,
            ..exact
        };
        assert_eq!(
            check_first_event(near_limit),
            Err(FirstEventRefusal::UncertifiedCorridor)
        );
    }
}
