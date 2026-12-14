use navier_tunnel::{
    FirstEventRefusal, FirstFinishClass, IntegratedAxisBounds, IntegratedFirstEventInput,
    check_integrated_first_event,
};

fn axis(
    start: i64,
    corridor_lower: i64,
    corridor_upper: i64,
    velocity: i64,
    radius: u64,
) -> IntegratedAxisBounds {
    IntegratedAxisBounds {
        start,
        corridor_lower,
        corridor_upper,
        velocity,
        radius,
    }
}

fn reference_corridor_input() -> IntegratedFirstEventInput {
    // Positions and radii are in nanometres, and velocities are in nm/s.
    // The common displacement budget of 0.00379259060762617841 m rounds up.
    let radius = 3_792_591;
    IntegratedFirstEventInput {
        x: axis(14_500_000, 10_000_000, 380_000_000, 2_000_000_000, radius),
        y: axis(-17_800_000, -25_000_000, 10_000_000, 100_000_000, radius),
        z: axis(61_500_000, 50_000_000, 73_000_000, 0, radius),
        finish: 370_500_000,
        gate_lower: -4_000_000,
        gate_upper: 4_000_000,
        time_denominator: 1_000,
        earliest_tick: 176,
        latest_tick: 180,
        horizon_tick: 400,
    }
}

fn bracket() -> IntegratedFirstEventInput {
    IntegratedFirstEventInput {
        x: axis(0, -3, 8, 2, 1),
        y: axis(0, -8, 8, 1, 1),
        z: axis(0, -5, 5, 0, 1),
        finish: 5,
        gate_lower: 0,
        gate_upper: 4,
        time_denominator: 1,
        earliest_tick: 1,
        latest_tick: 3,
        horizon_tick: 3,
    }
}

#[test]
fn nanometre_budget() {
    let mut input = reference_corridor_input();
    assert_eq!(
        check_integrated_first_event(input),
        Ok(FirstFinishClass::GateHit)
    );
    // The inward-shifted gate still contains the full terminal interval.
    input.gate_lower += 7_409;
    input.gate_upper -= 7_409;
    assert_eq!(
        check_integrated_first_event(input),
        Ok(FirstFinishClass::GateHit)
    );
    input.gate_upper -= 1;
    assert_eq!(
        check_integrated_first_event(input),
        Err(FirstEventRefusal::UncertifiedGate)
    );
}

#[test]
fn budget_increase_can_leave_the_gate_undecided() {
    let mut input = reference_corridor_input();
    input.y.radius = 3_800_000;
    assert_eq!(
        check_integrated_first_event(input),
        Ok(FirstFinishClass::GateHit)
    );
    input.y.radius += 1;
    assert_eq!(
        check_integrated_first_event(input),
        Err(FirstEventRefusal::UncertifiedGate)
    );
}

#[test]
fn gate_uses_both_signed_corners_and_requires_strict_separation_for_a_miss() {
    for (velocity, lo, hi) in [(1, 0, 4), (-1, -4, 0)] {
        let mut input = bracket();
        input.y.velocity = velocity;
        for (gate_lower, gate_upper, expected) in [
            (lo, hi, Ok(FirstFinishClass::GateHit)),
            (lo - 2, lo - 1, Ok(FirstFinishClass::GateMiss)),
            (hi + 1, hi + 2, Ok(FirstFinishClass::GateMiss)),
            (lo - 2, lo, Err(FirstEventRefusal::UncertifiedGate)),
            (hi, hi + 2, Err(FirstEventRefusal::UncertifiedGate)),
            (hi, lo, Err(FirstEventRefusal::InvalidGateBounds)),
        ] {
            input.gate_lower = gate_lower;
            input.gate_upper = gate_upper;
            assert_eq!(check_integrated_first_event(input), expected);
        }
    }
}

#[test]
fn all_six_open_corridor_faces_exclude_contact() {
    let mut ties = [bracket(); 6];
    ties[0].x.corridor_lower = -1;
    ties[1].x.corridor_upper = 7;
    ties[2].y.corridor_lower = -1;
    ties[3].y.corridor_upper = 4;
    ties[4].z.corridor_lower = -1;
    ties[5].z.corridor_upper = 1;
    for input in ties {
        assert_eq!(
            check_integrated_first_event(input),
            Err(FirstEventRefusal::UncertifiedCorridor)
        );
    }
}

#[test]
fn requires_strict_early_exclusion_and_allows_forcing_at_the_deadline() {
    let input = bracket();
    assert_eq!(
        check_integrated_first_event(input),
        Ok(FirstFinishClass::GateHit)
    );
    assert_eq!(
        check_integrated_first_event(IntegratedFirstEventInput {
            earliest_tick: 2,
            ..input
        }),
        Err(FirstEventRefusal::UnbracketedFinish)
    );
    // The wider tube permits contact before the bracket and a later return
    // to the incoming side. The lower endpoint still forces contact by tick 4.
    assert_eq!(
        check_integrated_first_event(IntegratedFirstEventInput {
            x: axis(0, -4, 12, 2, 2),
            earliest_tick: 3,
            latest_tick: 4,
            horizon_tick: 4,
            ..input
        }),
        Err(FirstEventRefusal::UnbracketedFinish)
    );
    assert_eq!(
        check_integrated_first_event(IntegratedFirstEventInput {
            x: axis(5, -4, 12, -2, 0),
            finish: 2,
            ..input
        }),
        Err(FirstEventRefusal::UnbracketedFinish)
    );
    assert_eq!(
        check_integrated_first_event(IntegratedFirstEventInput { finish: 6, ..input }),
        Err(FirstEventRefusal::UnbracketedFinish)
    );
}

#[test]
fn checks_nonzero_denominator_and_time_order() {
    let input = bracket();
    assert_eq!(
        check_integrated_first_event(IntegratedFirstEventInput {
            time_denominator: 0,
            ..input
        }),
        Err(FirstEventRefusal::NonpositiveTimeDenominator)
    );
    for input in [
        IntegratedFirstEventInput {
            earliest_tick: 4,
            ..input
        },
        IntegratedFirstEventInput {
            horizon_tick: 2,
            ..input
        },
    ] {
        assert_eq!(
            check_integrated_first_event(input),
            Err(FirstEventRefusal::InvalidTimeWindow)
        );
    }
}

#[test]
fn extreme_words_widen_before_products_sums_and_subtraction() {
    let min = i64::MIN;
    let max = i64::MAX;
    let ticks = u32::MAX;
    let input = IntegratedFirstEventInput {
        x: axis(0, min, max, 1, 0),
        y: axis(0, min, max, 0, (max - 1) as u64),
        z: axis(0, min, max, 0, 0),
        finish: 1,
        gate_lower: min,
        gate_upper: max,
        time_denominator: ticks,
        earliest_tick: 0,
        latest_tick: ticks,
        horizon_tick: ticks,
    };
    assert_eq!(
        check_integrated_first_event(input),
        Ok(FirstFinishClass::GateHit)
    );
    for extreme in [min, max] {
        assert_eq!(
            check_integrated_first_event(IntegratedFirstEventInput {
                y: axis(extreme, min, max, extreme, u64::MAX),
                ..input
            }),
            Err(FirstEventRefusal::UncertifiedCorridor)
        );
    }
}
