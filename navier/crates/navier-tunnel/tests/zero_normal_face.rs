use navier_tunnel::{
    ZERO_NORMAL_FACE_DENOMINATOR as S, ZeroNormalFaceClock, ZeroNormalFaceInput,
    ZeroNormalFaceMode, ZeroNormalFacePatch, ZeroNormalFaceRefusal as Refusal,
    ZeroNormalFaceVerdict as Verdict, check_zero_normal_face,
};

fn dyadic_report_case() -> ZeroNormalFaceInput {
    ZeroNormalFaceInput {
        a: ZeroNormalFaceMode {
            axial_at_origin: 2 * S,
            axial_slope: S,
            lateral_at_origin: S,
            lateral_slope: S / 2,
            normal_at_face: 0,
            normal_slope: -3 * S / 2,
        },
        b: ZeroNormalFaceMode {
            axial_at_origin: 2 * S,
            axial_slope: -S,
            lateral_at_origin: S,
            lateral_slope: -S / 2,
            normal_at_face: 0,
            normal_slope: 3 * S / 2,
        },
        patch: ZeroNormalFacePatch {
            x_lower: 0,
            x_upper: S,
            y_lower: 0,
            y_upper: S,
        },
        clock: ZeroNormalFaceClock {
            hold_start: 0,
            hold_end: S,
            launch: 0,
            deadline: S / 4,
        },
        start_x: S / 4,
        start_y: S / 8,
        start_z: 0,
        finish_x: 3 * S / 4,
        gate_lower: 3 * S / 8,
        gate_upper: S / 2,
    }
}

#[test]
fn dyadic_calibration_separates_named_and_relaxed_attainment() {
    let mut packet = dyadic_report_case();
    assert_eq!(check_zero_normal_face(packet), Ok(Verdict::RelaxedOnlyHit));
    // A singleton closed gate still contains the exact reference endpoint.
    packet.gate_upper = packet.gate_lower;
    assert_eq!(check_zero_normal_face(packet), Ok(Verdict::RelaxedOnlyHit));
    // The result is unchanged if the two actual trace labels are swapped.
    core::mem::swap(&mut packet.a, &mut packet.b);
    assert_eq!(check_zero_normal_face(packet), Ok(Verdict::RelaxedOnlyHit));
    // Unequal slope magnitudes require a non-half weight to cancel the slope.
    packet.b.axial_slope *= 2;
    packet.b.lateral_slope *= 2;
    assert_eq!(check_zero_normal_face(packet), Ok(Verdict::RelaxedOnlyHit));
}

#[test]
fn shifted_prompt_case_preserves_the_fixed_laws_and_physical_clock() {
    let mut packet = dyadic_report_case();
    // Physical intercepts at x=y=0. The slopes and normal equations are
    // those of the dyadic report case. In the face chart X=x+1, Y=y+1/4.
    packet.a.axial_at_origin = 3 * S;
    packet.b.axial_at_origin = S;
    packet.a.lateral_at_origin = 5 * S / 8;
    packet.b.lateral_at_origin = 3 * S / 8;
    for mode in [&mut packet.a, &mut packet.b] {
        mode.axial_at_origin -= mode.axial_slope * S / S;
        mode.lateral_at_origin -= mode.lateral_slope * (S / 4) / S;
    }
    packet.patch = ZeroNormalFacePatch {
        x_lower: -S / 2 + S,
        x_upper: S / 2 + S,
        y_lower: -S / 2 + S / 4,
        y_upper: S / 2 + S / 4,
    };
    packet.start_x = S;
    packet.start_y = S / 4;
    packet.finish_x = S / 4 + S;
    packet.gate_lower = S / 16 + S / 4;
    packet.gate_upper = S / 8 + S / 4;
    // This launch is at a nonzero physical time, exactly at a hold start.
    // Its finish is at both the inclusive deadline and the hold end.
    packet.clock = ZeroNormalFaceClock {
        hold_start: 3 * S,
        launch: 3 * S,
        deadline: 3 * S + S / 8,
        hold_end: 3 * S + S / 8,
    };
    assert_eq!(check_zero_normal_face(packet), Ok(Verdict::RelaxedOnlyHit));
    packet.clock.hold_end -= 1;
    assert_eq!(check_zero_normal_face(packet), Err(Refusal::InvalidClock));
}

#[test]
fn inequalities_and_refusals_distinguish_adjacent_exact_words() {
    let mut packet = dyadic_report_case();
    packet.clock.deadline -= 1;
    assert_eq!(check_zero_normal_face(packet), Ok(Verdict::Excluded));
    packet.clock.deadline += 2;
    assert_eq!(
        check_zero_normal_face(packet),
        Err(Refusal::DeadlineBeyondCalibration)
    );

    let mut packet = dyadic_report_case();
    packet.gate_lower += 1;
    assert_eq!(check_zero_normal_face(packet), Ok(Verdict::Excluded));
    packet.gate_lower -= 2;
    assert_eq!(
        check_zero_normal_face(packet),
        Err(Refusal::GateBelowCalibration)
    );

    let mut packet = dyadic_report_case();
    packet.patch.y_upper = packet.gate_lower;
    assert_eq!(
        check_zero_normal_face(packet),
        Err(Refusal::UnprovedReferenceClearance)
    );
    packet.patch.y_upper += 1;
    assert_eq!(check_zero_normal_face(packet), Ok(Verdict::RelaxedOnlyHit));
}

#[test]
fn launch_normal_pair_and_forward_progress_are_checked() {
    let packet = dyadic_report_case();
    let mut changed = packet;
    changed.start_z = 1;
    assert_eq!(check_zero_normal_face(changed), Err(Refusal::OffFaceLaunch));

    let mut changed = packet;
    changed.b.normal_at_face = 1;
    assert_eq!(
        check_zero_normal_face(changed),
        Err(Refusal::NonzeroNormalRate)
    );

    let mut changed = packet;
    changed.b.lateral_slope += 1;
    assert_eq!(
        check_zero_normal_face(changed),
        Err(Refusal::UnsupportedTracePair)
    );

    let mut changed = packet;
    changed.b.axial_slope = 0;
    changed.b.lateral_slope = 0;
    assert_eq!(
        check_zero_normal_face(changed),
        Err(Refusal::UnsupportedTracePair)
    );

    let mut changed = packet;
    changed.start_y += 1;
    assert_eq!(
        check_zero_normal_face(changed),
        Err(Refusal::UncalibratedLaunch)
    );

    let mut changed = packet;
    changed.b.axial_slope = -4 * S;
    changed.b.lateral_slope = -2 * S;
    assert_eq!(
        check_zero_normal_face(changed),
        Err(Refusal::NonpositiveAxialRate)
    );
}

#[test]
fn word_products_preserve_elapsed_time_at_the_absolute_word_limit() {
    let mut packet = dyadic_report_case();
    packet.clock.deadline = i64::MAX;
    packet.clock.launch = i64::MAX - S / 4;
    packet.clock.hold_end = i64::MAX;
    assert_eq!(check_zero_normal_face(packet), Ok(Verdict::RelaxedOnlyHit));
    // All clocks are physical timestamps. An immediate deadline leaves no
    // time to reach the distinct downstream finish.
    packet.clock.deadline = packet.clock.launch;
    assert_eq!(check_zero_normal_face(packet), Ok(Verdict::Excluded));
}
