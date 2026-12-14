use super::*;

fn integer(value: i64) -> Q {
    Q::from_integer(value.into())
}

fn power_in_picowatts(value: &Q) -> ExactMean {
    ExactMean::from_parts([value / BigInt::from(PICOWATTS_PER_WATT), Q::ZERO])
}

fn square_in_picowatts(value: &Q) -> ExactMean {
    let scale = BigInt::from(PICOWATTS_PER_WATT).pow(2);
    ExactMean::from_parts([value / scale, Q::ZERO])
}

#[test]
fn signed_power_rounds_both_signs_outward_and_checks_i64_edges() {
    let radical = ExactMean::from_parts([Q::ZERO, integer(PICOWATTS_PER_WATT).recip()]);
    assert_eq!(signed_power(&radical).unwrap(), [1, 2]);
    assert_eq!(signed_power(&radical.scaled(&-Q::ONE)).unwrap(), [-2, -1]);
    assert_eq!(signed_power(&ExactMean::default()).unwrap(), [0, 0]);

    for edge in [i64::MIN, i64::MAX] {
        assert_eq!(
            signed_power(&power_in_picowatts(&integer(edge))).unwrap(),
            [edge; 2]
        );
    }
    let beyond = integer(i64::MAX) + Q::new(1.into(), 2.into());
    assert!(signed_power(&power_in_picowatts(&beyond)).is_err());
    let beyond = integer(i64::MIN) - Q::new(1.into(), 2.into());
    assert!(signed_power(&power_in_picowatts(&beyond)).is_err());
}

#[test]
fn rms_cap_preserves_exact_squares_and_rounds_any_remainder_up() {
    let tolerance = POWER_TOLERANCE_PW_M2;
    let at_tolerance = integer(tolerance).pow(2);
    let tiny = Q::new(1.into(), BigInt::from(1) << (2 * FRACTIONAL_BITS));
    assert_eq!(rms_product_cap(&ExactMean::default()).unwrap(), 0);
    assert_eq!(
        rms_product_cap(&square_in_picowatts(&at_tolerance)).unwrap(),
        tolerance
    );
    assert_eq!(
        rms_product_cap(&square_in_picowatts(&(at_tolerance + &tiny))).unwrap(),
        tolerance + 1
    );
    assert!(rms_product_cap(&square_in_picowatts(&-&tiny)).is_err());

    let edge_square = integer(i64::MAX).pow(2);
    assert_eq!(
        rms_product_cap(&square_in_picowatts(&edge_square)).unwrap(),
        i64::MAX
    );
    assert!(rms_product_cap(&square_in_picowatts(&(edge_square + tiny))).is_err());
}

fn projection(defect: &Q, cap: i64) -> ProjectionPower {
    let defect = power_in_picowatts(defect);
    let square = square_in_picowatts(&integer(cap).pow(2));
    ProjectionPower {
        moving_boundary_power: defect.clone(),
        omitted_signed_work: defect.scaled(&-Q::ONE),
        omitted_energy_mean_square: square.clone(),
        omitted_normal_mean_square: ExactMean::from_parts([Q::ONE, Q::ZERO]),
        defect_square_upper: square,
    }
}

#[test]
fn projection_readout_classifies_ties_and_rejects_disjoint_bounds() {
    let zero = ExactMean::default();
    let tolerance = POWER_TOLERANCE_PW_M2;
    for (defect, cap, expected) in [
        (-tolerance, tolerance, PowerDecision::WithinByRms),
        (tolerance, tolerance + 1, PowerDecision::WithinBySignedWork),
        (-tolerance - 1, tolerance + 1, PowerDecision::Exceeds),
    ] {
        let power = ProjectionReadout::new(projection(&integer(defect), cap), &zero).unwrap();
        assert_eq!(power.decision, expected);
    }
    let straddles = integer(tolerance) + Q::new(1.into(), 2.into());
    let power = ProjectionReadout::new(projection(&straddles, tolerance + 1), &zero).unwrap();
    assert_eq!(power.decision, PowerDecision::Inconclusive);

    for defect in [-2, 2] {
        let error = ProjectionReadout::new(projection(&integer(defect), 1), &zero)
            .err()
            .unwrap();
        assert!(error.to_string().contains("disjoint bounds"));
    }
}

#[test]
fn rounded_overlap_does_not_replace_exact_power_identity() {
    let defect = Q::new(1.into(), 2.into());
    let convection = ExactMean::default();
    let mut projected = projection(&defect, 1);
    projected.omitted_signed_work = power_in_picowatts(&Q::new((-1).into(), 3.into()));
    assert_eq!(
        signed_power(&projected.moving_boundary_power).unwrap(),
        [0, 1]
    );
    assert_eq!(
        signed_power(&projected.omitted_signed_work.clone().scaled(&-Q::ONE)).unwrap(),
        [0, 1]
    );
    let error = ProjectionReadout::new(projected, &convection)
        .err()
        .unwrap();
    assert!(error.to_string().contains("omitted signed work"));
}

#[test]
fn each_stage_rejects_unequal_normal_and_convective_power_before_rounding() {
    let normal_flux = power_in_picowatts(&Q::new(1.into(), 2.into()));
    let convection = power_in_picowatts(&Q::new(1.into(), 3.into()));
    assert_eq!(signed_power(&normal_flux).unwrap(), [0, 1]);
    assert_eq!(signed_power(&convection).unwrap(), [0, 1]);
    let surface = SurfacePower {
        normal_flux,
        admitted: projection(&Q::ZERO, 0),
        original: projection(&Q::ZERO, 0),
    };
    let error = StagePower::new(surface, &convection, I::default())
        .err()
        .unwrap();
    assert!(error.to_string().contains("physical normal flux"));
}
