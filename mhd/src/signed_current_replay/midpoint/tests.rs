use super::*;

const SMALL: ReplayLimits = ReplayLimits {
    faces: 8,
    cells: 8,
    owners: 8,
};

fn bind(
    currents: &[f64],
    conductances: &[f64],
    duration: f64,
    exponent: i16,
) -> Result<MidpointModel, MidpointError> {
    let faces = currents.iter().map(|&current| {
        Ok(FaceInput {
            tail: 0,
            head: 1,
            current,
        })
    });
    MidpointModel::bind(2, faces, conductances, duration, exponent, SMALL)
}

#[test]
fn exact_midpoint_encloses_the_projection_on_two_parallel_faces() {
    let model = bind(&[3.0, -1.0], &[1.0; 2], 1.0, 0).unwrap();
    let exact_radius_reference = MidpointWitness {
        correction: &[2, 0],
        gradient: &[2, 2],
        potential: &[-5, -3],
    };
    // In eighth-joule units each owner has q = 20, W = 4. Actual heat is 32.
    let enclosed = HeatInterval::new(6, 42).unwrap();
    assert_eq!(model.verify(exact_radius_reference, &[enclosed; 2]), Ok(()));
    for missed in [
        HeatInterval::new(7, 42).unwrap(),
        HeatInterval::new(6, 41).unwrap(),
    ] {
        assert_eq!(
            model.verify(exact_radius_reference, &[enclosed, missed]),
            Err(MidpointError::Inconclusive { cell: 1 })
        );
    }
    let exact = MidpointWitness {
        correction: &[1, 1],
        gradient: &[1, 1],
        potential: &[0, 1],
    };
    assert_eq!(model.verify(exact, &[HeatInterval::exact(32); 2]), Ok(()));
    assert_eq!(
        model.verify(
            MidpointWitness {
                potential: &[-3, -5],
                ..exact_radius_reference
            },
            &[enclosed; 2]
        ),
        Err(MidpointError::GradientMismatch { face: 0 })
    );
    assert_eq!(
        model.verify(
            MidpointWitness {
                correction: &[3, 0],
                ..exact_radius_reference
            },
            &[enclosed; 2]
        ),
        Err(MidpointError::Unbalanced {
            cell: 0,
            difference: -1
        })
    );
}

#[test]
fn heat_intervals_are_checked_in_native_cell_order() {
    let faces = [(0, 1, 1.0), (0, 1, -1.0), (1, 2, 2.0), (1, 2, -2.0)];
    let model = MidpointModel::bind(
        3,
        faces.into_iter().map(|(tail, head, current)| {
            Ok(FaceInput {
                tail,
                head,
                current,
            })
        }),
        &[1.0; 4],
        1.0,
        0,
        SMALL,
    )
    .unwrap();
    let witness = MidpointWitness {
        correction: &[0; 4],
        gradient: &[0; 4],
        potential: &[0; 3],
    };
    // Both current pairs balance. Their two endpoint deposits are 1 J and 4 J per owner.
    let ordered = [8, 40, 32].map(HeatInterval::exact);
    assert_eq!(model.verify(witness, &ordered), Ok(()));
    let mut swapped = ordered;
    swapped.swap(1, 2);
    assert_eq!(
        model.verify(witness, &swapped),
        Err(MidpointError::Inconclusive { cell: 1 })
    );
}

#[test]
fn exact_reciprocals_keep_odd_denominators_and_original_duration_bits() {
    let model = bind(&[0.5, -0.25, 2.0], &[3.0, 6.5, 0.5], 0.1, -2).unwrap();
    let units = model.units();
    assert_eq!(units.resistance_exponent, 0);
    assert_eq!(units.resistance_denominator.get(), 39);
    assert_eq!(units.duration_significand.get(), 3_602_879_701_896_397);
    assert_eq!(units.duration_exponent, -55);
    assert_eq!(units.potential_exponent(), -2);
    assert_eq!(units.heat_exponent(), -62);
    assert_eq!(
        model
            .faces()
            .iter()
            .map(|face| (face.current(), face.resistance()))
            .collect::<Vec<_>>(),
        [(2, 13), (-1, 6), (8, 78)]
    );
}

#[test]
fn unsupported_words_fail_without_silent_rounding() {
    let negative_min = -(2.0_f64.powi(63));
    assert_eq!(current_word(negative_min, 0), Some(i64::MIN));
    assert_eq!(current_word(-negative_min, 0), None);
    assert_eq!(current_word(-0.0, i16::MAX), Some(0));
    assert_eq!(current_word(f64::from_bits(1), -1074), Some(1));
    assert_eq!(current_word(f64::from_bits(1), -1073), None);
    assert_eq!(current_word(0.5, 0), None);
    assert_eq!(current_word(f64::INFINITY, 0), None);
    let odd_one = 1.0_f64.to_bits();
    let coprime = [f64::from_bits(odd_one + 1), f64::from_bits(odd_one + 3)];
    assert_eq!(
        bind(&[0.0; 2], &coprime, 1.0, 0).unwrap_err(),
        MidpointError::ResistanceUnits { face: 1 }
    );
    assert_eq!(
        bind(&[0.0; 2], &[1.0, 2.0_f64.powi(100)], 1.0, 0).unwrap_err(),
        MidpointError::ResistanceUnits { face: 0 }
    );
    assert_eq!(
        bind(&[0.0; 2], &[1.0, 3.0 * 2.0_f64.powi(63)], 1.0, 0).unwrap_err(),
        MidpointError::ResistanceUnits { face: 0 }
    );
    assert!(matches!(
        kernel::face_terms(i64::MAX, i64::MIN, i64::MIN, 1, 0, i64::MIN as i128),
        kernel::FaceOutcome::ArithmeticLimit
    ));
}

#[test]
fn shape_and_caps_precede_numeric_replay() {
    let input = FaceInput {
        tail: 0,
        head: 1,
        current: f64::NAN,
    };
    let refused = MidpointModel::bind(
        2,
        [Ok(input)].into_iter(),
        &[1.0],
        1.0,
        0,
        ReplayLimits { faces: 0, ..SMALL },
    );
    assert!(matches!(
        refused,
        Err(MidpointError::Layout(ReplayError::LimitExceeded {
            dimension: ReplayDimension::Faces,
            ..
        }))
    ));
    let model = bind(&[0.0], &[1.0], 1.0, 0).unwrap();
    let wrong = MidpointWitness {
        correction: &[0],
        gradient: &[],
        potential: &[0; 2],
    };
    assert_eq!(
        model.verify(wrong, &[HeatInterval::exact(0); 2]),
        Err(MidpointError::CountMismatch {
            table: MidpointTable::Gradient,
            expected: 1,
            actual: 0
        })
    );
}

#[test]
fn inclusive_squared_comparisons_use_the_sign_and_full_product_width() {
    assert!(kernel::contains(16, 4, 4, 36));
    assert!(!kernel::contains(16, 4, 5, 36));
    assert!(!kernel::contains(16, 4, 4, 35));
    assert!(!kernel::contains(1, 1, 0, 0));
    assert!(kernel::contains(1, 2, 0, 6));
    assert!(!kernel::contains(1, 2, 0, 5));
    let wide = 1 << 120;
    assert!(kernel::contains(wide, wide, 0, 4 * wide));
    assert!(!kernel::contains(wide, wide, 0, 4 * wide - 1));
    assert!(!kernel::contains(u128::MAX, 1, 0, u128::MAX));
    assert!(kernel::contains(u128::MAX, 0, u128::MAX, u128::MAX));

    let reference_upper = |a: i128, b: i128, limit: i128| {
        let margin = limit - a - b;
        margin >= 0 && margin * margin >= 4 * a * b
    };
    for q in 0..11 {
        for w in 0..11 {
            for lo in 0..11 {
                for hi in lo..45 {
                    let expected =
                        reference_upper(q, w, hi) && (lo == 0 || reference_upper(w, lo, q));
                    assert_eq!(
                        kernel::contains(q as u128, w as u128, lo as u128, hi as u128),
                        expected
                    );
                }
            }
        }
    }
}

#[test]
fn from_exact_matches_bind_and_enforces_limits_and_bounds() {
    let one = NonZeroU64::MIN;
    assert!(MidpointFace::new(0, 0, 1, one).is_none());

    // Compare directly against bind() on nontrivial reciprocal resistance and duration units.
    let bound = bind(&[0.5, -0.25, 2.0], &[3.0, 6.5, 0.5], 0.1, -2).unwrap();
    let rebuilt_faces: Vec<MidpointFace> = bound
        .faces()
        .iter()
        .map(|face| {
            let (tail, head) = face.endpoints();
            MidpointFace::new(
                tail,
                head,
                face.current(),
                NonZeroU64::new(face.resistance()).unwrap(),
            )
            .unwrap()
        })
        .collect();
    let exact_model =
        MidpointModel::from_exact(bound.cells(), rebuilt_faces, bound.units(), SMALL).unwrap();
    assert_eq!(exact_model.cells(), bound.cells());
    assert_eq!(exact_model.units(), bound.units());
    assert_eq!(exact_model.faces().len(), bound.faces().len());
    for (lhs, rhs) in exact_model.faces().iter().zip(bound.faces()) {
        assert_eq!(lhs.endpoints(), rhs.endpoints());
        assert_eq!(lhs.current(), rhs.current());
        assert_eq!(lhs.resistance(), rhs.resistance());
    }

    // Verify identical acceptance on a two-face exact witness.
    let bound_simple = bind(&[3.0, -1.0], &[1.0; 2], 1.0, 0).unwrap();
    let f0 = MidpointFace::new(0, 1, 3, one).unwrap();
    let f1 = MidpointFace::new(0, 1, -1, one).unwrap();
    let units = bound_simple.units();
    let model = MidpointModel::from_exact(2, vec![f0, f1], units, SMALL).unwrap();
    let witness = MidpointWitness {
        correction: &[1, 1],
        gradient: &[1, 1],
        potential: &[0, 1],
    };
    assert_eq!(
        bound_simple.verify(witness, &[HeatInterval::exact(32); 2]),
        Ok(())
    );
    assert_eq!(model.verify(witness, &[HeatInterval::exact(32); 2]), Ok(()));

    // Reject even duration_significand (noncanonical units), invalid cell, and over-limit faces.
    let even_units = MidpointUnits {
        duration_significand: NonZeroU64::new(2).unwrap(),
        duration_exponent: -1,
        ..units
    };
    assert_eq!(
        MidpointModel::from_exact(2, vec![f0, f1], even_units, SMALL).unwrap_err(),
        MidpointError::Duration
    );
    let bad_cell = MidpointFace::new(0, 2, 1, one).unwrap();
    assert_eq!(
        MidpointModel::from_exact(2, vec![bad_cell], units, SMALL).unwrap_err(),
        MidpointError::Layout(ReplayError::InvalidCell { face: 0, cell: 2 })
    );
    let tight = ReplayLimits {
        faces: 1,
        cells: 2,
        owners: 2,
    };
    assert_eq!(
        MidpointModel::from_exact(2, vec![f0, f1], units, tight).unwrap_err(),
        MidpointError::Layout(ReplayError::LimitExceeded {
            dimension: ReplayDimension::Faces,
            count: 2,
            limit: 1,
        })
    );
}
