use super::*;

const SCALES: ReplayScales = ReplayScales {
    current_exponent: 0,
    duration_exponent: 0,
    resistance_exponent: 0,
};
const LIMITS: ReplayLimits = ReplayLimits {
    faces: 8,
    cells: 8,
    owners: 8,
};

fn face(tail: usize, head: usize, tail_owner: usize, head_owner: usize, r: u64) -> ReplayFace {
    ReplayFace::new(
        tail,
        head,
        tail_owner,
        head_owner,
        NonZeroU64::new(r).unwrap(),
    )
}

fn model(faces: &[ReplayFace], cells: usize, owners: usize, duration: u64) -> ReplayModel<'_> {
    ReplayModel::new(
        faces,
        cells,
        owners,
        NonZeroU64::new(duration).unwrap(),
        SCALES,
        LIMITS,
    )
    .unwrap()
}

#[test]
fn parallel_faces_and_aliased_loop_slots_keep_their_own_deposits() {
    let faces = [
        face(0, 1, 1, 1, 3),
        face(0, 1, 0, 1, 5),
        face(0, 0, 1, 1, 2),
    ];
    let replay = model(&faces, 2, 3, 3);
    let heat = [
        HeatInterval::new(59, 60).unwrap(),
        HeatInterval::new(240, 241).unwrap(),
        HeatInterval::exact(0),
    ];
    assert_eq!(replay.scales().heat_exponent(), -1);
    assert_eq!(replay.verify(&[2, -2, -3], &heat), Ok(()));
    assert_eq!(
        replay.verify(&[2, 2, -3], &heat),
        Err(ReplayError::Imbalanced {
            cell: 0,
            inflow: -4,
        })
    );
    let impossible = HeatInterval::exact(239);
    assert_eq!(
        replay.verify(&[2, -2, -3], &[heat[0], impossible, heat[2]]),
        Err(ReplayError::HeatOutside {
            owner: 1,
            heat: 240,
            interval: impossible,
        })
    );
}

#[test]
fn heat_below_the_first_closed_interval_reports_that_owner() {
    let faces = [face(0, 1, 0, 1, 3); 2];
    let replay = model(&faces, 2, 2, 1);
    let first = HeatInterval::new(25, 30).unwrap();
    let later = HeatInterval::exact(0);
    assert_eq!(
        replay.verify(&[2, -2], &[first, later]),
        Err(ReplayError::HeatOutside {
            owner: 0,
            heat: 24,
            interval: first,
        })
    );
}

#[test]
fn minimum_signed_word_squares_exactly() {
    let faces = [face(0, 0, 0, 0, 1)];
    assert_eq!(
        model(&faces, 1, 1, 1).verify(&[i64::MIN], &[HeatInterval::exact(1 << 127)]),
        Ok(())
    );
    assert_eq!(
        model(&faces, 1, 1, 4).verify(&[i64::MIN], &[HeatInterval::exact(0)]),
        Err(ReplayError::ArithmeticLimit {
            dimension: ReplayDimension::Faces,
            index: 0,
        })
    );
    let faces = [faces[0], faces[0]];
    assert_eq!(
        model(&faces, 1, 1, 1).verify(&[i64::MIN; 2], &[HeatInterval::exact(0)]),
        Err(ReplayError::ArithmeticLimit {
            dimension: ReplayDimension::Owners,
            index: 0,
        })
    );
}

#[test]
fn zero_current_accepts_maximum_positive_coefficients() {
    let faces = [face(0, 0, 0, 0, u64::MAX)];
    assert_eq!(
        model(&faces, 1, 1, u64::MAX).verify(&[0], &[HeatInterval::exact(0)]),
        Ok(())
    );
}

#[test]
fn distinct_binary_units_determine_the_half_face_exponent() {
    let faces = [face(0, 0, 0, 0, 3)];
    let scales = ReplayScales {
        current_exponent: -13,
        duration_exponent: 7,
        resistance_exponent: 4,
    };
    let replay =
        ReplayModel::new(&faces, 1, 1, NonZeroU64::new(5).unwrap(), scales, LIMITS).unwrap();
    assert_eq!(replay.scales().heat_exponent(), -16);
    assert_eq!(replay.verify(&[4], &[HeatInterval::exact(480)]), Ok(()));
}

#[test]
fn invalid_rows_lengths_and_limits_are_refused() {
    let faces = [face(0, 1, 0, 1, 1)];
    let build = |cells, owners, limits| {
        ReplayModel::new(&faces, cells, owners, NonZeroU64::MIN, SCALES, limits)
    };
    assert_eq!(
        build(1, 2, LIMITS).unwrap_err(),
        ReplayError::InvalidCell { face: 0, cell: 1 }
    );
    assert_eq!(
        build(2, 1, LIMITS).unwrap_err(),
        ReplayError::InvalidOwner { face: 0, owner: 1 }
    );
    assert_eq!(
        build(2, 2, ReplayLimits { faces: 0, ..LIMITS }).unwrap_err(),
        ReplayError::LimitExceeded {
            dimension: ReplayDimension::Faces,
            count: 1,
            limit: 0,
        }
    );
    let replay = build(2, 2, LIMITS).unwrap();
    assert_eq!(
        replay.verify(&[], &[]),
        Err(ReplayError::CountMismatch {
            dimension: ReplayDimension::Faces,
            expected: 1,
            actual: 0,
        })
    );
    assert_eq!(
        replay.verify(&[0], &[]),
        Err(ReplayError::CountMismatch {
            dimension: ReplayDimension::Owners,
            expected: 2,
            actual: 0,
        })
    );
    assert_eq!(HeatInterval::new(2, 1), None);
}

#[test]
fn empty_and_unallocatable_models_have_distinct_outcomes() {
    assert_eq!(model(&[], 0, 0, 1).verify(&[], &[]), Ok(()));
    assert_eq!(
        ReplayModel::new(
            &[],
            usize::MAX,
            0,
            NonZeroU64::MIN,
            SCALES,
            ReplayLimits {
                cells: usize::MAX,
                ..LIMITS
            },
        )
        .unwrap()
        .verify(&[], &[]),
        Err(ReplayError::Allocation(ReplayDimension::Cells))
    );
}

#[test]
fn two_face_replay_matches_independent_row_sums() {
    let layout = |word: usize, r| face(word & 1, (word >> 1) & 1, (word >> 2) & 1, word >> 3, r);
    for first_layout in 0..16 {
        for second_layout in 0..16 {
            let faces = [layout(first_layout, 3), layout(second_layout, 5)];
            let replay = model(&faces, 2, 2, 2);
            for first in -2_i64..=2 {
                for second in -2_i64..=2 {
                    let currents = [first, second];
                    let row = |cell| {
                        faces
                            .iter()
                            .zip(currents)
                            .map(|(f, i)| {
                                let incidence =
                                    i128::from(f.head == cell) - i128::from(f.tail == cell);
                                incidence * i128::from(i)
                            })
                            .sum::<i128>()
                    };
                    let heat = [0, 1].map(|owner| {
                        let value = faces
                            .iter()
                            .zip(currents)
                            .map(|(f, i)| {
                                let slots = u128::from(f.tail_owner == owner)
                                    + u128::from(f.head_owner == owner);
                                slots
                                    * 2
                                    * u128::from(f.resistance)
                                    * u128::from(i.unsigned_abs()).pow(2)
                            })
                            .sum();
                        HeatInterval::exact(value)
                    });
                    let expected = (0..2)
                        .find_map(|cell| {
                            let inflow = row(cell);
                            (inflow != 0).then_some(ReplayError::Imbalanced { cell, inflow })
                        })
                        .map_or(Ok(()), Err);
                    assert_eq!(replay.verify(&currents, &heat), expected);
                }
            }
        }
    }
}
