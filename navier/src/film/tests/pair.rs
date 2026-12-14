use super::super::pair as film_pair;
use super::*;

fn drop_at(x: u16, y: u16, volume_nl: u32, born: u64) -> Drop {
    Drop {
        x,
        y,
        volume_nl,
        born: Tick(born),
    }
}

fn oracle_contact(left: Drop, right: Drop, radius: u16) -> bool {
    let dx = u128::from(left.x.abs_diff(right.x));
    let dy = u128::from(left.y.abs_diff(right.y));
    let radius = u128::from(radius);
    dx * dx + dy * dy <= radius * radius
}

fn same_drop(actual: Drop, expected: Drop) -> bool {
    actual.x == expected.x
        && actual.y == expected.y
        && actual.volume_nl == expected.volume_nl
        && actual.born == expected.born
}

fn matches_oracle(
    actual: &Result<(Drop, Option<Drop>, Work), Refusal>,
    left: Drop,
    right: Drop,
    radius: u16,
    merge_allowance: u32,
    work: Work,
) -> bool {
    let mut charged = work;
    charged.pair_checks += 1;

    if !oracle_contact(left, right, radius) {
        return matches!(
            actual,
            Ok((out_left, Some(out_right), out_work))
                if same_drop(*out_left, left)
                    && same_drop(*out_right, right)
                    && *out_work == charged
        );
    }

    if work.merges == merge_allowance {
        return matches!(
            actual,
            Err(refusal)
                if refusal.reason == RefusalReason::Merges && refusal.work == charged
        );
    }

    charged.merges += 1;
    let sum = u64::from(left.volume_nl) + u64::from(right.volume_nl);
    if sum > u64::from(u32::MAX) {
        return matches!(
            actual,
            Err(refusal)
                if refusal.reason == RefusalReason::VolumeOverflow
                    && refusal.work == charged
        );
    }

    let expected_left = Drop {
        x: left.x,
        y: left.y,
        volume_nl: sum as u32,
        born: left.born.min(right.born),
    };
    matches!(
        actual,
        Ok((out_left, None, out_work))
            if same_drop(*out_left, expected_left) && *out_work == charged
    )
}

#[test]
fn geometry_is_inclusive_at_coordinate_limits_and_radius_zero() {
    let work = Work::default();

    // The maximum u16 coordinate difference lies exactly on the largest radius.
    let left = drop_at(u16::MAX, u16::MAX, 1, u64::MAX);
    let right = drop_at(0, u16::MAX, 1, 0);
    assert!(oracle_contact(left, right, u16::MAX));
    let result = film_pair::inspect(left, right, u16::MAX, 1, work);
    assert!(matches_oracle(&result, left, right, u16::MAX, 1, work));

    // Two maximum coordinate differences exceed even the maximum radius.
    let diagonal = drop_at(0, 0, 1, 0);
    let far_corner = drop_at(u16::MAX, u16::MAX, 1, u64::MAX);
    assert!(!oracle_contact(diagonal, far_corner, u16::MAX));
    let result = film_pair::inspect(diagonal, far_corner, u16::MAX, 1, work);
    assert!(matches_oracle(
        &result,
        diagonal,
        far_corner,
        u16::MAX,
        1,
        work
    ));

    let same_cell = drop_at(7, 9, 3, u64::MAX);
    let same_cell_other = drop_at(7, 9, 4, 0);
    assert!(oracle_contact(same_cell, same_cell_other, 0));
    let result = film_pair::inspect(same_cell, same_cell_other, 0, 1, work);
    assert!(matches_oracle(
        &result,
        same_cell,
        same_cell_other,
        0,
        1,
        work
    ));

    let adjacent = drop_at(8, 9, 4, 0);
    assert!(!oracle_contact(same_cell, adjacent, 0));
    let result = film_pair::inspect(same_cell, adjacent, 0, 1, work);
    assert!(matches_oracle(&result, same_cell, adjacent, 0, 1, work));
}

#[test]
fn no_contact_preserves_both_drops_and_charges_only_the_pair_check() {
    let left = drop_at(0, 1, u32::MAX, u64::MAX);
    let right = drop_at(3, 5, u32::MAX, 0);
    let work = Work {
        arrivals: 2,
        merges: 3,
        moves: 5,
        pair_checks: 2015,
    };

    let result = film_pair::inspect(left, right, 4, 3, work);
    assert!(matches_oracle(&result, left, right, 4, 3, work));
    match result {
        Ok((out_left, Some(out_right), charged)) => {
            assert!(same_drop(out_left, left));
            assert!(same_drop(out_right, right));
            assert_eq!(
                charged,
                Work {
                    pair_checks: 2016,
                    ..work
                }
            );
        }
        _ => panic!("a non-contact pair must remain separate"),
    }
}

#[test]
fn merge_budget_refusal_precedes_a_volume_overflow() {
    let left = drop_at(10, 10, u32::MAX, u64::MAX);
    let right = drop_at(11, 10, 1, 0);
    let work = Work {
        arrivals: 7,
        merges: 2,
        moves: 11,
        pair_checks: 8,
    };

    let result = film_pair::inspect(left, right, 1, 2, work);
    assert!(matches_oracle(&result, left, right, 1, 2, work));
    match result {
        Err(refusal) => {
            assert_eq!(refusal.reason, RefusalReason::Merges);
            assert_eq!(
                refusal.work,
                Work {
                    pair_checks: 9,
                    ..work
                }
            );
        }
        Ok(_) => panic!("the exhausted merge allowance must refuse"),
    }
}

#[test]
fn volume_overflow_keeps_the_started_merge_debit() {
    let left = drop_at(u16::MAX, 4, u32::MAX, u64::MAX);
    let right = drop_at(0, 4, 1, 0);
    let work = Work {
        arrivals: 1,
        merges: 62,
        moves: 3,
        pair_checks: 17,
    };

    let result = film_pair::inspect(left, right, u16::MAX, 63, work);
    assert!(matches_oracle(&result, left, right, u16::MAX, 63, work));
    match result {
        Err(refusal) => {
            assert_eq!(refusal.reason, RefusalReason::VolumeOverflow);
            assert_eq!(
                refusal.work,
                Work {
                    merges: 63,
                    pair_checks: 18,
                    ..work
                }
            );
        }
        Ok(_) => panic!("an unrepresentable summed volume must refuse"),
    }
}

#[test]
fn success_sums_volume_keeps_left_anchor_and_uses_oldest_birth() {
    let left = drop_at(u16::MAX, 4, u32::MAX - 7, u64::MAX);
    let right = drop_at(0, 4, 7, 0);
    let work = Work {
        arrivals: 5,
        merges: 62,
        moves: 9,
        pair_checks: 2015,
    };

    let result = film_pair::inspect(left, right, u16::MAX, 63, work);
    assert!(matches_oracle(&result, left, right, u16::MAX, 63, work));
    match result {
        Ok((merged, None, charged)) => {
            assert_eq!(merged.cell(), left.cell());
            assert_eq!(merged.volume_nl(), u32::MAX);
            assert_eq!(merged.born(), Tick(0));
            assert_eq!(
                charged,
                Work {
                    merges: 63,
                    pair_checks: 2016,
                    ..work
                }
            );
        }
        _ => panic!("a representable contact pair must merge and remove the right drop"),
    }
}

proptest! {
    #[test]
    fn inspect_matches_widened_oracle_and_is_geometrically_symmetric(
        left_x in any::<u16>(),
        left_y in any::<u16>(),
        left_volume in 1u32..=u32::MAX,
        left_born in any::<u64>(),
        right_x in any::<u16>(),
        right_y in any::<u16>(),
        right_volume in 1u32..=u32::MAX,
        right_born in any::<u64>(),
        radius in any::<u16>(),
        pair_checks in 0u32..2016,
        merges in 0u32..=63,
        allowance_slack in 0u32..=63,
    ) {
        let left = drop_at(left_x, left_y, left_volume, left_born);
        let right = drop_at(right_x, right_y, right_volume, right_born);
        let work = Work {
            arrivals: 13,
            merges,
            moves: 17,
            pair_checks,
        };
        let allowance = merges + allowance_slack;

        let contact = oracle_contact(left, right, radius);
        prop_assert_eq!(contact, oracle_contact(right, left, radius));

        let forward = film_pair::inspect(left, right, radius, allowance, work);
        prop_assert!(matches_oracle(
            &forward, left, right, radius, allowance, work
        ));
        let reverse = film_pair::inspect(right, left, radius, allowance, work);
        prop_assert!(matches_oracle(
            &reverse, right, left, radius, allowance, work
        ));

        // Swapping arguments may change the successful canonical anchor, but it
        // cannot change whether geometry permits a merge or which refusal occurs.
        prop_assert_eq!(
            matches!(forward, Ok((_, None, _))),
            matches!(reverse, Ok((_, None, _)))
        );
        prop_assert_eq!(
            forward.as_ref().err().map(|r| r.reason),
            reverse.as_ref().err().map(|r| r.reason)
        );
    }
}
