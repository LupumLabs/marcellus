use super::super::coalescence as film_coalescence;
use super::*;

fn drop_at(x: u16, y: u16, volume_nl: u32, born: u64) -> Drop {
    Drop {
        x,
        y,
        volume_nl,
        born: Tick(born),
    }
}

fn oracle_near(left: Drop, right: Drop, radius: u16) -> bool {
    let dx = u128::from(left.x.abs_diff(right.x));
    let dy = u128::from(left.y.abs_diff(right.y));
    let radius = u128::from(radius);
    dx * dx + dy * dy <= radius * radius
}

/// Independent model of the historical nested slot traversal.
fn oracle_evaluate<const N: usize>(
    mut drops: [Option<Drop>; N],
    radius: u16,
    merge_allowance: u32,
    arrivals: u32,
    moves: u32,
) -> Result<([Option<Drop>; N], Work), Refusal> {
    let mut work = Work {
        arrivals,
        moves,
        merges: 0,
        pair_checks: 0,
    };

    for left_index in 0..N {
        for right_index in left_index + 1..N {
            let (Some(mut left), Some(right)) = (drops[left_index], drops[right_index]) else {
                continue;
            };
            work.pair_checks += 1;
            if !oracle_near(left, right, radius) {
                continue;
            }
            if work.merges == merge_allowance {
                return Err(Refusal {
                    reason: RefusalReason::Merges,
                    work,
                });
            }
            work.merges += 1;
            let volume = u64::from(left.volume_nl) + u64::from(right.volume_nl);
            if volume > u64::from(u32::MAX) {
                return Err(Refusal {
                    reason: RefusalReason::VolumeOverflow,
                    work,
                });
            }
            left.volume_nl = volume as u32;
            left.born = left.born.min(right.born);
            drops[left_index] = Some(left);
            drops[right_index] = None;
        }
    }
    Ok((drops, work))
}

fn total_volume<const N: usize>(drops: &[Option<Drop>; N]) -> u64 {
    drops
        .iter()
        .flatten()
        .map(|drop| u64::from(drop.volume_nl))
        .sum()
}

fn assert_work_bounds<const N: usize>(work: Work, arrivals: u32, moves: u32) {
    let max_pairs = u32::try_from(N.saturating_mul(N.saturating_sub(1)) / 2)
        .expect("test slot count fits bounded work counters");
    assert_eq!(work.arrivals, arrivals);
    assert_eq!(work.moves, moves);
    assert!(work.pair_checks <= max_pairs);
    assert!(work.merges <= work.pair_checks);
}

fn assert_success_invariants<const N: usize>(
    before: &[Option<Drop>; N],
    after: &[Option<Drop>; N],
    radius: u16,
) {
    assert_eq!(total_volume(before), total_volume(after));
    for left in 0..N {
        let Some(left_drop) = after[left] else {
            continue;
        };
        for right_drop in after.iter().skip(left + 1).flatten() {
            assert!(
                !oracle_near(left_drop, *right_drop, radius),
                "successful traversal left two contacting survivors"
            );
        }
    }
}

fn assert_matches_oracle<const N: usize>(
    drops: [Option<Drop>; N],
    radius: u16,
    merge_allowance: u32,
    arrivals: u32,
    moves: u32,
) -> Result<([Option<Drop>; N], Work), Refusal> {
    let expected = oracle_evaluate(drops, radius, merge_allowance, arrivals, moves);
    let actual = film_coalescence::evaluate(drops, radius, merge_allowance, arrivals, moves);

    match (&actual, &expected) {
        (Ok((actual_drops, actual_work)), Ok((expected_drops, expected_work))) => {
            assert!(
                actual_drops == expected_drops,
                "slot array differs from oracle"
            );
            assert_eq!(actual_work, expected_work);
            assert_work_bounds::<N>(*actual_work, arrivals, moves);
            assert_success_invariants(&drops, actual_drops, radius);
        }
        (Err(actual_refusal), Err(expected_refusal)) => {
            assert_eq!(actual_refusal, expected_refusal);
            assert_work_bounds::<N>(actual_refusal.work, arrivals, moves);
        }
        _ => panic!("production result differs from independent oracle"),
    }
    actual
}

fn coordinate_strategy() -> impl Strategy<Value = u16> {
    prop_oneof![Just(0u16), 0u16..=8, Just(u16::MAX)]
}

fn volume_strategy() -> impl Strategy<Value = u32> {
    prop_oneof![Just(0u32), Just(1u32), 2u32..=u32::MAX, Just(u32::MAX)]
}

fn birth_strategy() -> impl Strategy<Value = u64> {
    prop_oneof![Just(0u64), any::<u64>(), Just(u64::MAX)]
}

fn slot_strategy() -> impl Strategy<Value = Option<(u16, u16, u32, u64)>> {
    prop_oneof![
        2 => Just(None),
        8 => (coordinate_strategy(), coordinate_strategy(), volume_strategy(), birth_strategy())
            .prop_map(Some),
    ]
}

fn radius_strategy() -> impl Strategy<Value = u16> {
    prop_oneof![Just(0u16), 0u16..=5, Just(u16::MAX)]
}

#[test]
fn zero_and_one_slots_preserve_drops_and_prior_work() {
    let empty: [Option<Drop>; 0] = [];
    match assert_matches_oracle(empty, u16::MAX, 0, 7, 11) {
        Ok((drops, work)) => {
            assert!(drops.is_empty());
            assert_eq!(
                work,
                Work {
                    arrivals: 7,
                    moves: 11,
                    merges: 0,
                    pair_checks: 0,
                }
            );
        }
        Err(_) => panic!("an empty traversal cannot refuse"),
    }

    let single = [Some(drop_at(u16::MAX, 0, 0, u64::MAX))];
    match assert_matches_oracle(single, 0, 0, 13, 17) {
        Ok((drops, work)) => {
            assert!(drops == single);
            assert_eq!(work.arrivals, 13);
            assert_eq!(work.moves, 17);
            assert_eq!(work.merges, 0);
            assert_eq!(work.pair_checks, 0);
        }
        Err(_) => panic!("a single slot has no pair to refuse"),
    }
}

#[test]
fn holes_are_skipped_and_only_live_pairs_are_charged() {
    let drops = [
        Some(drop_at(4, 9, 3, 50)),
        None,
        Some(drop_at(5, 9, 7, 10)),
        None,
        None,
        Some(drop_at(30, 9, 11, 0)),
    ];
    match assert_matches_oracle(drops, 1, 4, 2, 6) {
        Ok((after, work)) => {
            assert!(after[0].is_some());
            assert!(after[1].is_none());
            assert!(after[2].is_none());
            assert!(after[3].is_none());
            assert!(after[4].is_none());
            assert!(after[5].is_some());
            assert_eq!(work.merges, 1);
            assert_eq!(work.pair_checks, 2);
        }
        Err(_) => panic!("the sparse traversal has merge allowance"),
    }
}

#[test]
fn radius_zero_merges_coincident_centres_inclusively() {
    let drops = [
        Some(drop_at(17, 23, 8, u64::MAX)),
        Some(drop_at(17, 23, 0, 0)),
    ];
    match assert_matches_oracle(drops, 0, 1, 3, 5) {
        Ok((after, work)) => {
            let merged = after[0].expect("left slot remains the merge anchor");
            assert_eq!(merged.cell(), (17, 23));
            assert_eq!(merged.volume_nl(), 8);
            assert_eq!(merged.born(), Tick(0));
            assert!(after[1].is_none());
            assert_eq!(work.merges, 1);
            assert_eq!(work.pair_checks, 1);
        }
        Err(_) => panic!("coincident centres fit the one-merge allowance"),
    }
}

#[test]
fn traversal_order_keeps_the_left_anchor_through_a_merge_chain() {
    let drops = [
        Some(drop_at(1, 4, 10, u64::MAX)),
        Some(drop_at(0, 4, 20, 45)),
        Some(drop_at(2, 4, 30, 0)),
        Some(drop_at(3, 4, 40, 7)),
    ];
    match assert_matches_oracle(drops, 1, 3, 4, 9) {
        Ok((after, work)) => {
            let anchor = after[0].expect("first slot is retained through the chain");
            assert_eq!(anchor.cell(), (1, 4));
            assert_eq!(anchor.volume_nl(), 60);
            assert_eq!(anchor.born(), Tick(0));
            assert!(after[1].is_none());
            assert!(after[2].is_none());
            assert_eq!(after[3].unwrap().cell(), (3, 4));
            assert_eq!(work.merges, 2);
            assert_eq!(work.pair_checks, 3);
        }
        Err(_) => panic!("the chain fits the merge allowance"),
    }
}

#[test]
fn sixty_four_separated_drops_charge_all_2016_pairs() {
    let drops: [Option<Drop>; 64] =
        core::array::from_fn(|x| Some(drop_at(x as u16, 0, 1, x as u64)));
    match assert_matches_oracle(drops, 0, 63, 64, 64) {
        Ok((after, work)) => {
            assert!(after == drops);
            assert_eq!(work.pair_checks, 2016);
            assert_eq!(work.merges, 0);
        }
        Err(_) => panic!("separated drops cannot refuse coalescence"),
    }
}

#[test]
fn merge_budget_refusal_retains_prior_merge_and_pair_debits() {
    let drops = [
        Some(drop_at(8, 8, 2, 20)),
        Some(drop_at(8, 8, 3, 10)),
        Some(drop_at(8, 8, 4, 0)),
        Some(drop_at(40, 40, 5, 30)),
    ];
    match assert_matches_oracle(drops, 0, 1, 7, 11) {
        Err(refusal) => {
            assert_eq!(refusal.reason, RefusalReason::Merges);
            assert_eq!(
                refusal.work,
                Work {
                    arrivals: 7,
                    moves: 11,
                    merges: 1,
                    pair_checks: 2,
                }
            );
        }
        Ok(_) => panic!("the second contact exceeds the one-merge allowance"),
    }
}

#[test]
fn volume_overflow_after_a_merge_keeps_both_started_merge_debits() {
    let drops = [
        Some(drop_at(2, 2, 7, u64::MAX)),
        Some(drop_at(2, 2, 9, 40)),
        Some(drop_at(2, 2, u32::MAX, 0)),
    ];
    match assert_matches_oracle(drops, 0, 3, 12, 15) {
        Err(refusal) => {
            assert_eq!(refusal.reason, RefusalReason::VolumeOverflow);
            assert_eq!(
                refusal.work,
                Work {
                    arrivals: 12,
                    moves: 15,
                    merges: 2,
                    pair_checks: 2,
                }
            );
        }
        Ok(_) => panic!("adding the third volume must overflow after the first merge"),
    }
}

proptest! {
    #[test]
    fn sparse_slot_orders_match_the_independent_traversal_oracle(
        slots in prop::collection::vec(slot_strategy(), 8..=8),
        radius in radius_strategy(),
        merge_allowance in 0u32..=28,
        arrivals in any::<u32>(),
        moves in any::<u32>(),
    ) {
        let drops: [Option<Drop>; 8] = core::array::from_fn(|index| {
            slots[index].map(|(x, y, volume_nl, born)| drop_at(x, y, volume_nl, born))
        });
        let _ = assert_matches_oracle(drops, radius, merge_allowance, arrivals, moves);
    }
}
