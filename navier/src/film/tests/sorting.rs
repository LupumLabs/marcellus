use super::*;
use std::collections::BTreeMap;

type RawDrop = (u16, u16, u32, u64);
type OracleKey = (u8, u16, u16, u32, u64);

fn drop_at(x: u16, y: u16, volume_nl: u32, born: u64) -> Drop {
    Drop {
        x,
        y,
        volume_nl,
        born: Tick(born),
    }
}

fn fields(drop: Drop) -> RawDrop {
    (drop.x, drop.y, drop.volume_nl, drop.born.0)
}

fn raw_drops<const N: usize>(drops: &[Option<Drop>; N]) -> [Option<RawDrop>; N] {
    drops.map(|slot| slot.map(fields))
}

fn to_drops<const N: usize>(drops: [Option<RawDrop>; N]) -> [Option<Drop>; N] {
    drops.map(|slot| slot.map(|(x, y, volume, born)| drop_at(x, y, volume, born)))
}

fn oracle_key(slot: &Option<RawDrop>) -> OracleKey {
    match *slot {
        Some((x, y, volume, born)) => (0, y, x, volume, born),
        None => (1, 0, 0, 0, 0),
    }
}

/// Stable library sorting with an explicit None-last marker is independent of
/// the production scalar comparator and insertion traversal.
fn oracle_sorted<const N: usize>(drops: &[Option<Drop>; N]) -> [Option<RawDrop>; N] {
    let mut slots = raw_drops(drops).to_vec();
    slots.sort_by_key(oracle_key);
    slots
        .try_into()
        .expect("sorting preserves the fixed slot count")
}

fn occurrences<const N: usize>(drops: &[Option<Drop>; N]) -> BTreeMap<RawDrop, usize> {
    let mut counts = BTreeMap::new();
    for drop in drops.iter().flatten() {
        *counts.entry(fields(*drop)).or_insert(0) += 1;
    }
    counts
}

fn births<const N: usize>(drops: &[Option<Drop>; N]) -> BTreeMap<u64, usize> {
    let mut counts = BTreeMap::new();
    for drop in drops.iter().flatten() {
        *counts.entry(drop.born.0).or_insert(0) += 1;
    }
    counts
}

fn total_volume<const N: usize>(drops: &[Option<Drop>; N]) -> u64 {
    drops
        .iter()
        .flatten()
        .map(|drop| u64::from(drop.volume_nl))
        .sum()
}

fn assert_matches_oracle<const N: usize>(mut drops: [Option<Drop>; N]) -> [Option<Drop>; N] {
    let before = drops;
    let expected = oracle_sorted(&before);
    sort(&mut drops);
    let actual = raw_drops(&drops);

    assert_eq!(
        actual, expected,
        "full slot array differs from stable oracle"
    );
    assert!(
        actual
            .windows(2)
            .all(|pair| oracle_key(&pair[0]) <= oracle_key(&pair[1])),
        "slots are not in canonical lexicographic order"
    );
    assert_eq!(
        occurrences(&drops),
        occurrences(&before),
        "sorting changed full drop fields or multiplicities"
    );
    assert_eq!(births(&drops), births(&before), "birth ticks changed");
    assert_eq!(
        total_volume(&drops),
        total_volume(&before),
        "amount changed"
    );

    let live_count = before.iter().flatten().count();
    assert!(drops[..live_count].iter().all(Option::is_some));
    assert!(drops[live_count..].iter().all(Option::is_none));

    let sorted = drops;
    sort(&mut drops);
    assert_eq!(
        raw_drops(&drops),
        raw_drops(&sorted),
        "canonical sorting is not idempotent"
    );
    drops
}

fn coordinate_strategy() -> impl Strategy<Value = u16> {
    prop_oneof![Just(0u16), Just(u16::MAX), 0u16..=3, any::<u16>()]
}

fn volume_strategy() -> impl Strategy<Value = u32> {
    prop_oneof![Just(0u32), Just(u32::MAX), 0u32..=3, any::<u32>()]
}

fn birth_strategy() -> impl Strategy<Value = u64> {
    prop_oneof![Just(0u64), Just(u64::MAX), 0u64..=3, any::<u64>()]
}

fn raw_drop_strategy() -> impl Strategy<Value = RawDrop> {
    (
        coordinate_strategy(),
        coordinate_strategy(),
        volume_strategy(),
        birth_strategy(),
    )
}

fn slot_strategy() -> impl Strategy<Value = Option<RawDrop>> {
    prop_oneof![3 => Just(None), 7 => raw_drop_strategy().prop_map(Some)]
}

fn slots_strategy<const N: usize>() -> impl Strategy<Value = [Option<RawDrop>; N]> {
    prop::collection::vec(slot_strategy(), N..=N).prop_map(|slots| {
        slots
            .try_into()
            .expect("generated slots have the requested length")
    })
}

#[test]
fn zero_slots_are_empty_and_idempotent() {
    let drops: [Option<Drop>; 0] = [];
    assert!(assert_matches_oracle(drops).is_empty());
}

#[test]
fn one_slot_preserves_a_hole_or_all_extreme_drop_fields() {
    assert!(assert_matches_oracle([None])[0].is_none());
    for x in [0, u16::MAX] {
        for y in [0, u16::MAX] {
            for volume in [0, u32::MAX] {
                for born in [0, u64::MAX] {
                    let drops = [Some(drop_at(x, y, volume, born))];
                    assert_eq!(raw_drops(&assert_matches_oracle(drops)), raw_drops(&drops));
                }
            }
        }
    }
}

#[test]
fn lexicographic_order_prioritizes_y_x_volume_then_birth() {
    let expected = [
        Some(drop_at(u16::MAX, 0, u32::MAX, u64::MAX)),
        Some(drop_at(0, 1, u32::MAX, u64::MAX)),
        Some(drop_at(1, 1, 0, u64::MAX)),
        Some(drop_at(1, 1, 1, 0)),
        Some(drop_at(1, 1, 1, 1)),
        Some(drop_at(1, 1, 1, u64::MAX)),
        Some(drop_at(1, 1, u32::MAX, 0)),
        Some(drop_at(0, u16::MAX, 0, 0)),
        None,
        None,
    ];
    let mut drops = expected;
    drops.reverse();
    assert_eq!(
        raw_drops(&assert_matches_oracle(drops)),
        raw_drops(&expected)
    );
}

#[test]
fn full_scalar_ties_are_strict_and_preserve_the_full_array() {
    // Every Drop field participates in the key, so identical keys have no
    // separate observable payload. Check strictness directly as well.
    for drop in [
        drop_at(0, 0, 0, 0),
        drop_at(u16::MAX, u16::MAX, u32::MAX, u64::MAX),
    ] {
        assert!(!before(Some(drop), Some(drop)));
        let drops = [Some(drop); 64];
        assert_eq!(raw_drops(&assert_matches_oracle(drops)), raw_drops(&drops));
    }
    assert!(!before(None, None));
}

#[test]
fn sixty_four_reverse_keys_preserve_every_field_and_birth() {
    let expected: [Option<Drop>; 64] = core::array::from_fn(|index| {
        let index = u16::try_from(index).expect("slot index fits u16");
        Some(drop_at(
            u16::MAX - index,
            index,
            u32::MAX - u32::from(index),
            u64::MAX - u64::from(index),
        ))
    });
    let mut drops = expected;
    drops.reverse();
    assert_eq!(
        raw_drops(&assert_matches_oracle(drops)),
        raw_drops(&expected)
    );
}

#[test]
fn sixty_four_holes_compact_to_the_tail_and_preserve_live_occurrences() {
    let drops: [Option<Drop>; 64] = core::array::from_fn(|index| {
        if index % 3 == 0 {
            None
        } else {
            let index = u16::try_from(index).expect("slot index fits u16");
            Some(drop_at(
                index,
                63 - index,
                u32::from(index % 2),
                u64::MAX - u64::from(index),
            ))
        }
    });
    let after = assert_matches_oracle(drops);
    assert!(after[..42].iter().all(Option::is_some));
    assert!(after[42..].iter().all(Option::is_none));

    let holes = [None; 64];
    assert_eq!(raw_drops(&assert_matches_oracle(holes)), raw_drops(&holes));
}

#[test]
fn sixty_four_duplicate_keys_retain_all_multiplicities() {
    let keys = [
        drop_at(7, 11, u32::MAX, u64::MAX),
        drop_at(7, 11, 0, u64::MAX),
        drop_at(7, 11, u32::MAX, 0),
        drop_at(7, 11, 0, 0),
    ];
    let drops: [Option<Drop>; 64] = core::array::from_fn(|index| Some(keys[index % 4]));
    let expected: [Option<Drop>; 64] =
        core::array::from_fn(|index| Some(keys[[3, 1, 2, 0][index / 16]]));
    assert_eq!(
        raw_drops(&assert_matches_oracle(drops)),
        raw_drops(&expected)
    );
}

#[test]
fn sixty_four_extreme_scalars_sort_without_domain_premises() {
    let extreme_drop = |rank: usize| {
        drop_at(
            [0, u16::MAX][(rank >> 2) & 1],
            [0, u16::MAX][(rank >> 3) & 1],
            [0, u32::MAX][(rank >> 1) & 1],
            [0, u64::MAX][rank & 1],
        )
    };
    let drops: [Option<Drop>; 64] =
        core::array::from_fn(|index| Some(extreme_drop(15 - index % 16)));
    let expected: [Option<Drop>; 64] = core::array::from_fn(|index| Some(extreme_drop(index / 4)));
    let after = assert_matches_oracle(drops);
    assert_eq!(raw_drops(&after), raw_drops(&expected));
    assert_eq!(total_volume(&after), 32 * u64::from(u32::MAX));
}

proptest! {
    #![proptest_config(ProptestConfig { failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn arbitrary_sparse_scalar_slots_match_the_stable_oracle(
        slots in slots_strategy::<8>(),
    ) {
        let _ = assert_matches_oracle(to_drops(slots));
    }

    #[test]
    fn maximum_capacity_arbitrary_scalar_slots_match_the_stable_oracle(
        slots in slots_strategy::<64>(),
    ) {
        let _ = assert_matches_oracle(to_drops(slots));
    }

    #[test]
    fn maximum_capacity_shared_key_prefixes_and_full_ties_match_the_stable_oracle(
        slots in slots_strategy::<64>(),
        shared in raw_drop_strategy(),
    ) {
        let shared_drop = drop_at(shared.0, shared.1, shared.2, shared.3);
        prop_assert!(!before(Some(shared_drop), Some(shared_drop)));
        for prefix_len in 1..=4 {
            let tied = slots.map(|slot| slot.map(|(x, _, volume, born)| match prefix_len {
                1 => (x, shared.1, volume, born),
                2 => (shared.0, shared.1, volume, born),
                3 => (shared.0, shared.1, shared.2, born),
                _ => shared,
            }));
            let _ = assert_matches_oracle(to_drops(tied));
        }
    }
}
