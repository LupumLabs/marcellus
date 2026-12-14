use super::super::arrivals as film_arrivals;
use super::*;

type RawDrop = (u16, u16, u32, u64);
type ArrivalOutcome<const N: usize> = Result<([Option<Drop>; N], u64, Work), Refusal>;

fn drop_at(x: u16, y: u16, volume_nl: u32, born: u64) -> Drop {
    Drop {
        x,
        y,
        volume_nl,
        born: Tick(born),
    }
}

fn raw_drop(drop: Option<Drop>) -> Option<RawDrop> {
    drop.map(|drop| (drop.x, drop.y, drop.volume_nl, drop.born.0))
}

fn raw_drops<const N: usize>(drops: &[Option<Drop>; N]) -> [Option<RawDrop>; N] {
    drops.map(raw_drop)
}

fn to_drops<const N: usize>(drops: [Option<RawDrop>; N]) -> [Option<Drop>; N] {
    drops.map(|slot| slot.map(|(x, y, volume, born)| drop_at(x, y, volume, born)))
}

fn total_volume<const N: usize>(drops: &[Option<Drop>; N]) -> u64 {
    drops
        .iter()
        .flatten()
        .map(|drop| u64::from(drop.volume_nl))
        .sum()
}

fn rain_law(rain: Rain) -> FilmLaw {
    let mut config = law(0, 0, 1, 0, 0, 0);
    config.rain = rain;
    config
}

fn source_with_history<const N: usize>(pane: Pane, rain: Rain) -> DropRegister<N> {
    let mut source = DropRegister::new(pane, rain_law(rain)).unwrap();
    source.state.drops[0] = Some(drop_at(0, 0, 11, 0));
    source.state.tick = Some(Tick(0));
    source.state.ledger = Ledger {
        arrived: 19,
        runoff: 3,
        evaporated: 5,
    };
    source
}

/// Encode all 28 version-one bytes before hashing. Decimal constants and a
/// separate four-word stream avoid the production hash and rain helpers.
fn oracle_words(seed: Seed, tick: Tick, index: u32) -> [u64; 4] {
    let mut bytes = [0u8; 28];
    bytes[..8].copy_from_slice(b"NVRAIN01");
    bytes[8..16].copy_from_slice(&seed.0.to_le_bytes());
    bytes[16..24].copy_from_slice(&tick.0.to_le_bytes());
    bytes[24..].copy_from_slice(&index.to_le_bytes());
    let mut state = bytes
        .into_iter()
        .fold(14_695_981_039_346_656_037u64, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(1_099_511_628_211)
        });

    core::array::from_fn(|_| {
        state = state.wrapping_add(11_400_714_819_323_198_485);
        let first = (state ^ (state >> 30)).wrapping_mul(13_787_848_793_156_543_929);
        let second = (first ^ (first >> 27)).wrapping_mul(10_723_151_780_598_845_931);
        second ^ (second >> 31)
    })
}

fn oracle_rain(pane: Pane, rain: Rain, seed: Seed, tick: Tick, index: u32) -> Option<Drop> {
    if index >= u32::from(rain.attempts) {
        return None;
    }
    let [chance, x, y, volume] = oracle_words(seed, tick, index);
    if chance % 1000 >= u64::from(rain.chance_permille) {
        return None;
    }
    let width = u64::from(rain.max_volume_nl) - u64::from(rain.min_volume_nl) + 1;
    Some(drop_at(
        (x % u64::from(pane.cols)) as u16,
        (y % u64::from(pane.rows)) as u16,
        (u64::from(rain.min_volume_nl) + volume % width) as u32,
        tick.0,
    ))
}

/// Independent model of the historical iterator-first-free traversal.
fn oracle_evaluate<const N: usize>(
    mut drops: [Option<Drop>; N],
    pane: Pane,
    rain: Rain,
    seed: Seed,
    tick: Tick,
    arrival_allowance: u32,
    moves: u32,
) -> ArrivalOutcome<N> {
    let mut work = Work {
        moves,
        ..Work::default()
    };
    let mut arrived_nl = 0u64;
    for index in 0..u32::from(rain.attempts) {
        let Some(drop) = oracle_rain(pane, rain, seed, tick, index) else {
            continue;
        };
        if work.arrivals == arrival_allowance {
            return Err(Refusal {
                reason: RefusalReason::Arrivals,
                work,
            });
        }
        work.arrivals += 1;
        let Some(slot) = drops.iter_mut().find(|slot| slot.is_none()) else {
            return Err(Refusal {
                reason: RefusalReason::Capacity,
                work,
            });
        };
        *slot = Some(drop);
        arrived_nl += u64::from(drop.volume_nl);
    }
    Ok((drops, arrived_nl, work))
}

fn assert_work_bounds(work: Work, rain: Rain, arrival_allowance: u32, moves: u32) {
    assert!(work.arrivals <= u32::from(rain.attempts));
    assert!(work.arrivals <= arrival_allowance);
    assert_eq!(work.moves, moves);
    assert_eq!(work.merges, 0);
    assert_eq!(work.pair_checks, 0);
}

fn assert_matches_oracle<const N: usize>(
    drops: [Option<Drop>; N],
    source: &DropRegister<N>,
    seed: Seed,
    tick: Tick,
    arrival_allowance: u32,
    moves: u32,
) -> ArrivalOutcome<N> {
    let checkpoint = source.checkpoint();
    let state = source.state;
    let pane = source.pane;
    let law = source.law;
    let expected = oracle_evaluate(drops, pane, law.rain, seed, tick, arrival_allowance, moves);
    let actual = film_arrivals::evaluate(drops, source, seed, tick, arrival_allowance, moves)
        .map(|arrived| (arrived.drops, arrived.arrived_nl, arrived.work));

    assert!(
        source.checkpoint() == checkpoint,
        "arrival phase changed the source checkpoint"
    );
    assert!(
        source.state == state,
        "arrival phase changed source slots or ledger"
    );
    assert_eq!(source.pane, pane);
    assert_eq!(source.law, law);
    match (&actual, &expected) {
        (
            Ok((actual_drops, actual_amount, actual_work)),
            Ok((expected_drops, expected_amount, expected_work)),
        ) => {
            assert_eq!(raw_drops(actual_drops), raw_drops(expected_drops));
            assert_eq!(actual_amount, expected_amount);
            assert_eq!(actual_work, expected_work);
            assert_work_bounds(*actual_work, law.rain, arrival_allowance, moves);
            assert_eq!(
                total_volume(&drops) + actual_amount,
                total_volume(actual_drops)
            );
            for (before, after) in drops.iter().zip(actual_drops) {
                if before.is_some() {
                    assert_eq!(
                        raw_drop(*before),
                        raw_drop(*after),
                        "arrival phase replaced a resident slot"
                    );
                }
            }
        }
        (Err(actual_refusal), Err(expected_refusal)) => {
            assert_eq!(actual_refusal, expected_refusal);
            assert_work_bounds(actual_refusal.work, law.rain, arrival_allowance, moves);
        }
        _ => panic!("arrival phase differs from the independent oracle"),
    }
    actual
}

fn pane_strategy() -> impl Strategy<Value = Pane> {
    let dimensions = prop_oneof![
        Just((1u16, 1u16)),
        Just((u16::MAX, u16::MAX)),
        (1u16..=u16::MAX, 1u16..=u16::MAX),
    ];
    dimensions.prop_flat_map(|(cols, rows)| {
        let extent = u32::from(cols.max(rows) - 1);
        let max_pitch = u32::from(u16::MAX)
            .checked_div(extent)
            .unwrap_or(u32::from(u16::MAX)) as u16;
        (Just(cols), Just(rows), 1u16..=max_pitch)
            .prop_map(|(cols, rows, pitch)| Pane::new(cols, rows, pitch).unwrap())
    })
}

fn counter_strategy() -> impl Strategy<Value = u64> {
    prop_oneof![Just(0u64), Just(u64::MAX), any::<u64>()]
}

fn positive_volume_strategy() -> impl Strategy<Value = u32> {
    prop_oneof![Just(1u32), Just(u32::MAX), 1u32..=u32::MAX]
}

fn rain_strategy() -> impl Strategy<Value = Rain> {
    (
        0u8..=64,
        prop_oneof![Just(0u16), Just(1000u16), 0u16..=1000],
        positive_volume_strategy(),
        positive_volume_strategy(),
    )
        .prop_map(|(attempts, chance, left, right)| {
            Rain::new(attempts, chance, left.min(right), left.max(right)).unwrap()
        })
}

fn raw_slot_strategy() -> impl Strategy<Value = Option<RawDrop>> {
    prop_oneof![
        3 => Just(None),
        7 => (
            prop_oneof![Just(0u16), Just(u16::MAX), any::<u16>()],
            prop_oneof![Just(0u16), Just(u16::MAX), any::<u16>()],
            prop_oneof![Just(0u32), positive_volume_strategy()],
            counter_strategy(),
        ).prop_map(Some),
    ]
}

fn slots_strategy<const N: usize>() -> impl Strategy<Value = [Option<RawDrop>; N]> {
    prop::collection::vec(raw_slot_strategy(), 0..=N).prop_map(|mut slots| {
        slots.resize(N, None);
        slots
            .try_into()
            .expect("resized slots have the requested length")
    })
}

fn allowance_strategy() -> impl Strategy<Value = u32> {
    prop_oneof![Just(0u32), Just(u32::MAX), 0u32..=64, any::<u32>()]
}

#[test]
fn version_one_rain_known_vectors_pin_byte_order_and_draw_order() {
    // Fixed values were generated independently from the 28-byte wire input.
    let vectors = [
        (0, 0, 0, 64, 64, 1, u32::MAX, 752, (16, 6, 3_376_841_234, 0)),
        (1, 9, 7, 257, 509, 17, 257, 191, (0, 62, 231, 9)),
        (
            u64::MAX,
            u64::MAX,
            63,
            u16::MAX,
            u16::MAX,
            1,
            u32::MAX,
            228,
            (30_584, 35_084, 1_991_456_300, u64::MAX),
        ),
        (
            0x0102_0304_0506_0708,
            0x8899_aabb_ccdd_eeff,
            17,
            11,
            7,
            3,
            19,
            874,
            (5, 3, 13, 0x8899_aabb_ccdd_eeff),
        ),
        (
            u64::MAX,
            0,
            0,
            1,
            1,
            u32::MAX,
            u32::MAX,
            989,
            (0, 0, u32::MAX, 0),
        ),
    ];
    for (seed, tick, index, cols, rows, min, max, score, expected) in vectors {
        let pane = Pane::new(cols, rows, 1).unwrap();
        let seed = Seed(seed);
        let tick = Tick(tick);
        for chance in [1000, score + 1, score] {
            let rain = Rain::new(64, chance, min, max).unwrap();
            let source = source_with_history::<64>(pane, rain);
            let expected = (chance > score).then_some(expected);
            assert_eq!(
                raw_drop(oracle_rain(pane, rain, seed, tick, index)),
                expected
            );
            assert_eq!(raw_drop(source.rain(seed, tick, index)), expected);
        }
    }
}

#[test]
fn zero_attempts_and_out_of_range_counters_produce_no_drop() {
    let pane = Pane::new(1, 1, u16::MAX).unwrap();
    for attempts in [0, 1, 64] {
        let rain = Rain::new(attempts, 1000, 1, u32::MAX).unwrap();
        let source = source_with_history::<1>(pane, rain);
        for index in [u32::from(attempts), 64, 65, u32::MAX] {
            assert!(source.rain(Seed(u64::MAX), Tick(u64::MAX), index).is_none());
            assert!(oracle_rain(pane, rain, Seed(u64::MAX), Tick(u64::MAX), index).is_none());
        }
    }
}

#[test]
fn zero_attempts_and_zero_chance_leave_a_full_candidate_uncharged() {
    let drops = [Some(drop_at(u16::MAX, u16::MAX, 0, u64::MAX)); 4];
    for rain in [
        Rain::new(0, 1000, 1, u32::MAX).unwrap(),
        Rain::new(64, 0, 1, u32::MAX).unwrap(),
    ] {
        let source = source_with_history::<4>(Pane::new(1, 1, 1).unwrap(), rain);
        let (after, arrived_nl, work) =
            assert_matches_oracle(drops, &source, Seed(u64::MAX), Tick(u64::MAX), 0, u32::MAX)
                .unwrap();
        assert_eq!(raw_drops(&after), raw_drops(&drops));
        assert_eq!(arrived_nl, 0);
        assert_eq!(
            work,
            Work {
                moves: u32::MAX,
                ..Work::default()
            }
        );
    }
}

#[test]
fn arrivals_fill_first_free_holes_in_counter_order_and_preserve_residents() {
    let rain = Rain::new(3, 1000, 17, 257).unwrap();
    let source = source_with_history::<6>(Pane::new(64, 64, 16).unwrap(), rain);
    let drops = [
        Some(drop_at(63, 63, 12, 1)),
        None,
        Some(drop_at(2, 3, 11, 2)),
        None,
        None,
        Some(drop_at(8, 9, 23, 3)),
    ];
    let seed = Seed(0x0102_0304_0506_0708);
    let tick = Tick(u64::MAX);
    let (after, arrived_nl, work) =
        assert_matches_oracle(drops, &source, seed, tick, 3, 19).unwrap();
    let mut expected_amount = 0;
    for (index, slot) in [1usize, 3, 4].into_iter().enumerate() {
        let expected = oracle_rain(source.pane, rain, seed, tick, index as u32).unwrap();
        assert_eq!(raw_drop(after[slot]), raw_drop(Some(expected)));
        assert_eq!(after[slot].unwrap().born(), tick);
        expected_amount += u64::from(expected.volume_nl());
    }
    assert_eq!(arrived_nl, expected_amount);
    assert_eq!(
        work,
        Work {
            arrivals: 3,
            moves: 19,
            ..Work::default()
        }
    );
}

#[test]
fn skipped_attempts_on_full_capacity_do_not_charge_or_refuse() {
    let drops = [Some(drop_at(0, 0, 9, 0))];
    // For seed and tick zero, the first five chance scores are all >= 500;
    // the sixth score is 194 and is the first produced drop.
    let source = source_with_history::<1>(
        Pane::new(1, 1, 1).unwrap(),
        Rain::new(5, 500, 1, 1).unwrap(),
    );
    let (after, arrived_nl, work) =
        assert_matches_oracle(drops, &source, Seed(0), Tick(0), 0, 7).unwrap();
    assert_eq!(raw_drops(&after), raw_drops(&drops));
    assert_eq!(arrived_nl, 0);
    assert_eq!(
        work,
        Work {
            moves: 7,
            ..Work::default()
        }
    );

    let source = source_with_history::<1>(source.pane, Rain::new(6, 500, 1, 1).unwrap());
    for (allowance, reason, arrivals) in [
        (0, RefusalReason::Arrivals, 0),
        (1, RefusalReason::Capacity, 1),
    ] {
        let refusal = assert_matches_oracle(drops, &source, Seed(0), Tick(0), allowance, 7)
            .err()
            .unwrap();
        assert_eq!(
            refusal,
            Refusal {
                reason,
                work: Work {
                    arrivals,
                    moves: 7,
                    ..Work::default()
                }
            }
        );
    }
}

#[test]
fn capacity_refusal_precedes_a_possible_merge_and_retains_the_arrival_charge() {
    let mut source = DropRegister::<1>::new(
        Pane::new(1, 1, 1).unwrap(),
        rain_law(Rain::new(1, 1000, 1, 1).unwrap()),
    )
    .unwrap();
    install(&mut source, &[(0, 0, 1)]);
    for (allowance, reason, arrivals) in [
        (0, RefusalReason::Arrivals, 0),
        (1, RefusalReason::Capacity, 1),
    ] {
        let refusal =
            assert_matches_oracle(source.state.drops, &source, Seed(0), Tick(1), allowance, 17)
                .err()
                .unwrap();
        assert_eq!(
            refusal,
            Refusal {
                reason,
                work: Work {
                    arrivals,
                    moves: 17,
                    ..Work::default()
                }
            }
        );
    }
    let before = source.checkpoint();
    let refusal = source
        .prepare(Tick(1), Seed(0), Wind { drift: 0 }, full())
        .err()
        .unwrap();
    assert_eq!(
        refusal,
        Refusal {
            reason: RefusalReason::Capacity,
            work: Work {
                arrivals: 1,
                ..Work::default()
            }
        }
    );
    assert!(source.checkpoint() == before);
}

#[test]
fn one_cell_inclusive_volume_span_reaches_both_endpoints() {
    let source = source_with_history::<64>(
        Pane::new(1, 1, u16::MAX).unwrap(),
        Rain::new(64, 1000, 7, 8).unwrap(),
    );
    let (after, _, work) =
        assert_matches_oracle([None; 64], &source, Seed(0), Tick(0), 64, 0).unwrap();
    assert!(after.iter().all(|slot| slot.unwrap().cell() == (0, 0)));
    assert!(after.iter().any(|slot| slot.unwrap().volume_nl() == 7));
    assert!(after.iter().any(|slot| slot.unwrap().volume_nl() == 8));
    assert_eq!(work.arrivals, 64);
}

#[test]
fn maximum_pane_and_volume_span_handle_extreme_counters() {
    let source = source_with_history::<64>(
        Pane::new(u16::MAX, u16::MAX, 1).unwrap(),
        Rain::new(64, 1000, 1, u32::MAX).unwrap(),
    );
    let tick = Tick(u64::MAX);
    let (after, arrived_nl, work) = assert_matches_oracle(
        [None; 64],
        &source,
        Seed(u64::MAX),
        tick,
        u32::MAX,
        u32::MAX,
    )
    .unwrap();
    assert_eq!(
        raw_drop(after[63]),
        Some((30_584, 35_084, 1_991_456_300, u64::MAX))
    );
    for drop in after.iter().flatten() {
        assert!(drop.x < u16::MAX && drop.y < u16::MAX);
        assert!(drop.volume_nl() != 0);
        assert_eq!(drop.born(), tick);
    }
    assert_eq!(arrived_nl, total_volume(&after));
    assert_eq!(
        work,
        Work {
            arrivals: 64,
            moves: u32::MAX,
            ..Work::default()
        }
    );
}

#[test]
fn sixty_four_maximum_volumes_use_wide_accounting_and_the_final_unaffordable_arrival_refuses() {
    let source = source_with_history::<64>(
        Pane::new(1, 1, 1).unwrap(),
        Rain::new(64, 1000, u32::MAX, u32::MAX).unwrap(),
    );
    let (after, arrived_nl, work) =
        assert_matches_oracle([None; 64], &source, Seed(u64::MAX), Tick(u64::MAX), 64, 29).unwrap();
    assert!(
        after
            .iter()
            .all(|slot| raw_drop(*slot) == Some((0, 0, u32::MAX, u64::MAX)))
    );
    assert_eq!(arrived_nl, 64 * u64::from(u32::MAX));
    assert_eq!(
        work,
        Work {
            arrivals: 64,
            moves: 29,
            ..Work::default()
        }
    );

    let refusal =
        assert_matches_oracle([None; 64], &source, Seed(u64::MAX), Tick(u64::MAX), 63, 29)
            .err()
            .unwrap();
    assert_eq!(
        refusal,
        Refusal {
            reason: RefusalReason::Arrivals,
            work: Work {
                arrivals: 63,
                moves: 29,
                ..Work::default()
            }
        }
    );
}

#[test]
fn public_prepare_preserves_source_on_late_arrival_refusal_and_cancellation() {
    let mut source = register::<4>(law(2, 1000, 5, 1, 0, 0));
    install(&mut source, &[(1, 1, 20)]);
    let before = source.checkpoint();
    let refusal = source
        .prepare(
            Tick(1),
            Seed(1),
            Wind { drift: 0 },
            Budget {
                arrivals: 1,
                ..full()
            },
        )
        .err()
        .unwrap();
    assert_eq!(
        refusal,
        Refusal {
            reason: RefusalReason::Arrivals,
            work: Work {
                arrivals: 1,
                moves: 1,
                ..Work::default()
            }
        }
    );
    assert!(source.checkpoint() == before);
    {
        let pending = source
            .prepare(Tick(1), Seed(1), Wind { drift: 0 }, full())
            .unwrap();
        assert_eq!(pending.receipt.arrived_nl(), 10);
        assert_eq!(pending.receipt.work().arrivals, 2);
        assert_eq!(pending.receipt.work().moves, 1);
    }
    assert!(source.checkpoint() == before);
    let receipt = DropRegister::commit(
        source
            .prepare(Tick(1), Seed(1), Wind { drift: 0 }, full())
            .unwrap(),
    );
    assert_eq!(receipt.arrived_nl(), 10);
    assert_eq!(receipt.on_pane_nl(), 30);
    assert_eq!(source.last_tick(), Some(Tick(1)));
}

proptest! {
    #![proptest_config(ProptestConfig { failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn bounded_rain_panes_budgets_and_arbitrary_sparse_slots_match_the_oracle(
        (slots, pane, rain, seed, tick, allowance, moves) in (
            slots_strategy::<8>(), pane_strategy(), rain_strategy(),
            counter_strategy(), counter_strategy(), allowance_strategy(), any::<u32>(),
        )
    ) {
        let source = source_with_history::<8>(pane, rain);
        let _ = assert_matches_oracle(to_drops(slots), &source, Seed(seed), Tick(tick), allowance, moves);
    }

    #[test]
    fn maximum_capacity_arbitrary_slots_match_the_oracle(
        (slots, pane, rain, seed, tick, allowance, moves) in (
            slots_strategy::<64>(), pane_strategy(), rain_strategy(),
            counter_strategy(), counter_strategy(), allowance_strategy(), any::<u32>(),
        )
    ) {
        let source = source_with_history::<64>(pane, rain);
        let _ = assert_matches_oracle(to_drops(slots), &source, Seed(seed), Tick(tick), allowance, moves);
    }

    #[test]
    fn public_rain_matches_independent_wire_hash_for_arbitrary_counters(
        (pane, rain, seed, tick, index) in (
            pane_strategy(), rain_strategy(), counter_strategy(), counter_strategy(),
            prop_oneof![0u32..=64, Just(u32::MAX), any::<u32>()],
        )
    ) {
        let source = source_with_history::<1>(pane, rain);
        let before = source.checkpoint();
        prop_assert_eq!(
            raw_drop(source.rain(Seed(seed), Tick(tick), index)),
            raw_drop(oracle_rain(pane, rain, Seed(seed), Tick(tick), index)),
        );
        prop_assert!(source.checkpoint() == before);
    }
}
