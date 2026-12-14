use super::super::advance as film_advance;
use super::*;

type RawDrop = (u16, u16, u32, u64);

fn drop_at(x: u16, y: u16, volume_nl: u32, born: u64) -> Drop {
    Drop {
        x,
        y,
        volume_nl,
        born: Tick(born),
    }
}

fn movement_law(critical: u32, evaporation: u32, speeds: [u16; 8], edges: [u32; 7]) -> FilmLaw {
    let mut max_volume_nl = 0;
    let bands = core::array::from_fn(|index| {
        max_volume_nl = if index == 7 {
            u32::MAX
        } else {
            max_volume_nl + edges[index]
        };
        VolumeBand {
            max_volume_nl,
            slide_cells_per_tick: speeds[index],
            radius: 1,
            contact_permille: 500,
        }
    });
    FilmLaw::new(
        critical,
        bands,
        0,
        evaporation,
        Rain::new(0, 0, 1, 1).unwrap(),
    )
    .unwrap()
}

fn simple_law(critical: u32, evaporation: u32, speeds: [u16; 8]) -> FilmLaw {
    movement_law(critical, evaporation, speeds, [10, 10, 10, 10, 10, 10, 10])
}

fn pane(cols: u16, rows: u16) -> Pane {
    Pane::new(cols, rows, 1).unwrap()
}

fn raw_drops<const N: usize>(drops: &[Option<Drop>; N]) -> [Option<RawDrop>; N] {
    drops.map(|slot| slot.map(|drop| (drop.x, drop.y, drop.volume_nl, drop.born.0)))
}

fn to_drops<const N: usize>(drops: [Option<RawDrop>; N]) -> [Option<Drop>; N] {
    drops.map(|slot| slot.map(|(x, y, volume_nl, born)| drop_at(x, y, volume_nl, born)))
}

fn total_volume<const N: usize>(drops: &[Option<Drop>; N]) -> u64 {
    drops
        .iter()
        .flatten()
        .map(|drop| u64::from(drop.volume_nl))
        .sum()
}

struct OracleAdvanced<const N: usize> {
    drops: [Option<Drop>; N],
    runoff_nl: u64,
    evaporated_nl: u64,
    work: Work,
}

/// Independent model of the former slot traversal. Band selection is a local
/// inclusive scan; it does not call `FilmLaw::band` or the production helper.
fn oracle_evaluate<const N: usize>(
    mut drops: [Option<Drop>; N],
    pane: Pane,
    law: FilmLaw,
    wind: Wind,
    move_allowance: u32,
) -> Result<OracleAdvanced<N>, Refusal> {
    let mut runoff_nl = 0u64;
    let mut evaporated_nl = 0u64;
    let mut work = Work::default();

    for slot in &mut drops {
        let Some(mut drop) = *slot else {
            continue;
        };

        let loss = drop.volume_nl.min(law.evaporation_nl_per_tick);
        evaporated_nl += u64::from(loss);
        drop.volume_nl -= loss;
        if drop.volume_nl == 0 {
            *slot = None;
            continue;
        }

        if drop.volume_nl >= law.critical_nl {
            let mut speed = law.bands[7].slide_cells_per_tick;
            for band in law.bands {
                if drop.volume_nl <= band.max_volume_nl {
                    speed = band.slide_cells_per_tick;
                    break;
                }
            }

            if speed != 0 || wind.drift != 0 {
                if work.moves == move_allowance {
                    return Err(Refusal {
                        reason: RefusalReason::Moves,
                        work,
                    });
                }
                work.moves += 1;

                let x = i64::from(drop.x) + i64::from(wind.drift);
                let y = i64::from(drop.y) + i64::from(speed);
                if x < 0 || x >= i64::from(pane.cols) || y < 0 || y >= i64::from(pane.rows) {
                    runoff_nl += u64::from(drop.volume_nl);
                    *slot = None;
                    continue;
                }
                drop.x = x as u16;
                drop.y = y as u16;
            }
        }

        *slot = Some(drop);
    }

    Ok(OracleAdvanced {
        drops,
        runoff_nl,
        evaporated_nl,
        work,
    })
}

fn assert_matches_oracle<const N: usize>(
    drops: [Option<Drop>; N],
    pane: Pane,
    law: FilmLaw,
    wind: Wind,
    move_allowance: u32,
) {
    let expected = oracle_evaluate(drops, pane, law, wind, move_allowance);
    let actual = film_advance::evaluate(drops, pane, law, wind, move_allowance);

    match (actual, expected) {
        (Ok(actual), Ok(expected)) => {
            assert!(
                actual.drops == expected.drops,
                "slot arrays differ: actual {:?}, expected {:?}",
                raw_drops(&actual.drops),
                raw_drops(&expected.drops)
            );
            assert_eq!(actual.runoff_nl, expected.runoff_nl);
            assert_eq!(actual.evaporated_nl, expected.evaporated_nl);
            assert_eq!(actual.work, expected.work);
            assert_eq!(
                total_volume(&drops),
                total_volume(&actual.drops) + actual.runoff_nl + actual.evaporated_nl,
                "successful movement must conserve input volume"
            );
        }
        (Err(actual), Err(expected)) => assert_eq!(actual, expected),
        (Ok(_), Err(_)) => panic!("production helper succeeded while oracle refused"),
        (Err(_), Ok(_)) => panic!("production helper refused while oracle succeeded"),
    }
}

fn raw_drop_strategy() -> impl Strategy<Value = Option<RawDrop>> {
    let coordinate = prop_oneof![Just(0u16), Just(u16::MAX), any::<u16>()];
    let volume = prop_oneof![Just(0u32), Just(1u32), Just(u32::MAX), any::<u32>()];
    prop_oneof![
        3 => Just(None),
        7 => (coordinate.clone(), coordinate, volume, any::<u64>()).prop_map(Some),
    ]
}

fn drops_strategy() -> impl Strategy<Value = [Option<RawDrop>; 8]> {
    prop::collection::vec(raw_drop_strategy(), 0..=8).prop_map(|mut drops| {
        drops.resize(8, None);
        drops
            .try_into()
            .expect("resized slot vector has eight entries")
    })
}

fn law_strategy() -> impl Strategy<Value = FilmLaw> {
    (
        1u32..=u32::MAX,
        any::<u32>(),
        any::<[u16; 8]>(),
        prop::collection::vec(1u32..=1_000_000, 7),
    )
        .prop_map(|(critical, evaporation, speeds, increments)| {
            movement_law(
                critical,
                evaporation,
                speeds,
                increments
                    .try_into()
                    .expect("strategy emits seven increments"),
            )
        })
}

fn move_allowance_strategy() -> impl Strategy<Value = u32> {
    prop_oneof![Just(0u32), 0u32..=8, Just(u32::MAX)]
}

#[test]
fn zero_and_one_slot_arrays_are_supported() {
    let law = simple_law(1, 0, [2; 8]);
    let empty: [Option<Drop>; 0] = [];
    assert_matches_oracle(empty, pane(4, 4), law, Wind { drift: 0 }, 0);
    let advanced = film_advance::evaluate(empty, pane(4, 4), law, Wind { drift: 0 }, 0).unwrap();
    assert!(advanced.drops.is_empty());
    assert_eq!(advanced.runoff_nl, 0);
    assert_eq!(advanced.evaporated_nl, 0);
    assert_eq!(advanced.work, Work::default());

    let single = [Some(drop_at(u16::MAX, 0, 0, u64::MAX))];
    assert_matches_oracle(single, pane(1, 1), law, Wind { drift: 0 }, 0);
    let advanced = film_advance::evaluate(single, pane(1, 1), law, Wind { drift: 0 }, 0).unwrap();
    assert!(advanced.drops[0].is_none());
    assert_eq!(advanced.work, Work::default());
    assert_eq!(advanced.runoff_nl, 0);
    assert_eq!(advanced.evaporated_nl, 0);
}

#[test]
fn sparse_holes_and_zero_volume_slots_are_preserved_or_removed_in_place() {
    let drops = [
        Some(drop_at(2, 2, 0, u64::MAX)),
        None,
        Some(drop_at(3, 3, 12, 0)),
        None,
        Some(drop_at(7, 7, 10, 9)),
    ];
    let law = simple_law(1, 0, [1; 8]);
    assert_matches_oracle(drops, pane(8, 8), law, Wind { drift: 0 }, 2);
    let advanced = film_advance::evaluate(drops, pane(8, 8), law, Wind { drift: 0 }, 2).unwrap();
    assert!(advanced.drops[0].is_none());
    assert!(advanced.drops[1].is_none());
    assert_eq!(advanced.drops[2].unwrap().cell(), (3, 4));
    assert!(advanced.drops[3].is_none());
    assert!(advanced.drops[4].is_none());
    assert_eq!(advanced.runoff_nl, 10);
    assert_eq!(advanced.work.moves, 2);
}

#[test]
fn evaporation_precedes_depletion_criticality_and_band_selection() {
    let law = simple_law(10, 2, [1, 9, 3, 4, 5, 6, 7, 8]);
    let drops = [
        Some(drop_at(1, 1, 12, 11)), // 10 remains: inclusive first-band speed is 1.
        Some(drop_at(2, 1, 11, 12)), // 9 remains: critical threshold is not reached.
        Some(drop_at(3, 1, 2, 13)),  // Depleted before motion and spends no move.
        None,
    ];
    assert_matches_oracle(drops, pane(20, 20), law, Wind { drift: 0 }, 1);
    let advanced = film_advance::evaluate(drops, pane(20, 20), law, Wind { drift: 0 }, 1).unwrap();
    assert_eq!(advanced.drops[0].unwrap().cell(), (1, 2));
    assert_eq!(advanced.drops[0].unwrap().volume_nl(), 10);
    assert_eq!(advanced.drops[1].unwrap().cell(), (2, 1));
    assert!(advanced.drops[2].is_none());
    assert_eq!(advanced.evaporated_nl, 6);
    assert_eq!(advanced.work.moves, 1);
}

#[test]
fn inclusive_band_ceiling_uses_the_band_ending_at_that_volume() {
    let law = simple_law(1, 0, [2, 9, 3, 4, 5, 6, 7, 8]);
    let drops = [Some(drop_at(2, 1, 10, 0))];
    let advanced = film_advance::evaluate(drops, pane(20, 20), law, Wind { drift: 0 }, 1).unwrap();
    assert_eq!(advanced.drops[0].unwrap().cell(), (2, 3));
    assert_eq!(advanced.work.moves, 1);
    assert_eq!(advanced.runoff_nl, 0);
}

#[test]
fn every_band_ceiling_and_its_successor_select_the_expected_speed() {
    let speeds = [1, 2, 3, 4, 5, 6, 7, 8];
    let law = simple_law(1, 0, speeds);
    let dimensions = pane(20, 1000);

    for band_index in 0..7 {
        let ceiling = (band_index as u32 + 1) * 10;
        let at_ceiling = [Some(drop_at(2, 0, ceiling, u64::MAX))];
        assert_matches_oracle(at_ceiling, dimensions, law, Wind { drift: 0 }, 1);
        let advanced =
            film_advance::evaluate(at_ceiling, dimensions, law, Wind { drift: 0 }, 1).unwrap();
        assert_eq!(advanced.drops[0].unwrap().cell(), (2, speeds[band_index]));

        let above_ceiling = [Some(drop_at(2, 0, ceiling + 1, u64::MAX))];
        assert_matches_oracle(above_ceiling, dimensions, law, Wind { drift: 0 }, 1);
        let advanced =
            film_advance::evaluate(above_ceiling, dimensions, law, Wind { drift: 0 }, 1).unwrap();
        assert_eq!(
            advanced.drops[0].unwrap().cell(),
            (2, speeds[band_index + 1])
        );
    }

    let final_band_values = [71, u32::MAX];
    for volume in final_band_values {
        let drops = [Some(drop_at(2, 0, volume, 0))];
        assert_matches_oracle(drops, dimensions, law, Wind { drift: 0 }, 1);
        let advanced =
            film_advance::evaluate(drops, dimensions, law, Wind { drift: 0 }, 1).unwrap();
        assert_eq!(advanced.drops[0].unwrap().cell(), (2, speeds[7]));
    }
}

#[test]
fn zero_speed_moves_only_when_wind_is_nonzero_while_pinned_drops_ignore_wind() {
    let law = simple_law(10, 0, [0; 8]);
    let drops = [Some(drop_at(2, 1, 10, 0)), Some(drop_at(3, 1, 9, u64::MAX))];
    assert_matches_oracle(drops, pane(20, 20), law, Wind { drift: -2 }, 1);
    let advanced = film_advance::evaluate(drops, pane(20, 20), law, Wind { drift: -2 }, 1).unwrap();
    assert_eq!(advanced.drops[0].unwrap().cell(), (0, 1));
    assert_eq!(advanced.drops[1].unwrap().cell(), (3, 1));
    assert_eq!(advanced.work.moves, 1);

    let no_displacement = [Some(drop_at(2, 1, 10, 1))];
    assert_matches_oracle(no_displacement, pane(20, 20), law, Wind { drift: 0 }, 0);
    let advanced =
        film_advance::evaluate(no_displacement, pane(20, 20), law, Wind { drift: 0 }, 0).unwrap();
    assert_eq!(advanced.drops[0].unwrap().cell(), (2, 1));
    assert_eq!(advanced.work.moves, 0);
}

#[test]
fn pane_edges_drain_only_past_the_inclusive_boundary() {
    let law = simple_law(1, 0, [1; 8]);
    let left = [Some(drop_at(0, 0, 10, 0)), Some(drop_at(1, 0, 10, 1))];
    assert_matches_oracle(left, pane(5, 5), law, Wind { drift: -1 }, 2);
    let left_result = film_advance::evaluate(left, pane(5, 5), law, Wind { drift: -1 }, 2).unwrap();
    assert!(left_result.drops[0].is_none());
    assert_eq!(left_result.drops[1].unwrap().cell(), (0, 1));
    assert_eq!(left_result.runoff_nl, 10);

    let right = [Some(drop_at(4, 0, 10, 2)), Some(drop_at(3, 0, 10, 3))];
    assert_matches_oracle(right, pane(5, 5), law, Wind { drift: 1 }, 2);
    let right_result =
        film_advance::evaluate(right, pane(5, 5), law, Wind { drift: 1 }, 2).unwrap();
    assert!(right_result.drops[0].is_none());
    assert_eq!(right_result.drops[1].unwrap().cell(), (4, 1));
    assert_eq!(right_result.runoff_nl, 10);

    let bottom = [Some(drop_at(2, 4, 10, 4)), Some(drop_at(2, 3, 10, 5))];
    assert_matches_oracle(bottom, pane(5, 5), law, Wind { drift: 0 }, 2);
    let bottom_result =
        film_advance::evaluate(bottom, pane(5, 5), law, Wind { drift: 0 }, 2).unwrap();
    assert!(bottom_result.drops[0].is_none());
    assert_eq!(bottom_result.drops[1].unwrap().cell(), (2, 4));
    assert_eq!(bottom_result.runoff_nl, 10);
}

#[test]
fn extreme_signed_drift_and_unsigned_speed_do_not_wrap_coordinates() {
    let law = simple_law(1, 0, [u16::MAX - 1, u16::MAX, 0, 0, 0, 0, 0, 0]);
    let drops = [
        Some(drop_at(0, 0, 10, 0)),
        Some(drop_at(32_768, 0, 11, 1)),
        Some(drop_at(10, 0, 11, 2)),
        Some(drop_at(10, 0, 10, 3)),
    ];
    let dimensions = pane(u16::MAX, u16::MAX);
    assert_matches_oracle(drops, dimensions, law, Wind { drift: i16::MIN }, 4);
    let advanced =
        film_advance::evaluate(drops, dimensions, law, Wind { drift: i16::MIN }, 4).unwrap();
    assert!(advanced.drops[0].is_none());
    assert!(advanced.drops[1].is_none());
    assert!(advanced.drops[2].is_none());
    assert!(advanced.drops[3].is_none());
    assert_eq!(advanced.runoff_nl, 42);
    assert_eq!(advanced.work.moves, 4);

    let advanced =
        film_advance::evaluate(drops, dimensions, law, Wind { drift: i16::MAX }, 4).unwrap();
    assert!(advanced.drops[0].is_some());
    assert!(advanced.drops[1].is_none());
    assert!(advanced.drops[2].is_none());
    assert!(advanced.drops[3].is_some());
    assert_eq!(
        advanced.drops[3].unwrap().cell(),
        (i16::MAX as u16 + 10, u16::MAX - 1)
    );
    assert_eq!(advanced.runoff_nl, 22);
}

#[test]
fn late_move_refusal_follows_depletion_and_charges_prior_motion_exactly() {
    let law = simple_law(10, 2, [1; 8]);
    let drops = [
        Some(drop_at(1, 1, 2, 0)),  // Evaporates completely; no move debit.
        Some(drop_at(2, 2, 12, 1)), // Evaporates, then moves.
        Some(drop_at(4, 4, 12, 2)), // The next move is refused.
    ];
    assert_matches_oracle(drops, pane(20, 20), law, Wind { drift: 1 }, 1);
    let refusal = film_advance::evaluate(drops, pane(20, 20), law, Wind { drift: 1 }, 1)
        .err()
        .unwrap();
    assert_eq!(
        refusal,
        Refusal {
            reason: RefusalReason::Moves,
            work: Work {
                moves: 1,
                ..Work::default()
            },
        }
    );
}

#[test]
fn sixty_four_maximum_volumes_keep_wide_evaporation_accounting() {
    let law = simple_law(2, u32::MAX - 1, [0; 8]);
    let drops = [Some(drop_at(0, 0, u32::MAX, u64::MAX)); 64];
    assert_matches_oracle(drops, pane(1, 1), law, Wind { drift: 0 }, 0);
    let advanced = film_advance::evaluate(drops, pane(1, 1), law, Wind { drift: 0 }, 0).unwrap();
    assert!(
        advanced
            .drops
            .iter()
            .all(|slot| slot.unwrap().volume_nl() == 1)
    );
    assert_eq!(advanced.evaporated_nl, 64 * u64::from(u32::MAX - 1));
    assert_eq!(total_volume(&advanced.drops), 64);
    assert_eq!(advanced.runoff_nl, 0);
    assert_eq!(advanced.work, Work::default());
}

#[test]
fn sixty_four_moves_drain_wide_runoff_and_the_last_unaffordable_move_refuses() {
    let law = simple_law(1, 0, [1; 8]);
    let drops = [Some(drop_at(0, 0, u32::MAX, u64::MAX)); 64];
    let pane = pane(1, 1);

    assert_matches_oracle(drops, pane, law, Wind { drift: 0 }, 64);
    let advanced = film_advance::evaluate(drops, pane, law, Wind { drift: 0 }, 64).unwrap();
    assert!(advanced.drops.iter().all(Option::is_none));
    assert_eq!(advanced.runoff_nl, 64 * u64::from(u32::MAX));
    assert_eq!(advanced.evaporated_nl, 0);
    assert_eq!(
        advanced.work,
        Work {
            moves: 64,
            ..Work::default()
        }
    );

    assert_matches_oracle(drops, pane, law, Wind { drift: 0 }, 63);
    let refusal = film_advance::evaluate(drops, pane, law, Wind { drift: 0 }, 63)
        .err()
        .unwrap();
    assert_eq!(
        refusal,
        Refusal {
            reason: RefusalReason::Moves,
            work: Work {
                moves: 63,
                ..Work::default()
            },
        }
    );
}

#[test]
fn public_register_checkpoint_is_unchanged_after_cancellation_and_late_refusal() {
    let law = simple_law(10, 2, [1; 8]);
    let mut register = register::<3>(law);
    install(&mut register, &[(1, 0, 2), (1, 1, 12), (1, 2, 12)]);
    let before = register.checkpoint();

    {
        let _pending = register
            .prepare(
                Tick(1),
                Seed(0),
                Wind { drift: 1 },
                Budget {
                    arrivals: 0,
                    merges: 0,
                    moves: 3,
                },
            )
            .unwrap();
    }
    assert!(register.checkpoint() == before);

    let refusal = register
        .prepare(
            Tick(1),
            Seed(0),
            Wind { drift: 1 },
            Budget {
                arrivals: 0,
                merges: 0,
                moves: 1,
            },
        )
        .err()
        .unwrap();
    assert_eq!(
        refusal,
        Refusal {
            reason: RefusalReason::Moves,
            work: Work {
                moves: 1,
                ..Work::default()
            },
        }
    );
    assert!(register.checkpoint() == before);
}

proptest! {
    #[test]
    fn arbitrary_slots_laws_panes_wind_and_budgets_match_the_independent_oracle(
        (slots, cols, rows, law, drift, move_allowance) in (
            drops_strategy(),
            1u16..=u16::MAX,
            1u16..=u16::MAX,
            law_strategy(),
            any::<i16>(),
            move_allowance_strategy(),
        )
    ) {
        let drops = to_drops(slots);
        let dimensions = pane(cols, rows);
        assert_matches_oracle(drops, dimensions, law, Wind { drift }, move_allowance);
    }
}
