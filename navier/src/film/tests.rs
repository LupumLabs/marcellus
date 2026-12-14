use super::*;
use proptest::prelude::*;
use std::vec::Vec;

mod advance;
mod arrivals;
mod coalescence;
mod pair;
mod sorting;

fn law(
    attempts: u8,
    chance: u16,
    volume: u32,
    speed: u16,
    evaporation: u32,
    radius: u16,
) -> FilmLaw {
    let mut bands = [VolumeBand {
        max_volume_nl: 0,
        slide_cells_per_tick: speed,
        radius: 7,
        contact_permille: 500,
    }; 8];
    for (i, band) in bands.iter_mut().enumerate() {
        band.max_volume_nl = (i as u32 + 1) * 100;
    }
    bands[7].max_volume_nl = u32::MAX;
    FilmLaw::new(
        10,
        bands,
        radius,
        evaporation,
        Rain::new(attempts, chance, volume, volume).unwrap(),
    )
    .unwrap()
}
fn register<const N: usize>(law: FilmLaw) -> DropRegister<N> {
    DropRegister::new(Pane::new(64, 64, 16).unwrap(), law).unwrap()
}
fn full() -> Budget {
    Budget {
        arrivals: 64,
        merges: 63,
        moves: 64,
    }
}
fn install<const N: usize>(register: &mut DropRegister<N>, drops: &[(u16, u16, u32)]) {
    for (slot, &(x, y, volume_nl)) in register.state.drops.iter_mut().zip(drops) {
        *slot = Some(Drop {
            x,
            y,
            volume_nl,
            born: Tick(0),
        });
    }
    sort(&mut register.state.drops);
    register.state.tick = Some(Tick(0));
    register.state.ledger.arrived = register.state.amount();
}
fn commit<const N: usize>(r: &mut DropRegister<N>, tick: u64, seed: u64, wind: i16) -> Receipt {
    DropRegister::commit(
        r.prepare(Tick(tick), Seed(seed), Wind { drift: wind }, full())
            .unwrap(),
    )
}

#[test]
fn rejects_invalid_configuration_and_capacity() {
    assert_eq!(Pane::new(0, 1, 1), Err(ConfigError::Pane));
    assert_eq!(Pane::new(65, 1, 1024), Err(ConfigError::Pane));
    assert_eq!(Pane::new(1, 1, 0), Err(ConfigError::Pane));
    assert!(DropRegister::<65>::new(Pane::new(1, 1, 1).unwrap(), law(0, 0, 1, 0, 0, 0)).is_err());
    assert!(DropRegister::<0>::new(Pane::new(1, 1, 1).unwrap(), law(0, 0, 1, 0, 0, 0)).is_err());
    assert!(Rain::new(65, 1000, 1, 2).is_err());
    assert!(Rain::new(1, 1001, 1, 2).is_err());
    assert!(Rain::new(1, 1000, 0, 2).is_err());
    let mut config = law(1, 1000, 1, 0, 0, 0);
    config.bands[7].max_volume_nl = 1000;
    assert_eq!(
        FilmLaw::new(10, config.bands, 0, 0, config.rain),
        Err(ConfigError::Bands)
    );
}

#[test]
fn cancellation_and_all_budget_refusals_preserve_exact_checkpoint() {
    let mut r = register::<4>(law(1, 1000, 20, 1, 1, 0));
    let before = r.checkpoint();
    {
        let _pending = r
            .prepare(Tick(9), Seed(3), Wind { drift: 0 }, full())
            .unwrap();
    }
    assert!(r.checkpoint() == before);
    let refusal = r
        .prepare(
            Tick(9),
            Seed(3),
            Wind { drift: 0 },
            Budget {
                arrivals: 0,
                ..full()
            },
        )
        .err()
        .unwrap();
    assert_eq!(refusal.reason, RefusalReason::Arrivals);
    assert!(r.checkpoint() == before);
    install(&mut r, &[(1, 1, 20)]);
    let before = r.checkpoint();
    let refusal = r
        .prepare(
            Tick(1),
            Seed(3),
            Wind { drift: 0 },
            Budget { moves: 0, ..full() },
        )
        .err()
        .unwrap();
    assert_eq!(refusal.reason, RefusalReason::Moves);
    assert!(r.checkpoint() == before);
    let mut r = register::<4>(law(0, 0, 1, 1, 0, 0));
    install(&mut r, &[(1, 1, 9), (1, 0, 10)]);
    let before = r.checkpoint();
    let refusal = r
        .prepare(
            Tick(1),
            Seed(3),
            Wind { drift: 0 },
            Budget {
                merges: 0,
                ..full()
            },
        )
        .err()
        .unwrap();
    assert_eq!(refusal.reason, RefusalReason::Merges);
    assert_eq!(refusal.work.moves, 1);
    assert!(r.checkpoint() == before);
}

#[test]
fn rain_demand_does_not_depend_on_budget_and_capacity_never_truncates() {
    let mut r = register::<1>(law(2, 1000, 20, 0, 0, 0));
    let before = r.checkpoint();
    assert_eq!(
        r.prepare(Tick(0), Seed(1), Wind { drift: 0 }, full())
            .err()
            .unwrap()
            .reason,
        RefusalReason::Capacity
    );
    assert!(r.checkpoint() == before);
    assert_eq!(
        r.prepare(
            Tick(0),
            Seed(1),
            Wind { drift: 0 },
            Budget {
                arrivals: 1,
                ..full()
            }
        )
        .err()
        .unwrap()
        .reason,
        RefusalReason::Arrivals
    );
    assert!(r.checkpoint() == before);
}

#[test]
fn evaporation_precedes_motion_and_merges_keep_the_canonical_anchor() {
    let mut r = register::<4>(law(0, 0, 1, 2, 2, 1));
    install(&mut r, &[(3, 2, 11), (3, 3, 9), (4, 4, 2), (0, 63, 30)]);
    let receipt = commit(&mut r, 1, 1, -1);
    assert_eq!(
        (
            receipt.before_nl,
            receipt.arrived_nl,
            receipt.on_pane_nl,
            receipt.runoff_nl,
            receipt.evaporated_nl
        ),
        (52, 0, 16, 28, 8)
    );
    assert_eq!((receipt.work.moves, receipt.work.merges), (1, 1));
    let words: Vec<_> = r.published().collect();
    assert_eq!(words.len(), 1);
    assert_eq!((words[0].x, words[0].y), (48, 32));
    assert!(
        r.checkpoint()
            == DropRegister::<4>::restore(&r.checkpoint())
                .unwrap()
                .checkpoint()
    );
}

#[test]
fn merge_and_lifetime_ledger_overflows_refuse() {
    let mut r = register::<4>(law(0, 0, 1, 0, 0, 1));
    install(&mut r, &[(0, 0, u32::MAX), (0, 1, 1)]);
    let before = r.checkpoint();
    assert_eq!(
        r.prepare(Tick(1), Seed(0), Wind { drift: 0 }, full())
            .err()
            .unwrap()
            .reason,
        RefusalReason::VolumeOverflow
    );
    assert!(r.checkpoint() == before);
    let mut r = register::<4>(law(1, 1000, 1, 0, 0, 0));
    r.state.tick = Some(Tick(0));
    r.state.ledger = Ledger {
        arrived: u64::MAX,
        runoff: u64::MAX,
        evaporated: 0,
    };
    let before = r.checkpoint();
    assert_eq!(
        r.prepare(Tick(1), Seed(0), Wind { drift: 0 }, full())
            .err()
            .unwrap()
            .reason,
        RefusalReason::LedgerOverflow
    );
    assert!(r.checkpoint() == before);
}

#[test]
fn ticks_never_wrap_skip_or_replay() {
    let mut r = register::<4>(law(0, 0, 1, 0, 0, 0));
    commit(&mut r, u64::MAX, 0, 0);
    for tick in [0, u64::MAX] {
        assert_eq!(
            r.prepare(Tick(tick), Seed(0), Wind { drift: 0 }, full())
                .err()
                .unwrap()
                .reason,
            RefusalReason::TickOrder
        );
    }
    let mut r = register::<4>(law(0, 0, 1, 0, 0, 0));
    commit(&mut r, 20, 0, 0);
    assert!(
        r.prepare(Tick(22), Seed(0), Wind { drift: 0 }, full())
            .is_err()
    );
    commit(&mut r, 21, 0, 0);
}

#[test]
fn maximum_checkpoint_and_pair_work_are_bounded() {
    let mut r = register::<64>(law(0, 0, 1, 0, 0, 0));
    let drops: Vec<_> = (0..64).map(|x| (x, 0, 1)).collect();
    install(&mut r, &drops);
    let receipt = commit(&mut r, 1, 0, 0);
    assert_eq!(receipt.work.pair_checks, 2016);
    assert_eq!(
        r.checkpoint().as_bytes().len(),
        checkpoint::MAX_CHECKPOINT_BYTES
    );
    assert_eq!(
        r.published().map(|d| d.to_bytes().len()).sum::<usize>(),
        512
    );
    assert!(
        r.checkpoint()
            == DropRegister::<64>::restore(&r.checkpoint())
                .unwrap()
                .checkpoint()
    );
}

#[test]
fn parser_rejects_truncation_corruption_and_valid_checksums_on_illegal_state() {
    let mut r = register::<4>(law(0, 0, 1, 0, 0, 0));
    install(&mut r, &[(1, 1, 4), (2, 1, 8)]);
    let bytes = r.checkpoint().as_bytes().to_vec();
    for len in 0..bytes.len() {
        assert!(
            Checkpoint::from_bytes(&bytes[..len])
                .and_then(|c| DropRegister::<4>::restore(&c))
                .is_err()
        );
    }
    for i in 0..bytes.len() {
        let mut damaged = bytes.clone();
        damaged[i] ^= 1;
        assert!(DropRegister::<4>::restore(&Checkpoint::from_bytes(&damaged).unwrap()).is_err());
    }
    for mutate in [0, 1, 2, 3, 4] {
        let mut broken = r.state;
        match mutate {
            0 => broken.drops[0].as_mut().unwrap().x = 64,
            1 => broken.drops[0].as_mut().unwrap().volume_nl = 0,
            2 => broken.drops[0].as_mut().unwrap().born = Tick(1),
            3 => broken.drops.swap(0, 1),
            _ => broken.ledger.arrived += 1,
        }
        let corrupt = DropRegister {
            pane: r.pane,
            law: r.law,
            state: broken,
        }
        .checkpoint();
        assert!(DropRegister::<4>::restore(&corrupt).is_err());
    }
    assert!(DropRegister::<8>::restore(&r.checkpoint()).is_err());
}

#[test]
fn inclusive_bands_control_motion_and_exact_publication_words() {
    let mut config = law(0, 0, 1, 0, 0, 0);
    config.bands[0].radius = 17;
    config.bands[0].contact_permille = 250;
    config.bands[1].radius = 29;
    config.bands[1].contact_permille = 750;
    config.bands[1].slide_cells_per_tick = 3;
    let mut r = register::<4>(config);
    install(&mut r, &[(1, 0, 100), (2, 0, 101)]);
    let receipt = commit(&mut r, 1, 0, 0);
    assert_eq!(receipt.work.moves, 1);
    let words: Vec<_> = r.published().collect();
    assert_eq!(words[0].to_bytes(), [16, 0, 0, 0, 17, 0, 250, 0]);
    assert_eq!(words[1].to_bytes(), [32, 0, 48, 0, 29, 0, 238, 2]);
    let mut changed = r.law;
    changed.bands[0].contact_permille += 1;
    let changed = DropRegister {
        pane: r.pane,
        law: changed,
        state: r.state,
    };
    assert!(r.checkpoint() != changed.checkpoint());
}

proptest! {
    #[test]
    fn replay_ledger_and_refusal_hold_across_drivers(seed in any::<u64>(), drift in -3i16..4,
        evaporation in 0u32..20, chance in 0u16..1001, attempts in 0u8..5) {
        let mut original = register::<16>(law(attempts, chance, 15, 3, evaporation, 1));
        for step in 0..32 {
            let mut restored = DropRegister::<16>::restore(&original.checkpoint()).unwrap();
            let before = original.checkpoint();
            let tick = original.last_tick().map_or(Tick(100), |t| Tick(t.0+1));
            let driver = Seed(seed.wrapping_add(step));
            let first = original.prepare(tick, driver, Wind { drift }, full()).map(DropRegister::commit);
            let second = restored.prepare(tick, driver, Wind { drift }, full()).map(DropRegister::commit);
            prop_assert_eq!(first, second);
            prop_assert!(original.checkpoint() == restored.checkpoint());
            match first {
                Ok(receipt) => {
                    prop_assert_eq!(receipt.before_nl + receipt.arrived_nl,
                        receipt.on_pane_nl + receipt.runoff_nl + receipt.evaporated_nl);
                    prop_assert!(receipt.work.pair_checks <= 120);
                    let words: Vec<_> = original.published().map(|d| (d.y,d.x,d.radius)).collect();
                    prop_assert!(words.windows(2).all(|p| p[0]<p[1]));
                    prop_assert!(words.len() <= 16);
                },
                Err(_) => prop_assert!(original.checkpoint() == before),
            }
        }
    }

    #[test]
    fn malformed_and_mutated_checkpoints_never_install_partial_state(bytes in prop::collection::vec(any::<u8>(), 0..1200),
        index in 0usize..10000, value in any::<u8>()) {
        if let Ok(c) = Checkpoint::from_bytes(&bytes)
            && let Ok(r) = DropRegister::<8>::restore(&c) { prop_assert!(r.checkpoint() == c); }
        let mut r = register::<8>(law(2, 1000, 5, 1, 1, 0)); commit(&mut r, 0, 12, 0);
        let mut bytes = r.checkpoint().as_bytes().to_vec(); let len=bytes.len(); bytes[index % len] = value;
        let mut hash = checkpoint::Hash::new(); hash.bytes(&bytes[..len-8]);
        bytes[len-8..].copy_from_slice(&hash.finish().to_le_bytes());
        let c = Checkpoint::from_bytes(&bytes).unwrap();
        if let Ok(r) = DropRegister::<8>::restore(&c) { prop_assert!(r.checkpoint() == c); }
    }
}
