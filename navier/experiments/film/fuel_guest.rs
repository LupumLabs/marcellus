//! Offline fuel fixture. No imports, host state, clock or platform operations.
#![cfg_attr(target_arch = "wasm32", no_std)]

use navier::film::*;

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

fn bands(scenario: u32) -> [VolumeBand; 8] {
    core::array::from_fn(|i| VolumeBand {
        max_volume_nl: if i == 7 {
            u32::MAX
        } else {
            (i as u32 + 1) * 100
        },
        slide_cells_per_tick: match scenario {
            2 => 1,
            3 => (7 - i as u16) * 16,
            5 => u16::MAX,
            _ => 0,
        },
        radius: i as u16 + 1,
        contact_permille: 500,
    })
}

// Encodes an admitted populated fixture without adding a production state setter.
fn populated(scenario: u32, pane: Pane, law_bands: [VolumeBand; 8]) -> DropRegister<64> {
    let mut bytes = [0u8; 1182];
    let mut len = 0;
    let mut put = |value: u64, width: usize| {
        bytes[len..len + width].copy_from_slice(&value.to_le_bytes()[..width]);
        len += width;
    };
    put(u64::from_le_bytes(*b"NVFILM01"), 8);
    put(64, 1);
    let (cols, rows) = pane.dimensions();
    put(u64::from(cols), 2);
    put(u64::from(rows), 2);
    put(u64::from(pane.pitch()), 2);
    put(1, 4);
    for band in law_bands {
        put(u64::from(band.max_volume_nl), 4);
        put(u64::from(band.slide_cells_per_tick), 2);
        put(u64::from(band.radius), 2);
        put(u64::from(band.contact_permille), 2);
    }
    put(0, 2);
    put(
        if scenario == 6 {
            u64::from(u32::MAX)
        } else {
            0
        },
        4,
    );
    put(u64::from(scenario == 7), 1);
    put(1000, 2);
    put(1, 4);
    put(1, 4);
    put(1, 1);
    put(0, 8);
    let total: u64 = (0..64u32).map(|i| u64::from((i / 8) * 100 + 1)).sum();
    put(total, 8);
    put(0, 8);
    put(0, 8);
    put(64, 1);
    for i in 0..64u32 {
        put(1, 2);
        put(u64::from(i), 2);
        put(u64::from((i / 8) * 100 + 1), 4);
        put(0, 8);
    }
    let mut hash = 0xcbf29ce484222325u64;
    for b in &bytes[..len] {
        hash = (hash ^ u64::from(*b)).wrapping_mul(0x100000001b3);
    }
    bytes[len..len + 8].copy_from_slice(&hash.to_le_bytes());
    len += 8;
    DropRegister::restore(&Checkpoint::from_bytes(&bytes[..len]).unwrap()).unwrap()
}

/// Returns a receipt digest or a fixed refusal word; never publishes coordinates.
#[unsafe(no_mangle)]
pub extern "C" fn film_probe(scenario: u32, seed: u64) -> u64 {
    let pane = if scenario == 4 || scenario == 9 {
        Pane::new(1, 1, 1)
    } else {
        Pane::new(256, 256, 1)
    }
    .unwrap();
    let law_bands = bands(scenario);
    let mut r = if matches!(scenario, 0 | 4 | 9) {
        let law = FilmLaw::new(1, law_bands, 0, 0, Rain::new(64, 1000, 1, 1).unwrap()).unwrap();
        DropRegister::<64>::new(pane, law).unwrap()
    } else {
        populated(scenario, pane, law_bands)
    };
    let before = r.checkpoint();
    let budget = Budget {
        arrivals: 64,
        merges: if scenario == 9 { 0 } else { 63 },
        moves: if scenario == 8 { 0 } else { 64 },
    };
    let wind = Wind {
        drift: if scenario == 5 {
            i16::MIN
        } else if scenario == 8 {
            1
        } else {
            0
        },
    };
    let result = r
        .prepare(Tick(1), Seed(seed), wind, budget)
        .map(DropRegister::commit);
    match result {
        Ok(receipt) => {
            assert_eq!(
                receipt.before_nl() + receipt.arrived_nl(),
                receipt.on_pane_nl() + receipt.runoff_nl() + receipt.evaporated_nl()
            );
            let restored = DropRegister::<64>::restore(&r.checkpoint()).unwrap();
            assert!(restored.checkpoint() == r.checkpoint());
            let mut previous = None;
            for drop in restored.published() {
                let key = (drop.y, drop.x, drop.radius);
                assert!(previous.is_none_or(|p| p < key));
                previous = Some(key);
                core::hint::black_box(drop.to_bytes());
            }
            core::hint::black_box(receipt.to_bytes());
            receipt.digest()
        }
        Err(refusal) => {
            assert!(r.checkpoint() == before);
            match (scenario, refusal.reason) {
                (7, RefusalReason::Capacity) => 7,
                (8, RefusalReason::Moves) => 8,
                (9, RefusalReason::Merges) => 9,
                _ => panic!("unexpected refusal"),
            }
        }
    }
}
