use super::{Drop, Pane, Rain, Seed, Tick, checkpoint};

pub(super) fn generate(pane: Pane, rain: Rain, seed: Seed, tick: Tick, index: u32) -> Option<Drop> {
    if index >= u32::from(rain.attempts) {
        return None;
    }
    let mut hash = checkpoint::Hash::new();
    hash.bytes(b"NVRAIN01");
    hash.bytes(&seed.0.to_le_bytes());
    hash.bytes(&tick.0.to_le_bytes());
    hash.bytes(&index.to_le_bytes());
    let mut word = hash.finish();
    let mut next = || {
        word = word.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = word;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    };
    if next() % 1000 >= u64::from(rain.chance_permille) {
        return None;
    }
    let x = (next() % u64::from(pane.cols)) as u16;
    let y = (next() % u64::from(pane.rows)) as u16;
    let span = u64::from(rain.max_volume_nl) - u64::from(rain.min_volume_nl) + 1;
    let volume_nl = (u64::from(rain.min_volume_nl) + next() % span) as u32;
    Some(Drop {
        x,
        y,
        volume_nl,
        born: tick,
    })
}
