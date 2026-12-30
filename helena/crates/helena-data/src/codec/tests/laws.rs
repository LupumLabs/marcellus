//! [`PcmCodec`] instantiates the core roundtrip law (refoundation A3).
//!
//! `PcmCodec` is perfect-reconstruction, so the law holds at tolerance **zero**
//! (`f32`-exact): `decode ∘ encode` returns the clip's clock, layout, length,
//! and samples unchanged. The fixed cases pin the mono and stereo directions;
//! the proptest drives the same law over random valid clips.

use proptest::prelude::*;

use helena::laws::codec_roundtrip_stable;

use super::*;

#[test]
fn roundtrip_law_holds_mono() {
    let c = codec(1, 4);
    let wave = pcm(1, (0..24).map(|i| (i as f32 * 0.03).sin()).collect());
    codec_roundtrip_stable::<Continuous, _>(&c, &wave, 0.0).unwrap();
}

#[test]
fn roundtrip_law_holds_stereo() {
    let c = codec(2, 3);
    let wave = pcm(2, (0..36).map(|i| (i as f32 * 0.05).cos()).collect());
    codec_roundtrip_stable::<Continuous, _>(&c, &wave, 0.0).unwrap();
}

proptest! {
    #[test]
    fn roundtrip_law_holds_for_random_clips(
        channels in 1u16..=2,
        frame in 1u32..=8,
        rows in 0usize..=16,
        seed in proptest::collection::vec(-1.0f32..1.0, 1..=64),
    ) {
        let c = codec(channels, frame);
        let len = rows * c.row_width();
        let samples: Vec<f32> = (0..len).map(|i| seed[i % seed.len()]).collect();
        let wave = pcm(channels, samples);
        prop_assert!(codec_roundtrip_stable::<Continuous, _>(&c, &wave, 0.0).is_ok());
    }
}
