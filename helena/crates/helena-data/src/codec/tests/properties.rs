use proptest::prelude::*;

use super::*;

proptest! {
    #[test]
    fn decode_encode_is_identity(
        channels in 1u16..=2,
        frame in 1u32..=8,
        rows in 0usize..=16,
        seed in proptest::collection::vec(-1.0f32..1.0, 0..=512),
    ) {
        let c = codec(channels, frame);
        let width = c.row_width();
        let len = rows * width;
        let samples: Vec<f32> = if seed.is_empty() {
            vec![0.0; len]
        } else {
            (0..len).map(|i| seed[i % seed.len()]).collect()
        };
        let wave = pcm(channels, samples);
        let latent = c.encode(&wave).unwrap();
        prop_assert_eq!(c.decode(&latent).unwrap(), wave);
    }

    #[test]
    fn encode_decode_is_identity(
        channels in 1u16..=2,
        frame in 1u32..=8,
        rows in 0usize..=16,
        seed in proptest::collection::vec(-10.0f32..10.0, 1..=64),
    ) {
        let c = codec(channels, frame);
        let width = c.row_width();
        let values: Vec<f32> = (0..rows * width).map(|i| seed[i % seed.len()]).collect();
        let latent = Latent::new(FrameSeq::new(rows, width, values).unwrap(), c.time_base());
        let wave = c.decode(&latent).unwrap();
        prop_assert_eq!(c.encode(&wave).unwrap(), latent);
    }
}
