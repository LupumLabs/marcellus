use proptest::prelude::*;

use super::*;

fn merge_grids(grids: &[TokenGrid]) -> Vec<Vec<u32>> {
    let width = grids.iter().map(TokenGrid::codebooks).max().unwrap_or(0);
    (0..width)
        .map(|i| {
            grids
                .iter()
                .filter_map(|g| g.as_slice().get(i))
                .flatten()
                .copied()
                .collect()
        })
        .collect()
}

/// A frame-aligned token grid: every codebook the same length, as the
/// [`TokenGrid`] invariant requires. Grids may still differ in codebook count
/// and frame count across the pool.
fn aligned_grid() -> impl Strategy<Value = TokenGrid> {
    (0usize..8, 1usize..3).prop_flat_map(|(frames, codebooks)| {
        prop::collection::vec(
            prop::collection::vec(0u32..8, frames..=frames),
            codebooks..=codebooks,
        )
        .prop_map(|g| TokenGrid::new(g).expect("frame-aligned by construction"))
    })
}

fn maybe_non_finite() -> impl Strategy<Value = f32> {
    prop_oneof![
        8 => -1.0e6f32..1.0e6f32,
        1 => Just(f32::NAN),
        1 => Just(f32::INFINITY),
        1 => Just(f32::NEG_INFINITY),
    ]
}

proptest! {
    #[test]
    fn latent_stats_structural_invariants(values in prop::collection::vec(maybe_non_finite(), 0..64)) {
        let s = LatentStats::of_values(&values);
        prop_assert_eq!(s.count, values.len());
        prop_assert_eq!(s.finite() + s.non_finite, s.count);
        prop_assert_eq!(s.moments.is_some(), s.finite() > 0);
        prop_assert_eq!(&s, &LatentStats::of_values(&values));
    }

    #[test]
    fn latent_stats_numeric_invariants(values in prop::collection::vec(-1.0e6f32..1.0e6f32, 1..64)) {
        let m = LatentStats::of_values(&values).moments.unwrap();
        prop_assert!(m.min <= m.max);
        prop_assert!(m.mean >= m.min as f64 - 1e-6);
        prop_assert!(m.mean <= m.max as f64 + 1e-6);
        prop_assert!(m.std >= 0.0);
        prop_assert!(m.l2_norm >= 0.0);
        prop_assert!(m.mean_abs >= 0.0);
        prop_assert!(m.mean_abs <= m.min.abs().max(m.max.abs()) as f64 + 1e-6);
    }

    #[test]
    fn token_stats_invariants(
        grid in prop::collection::vec(prop::collection::vec(0u32..16, 0..32), 0..4)
    ) {
        let s = TokenStats::of_grid(&grid);
        prop_assert_eq!(s.codebooks, grid.len());
        prop_assert_eq!(s.total_tokens, grid.iter().map(Vec::len).sum::<usize>());
        prop_assert_eq!(s.per_codebook.len(), grid.len());
        prop_assert!(s.unique_tokens <= s.total_tokens);
        prop_assert!(s.entropy_bits >= 0.0);
        if s.unique_tokens >= 1 {
            prop_assert!(s.entropy_bits <= (s.unique_tokens as f64).log2() + 1e-9);
            prop_assert!(s.perplexity <= s.unique_tokens as f64 + 1e-6);
        }
        prop_assert!(s.perplexity >= 1.0 - 1e-9);
        if let Some(max) = s.max_token {
            prop_assert!(s.unique_tokens as u64 <= max as u64 + 1);
        }
    }

    #[test]
    fn pooled_continuous_equals_concatenation(
        // Continuous latents are finite by type, so the pool is fed finite `[n, 1]`
        // sequences (the `FrameSeq` invariant); pooling still equals concatenation.
        a in prop::collection::vec(-1.0e6f32..1.0e6f32, 0..32),
        b in prop::collection::vec(-1.0e6f32..1.0e6f32, 0..32),
    ) {
        let la = Latent::<Continuous>::new(FrameSeq::new(a.len(), 1, a.clone()).unwrap(), time_base());
        let lb = Latent::<Continuous>::new(FrameSeq::new(b.len(), 1, b.clone()).unwrap(), time_base());
        let pooled = AudioLatentStats::pooled_continuous([&la, &lb]).unwrap();
        let concat: Vec<f32> = a.iter().chain(&b).copied().collect();
        let expected = AudioLatentStats::Continuous(LatentStats::of_values(&concat));
        prop_assert_eq!(pooled, expected);
    }

    #[test]
    fn pooled_tokens_equals_merged_grid(grids in prop::collection::vec(aligned_grid(), 1..4)) {
        let latents: Vec<AnyLatent> = grids
            .iter()
            .cloned()
            .map(|g| AnyLatent::Tokens(Latent::<Tokens>::new(g, time_base())))
            .collect();
        let pooled = AudioLatentStats::pooled_any(latents.iter()).unwrap();
        let merged = AudioLatentStats::Tokens(TokenStats::of_grid(&merge_grids(&grids)));
        prop_assert_eq!(pooled, merged);
    }
}
