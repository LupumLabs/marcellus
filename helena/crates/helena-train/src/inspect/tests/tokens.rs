use super::*;

#[test]
fn token_stats_single_codebook_is_uniform() {
    let s = TokenStats::of_grid(&[vec![0, 1, 2, 3]]);
    assert_eq!(s.codebooks, 1);
    assert_eq!(s.total_tokens, 4);
    assert_eq!(s.unique_tokens, 4);
    assert_eq!(s.max_token, Some(3));
    assert!((s.entropy_bits - 2.0).abs() < 1e-12);
    assert!((s.perplexity - 4.0).abs() < 1e-9);
    assert_eq!(s.per_codebook.len(), 1);
    assert_eq!(s.per_codebook[0].unique, 4);
}

#[test]
fn token_stats_single_symbol_is_zero_entropy() {
    let s = TokenStats::of_grid(&[vec![5, 5, 5]]);
    assert_eq!(s.unique_tokens, 1);
    assert_eq!(s.max_token, Some(5));
    assert_eq!(s.entropy_bits, 0.0);
    assert!((s.perplexity - 1.0).abs() < 1e-12);
}

#[test]
fn token_stats_rvq_pools_and_splits_codebooks() {
    let s = TokenStats::of_grid(&[vec![0, 0, 1], vec![2, 3, 3]]);
    assert_eq!(s.codebooks, 2);
    assert_eq!(s.total_tokens, 6);
    assert_eq!(s.unique_tokens, 4);
    assert_eq!(s.max_token, Some(3));
    assert_eq!(s.per_codebook.len(), 2);
    assert_eq!(s.per_codebook[0].max_token, Some(1));
    assert_eq!(s.per_codebook[1].max_token, Some(3));
}

#[test]
fn token_stats_empty_grid() {
    let s = TokenStats::of_grid(&[] as &[Vec<u32>]);
    assert_eq!(s.codebooks, 0);
    assert_eq!(s.total_tokens, 0);
    assert_eq!(s.unique_tokens, 0);
    assert_eq!(s.max_token, None);
    assert_eq!(s.entropy_bits, 0.0);
    assert!((s.perplexity - 1.0).abs() < 1e-12);
    assert!(s.per_codebook.is_empty());
}
