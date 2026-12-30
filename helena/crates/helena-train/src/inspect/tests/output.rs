use super::*;

#[test]
fn audio_latent_stats_dispatch_on_kind() {
    let cont = AudioLatentStats::from(&continuous(3, 1, vec![1.0, 2.0, 3.0]));
    assert!(matches!(cont, AudioLatentStats::Continuous(s) if s.count == 3));

    let toks = AudioLatentStats::from(&tokens(vec![vec![1, 2]]));
    assert!(matches!(toks, AudioLatentStats::Tokens(s) if s.total_tokens == 2));
}

#[test]
fn stats_round_trip_through_json() {
    let latent = AudioLatentStats::from(&continuous(1, 2, vec![1.0, -2.0]));
    let back: AudioLatentStats =
        serde_json::from_str(&serde_json::to_string(&latent).unwrap()).unwrap();
    assert_eq!(latent, back);

    let tokens = AudioLatentStats::from(&tokens(vec![vec![1, 1, 2]]));
    let back: AudioLatentStats =
        serde_json::from_str(&serde_json::to_string(&tokens).unwrap()).unwrap();
    assert_eq!(tokens, back);
}

// The old `pooled_continuous_surfaces_a_late_non_finite` test is DELETED as
// unrepresentable: a continuous latent is finite *by type* (the `FrameSeq` invariant), so
// a NaN can never reach a `Latent<Continuous>` or its pooled summary. The non-finite
// tallying that `LatentStats` still performs is reachable only through the raw-tensor
// conditioning path (where an unvalidated tensor can carry NaN), which the conditioning
// tests and the `latent_stats_structural_invariants` proptest exercise.

#[test]
fn pooled_continuous_singleton_matches_from() {
    let latent = Latent::<Continuous>::new(
        FrameSeq::new(3, 1, vec![1.0, -2.0, 3.0]).unwrap(),
        time_base(),
    );
    let any = AnyLatent::Continuous(latent.clone());
    assert_eq!(
        AudioLatentStats::pooled_continuous([&latent]).unwrap(),
        AudioLatentStats::from(&any)
    );
}

#[test]
fn pooled_tokens_aggregate_usage_across_examples() {
    let a = tokens(vec![vec![0, 1]]);
    let b = tokens(vec![vec![2, 3]]);
    let AudioLatentStats::Tokens(stats) = AudioLatentStats::pooled_any([&a, &b]).unwrap() else {
        panic!("token pool");
    };
    assert_eq!(stats.total_tokens, 4);
    assert_eq!(stats.unique_tokens, 4);
    assert_eq!(stats.max_token, Some(3));
    assert_eq!(stats.codebooks, 1);
    assert_eq!(stats.per_codebook[0].tokens, 4);
}

#[test]
fn pooled_any_rejects_mixed_kinds() {
    let cont = continuous(1, 1, vec![1.0]);
    let toks = tokens(vec![vec![0]]);
    assert!(matches!(
        AudioLatentStats::pooled_any([&cont, &toks]),
        Err(Error::Validation(_))
    ));
    assert!(AudioLatentStats::pooled_any([&toks, &cont]).is_err());
}

#[test]
fn pooled_empty_is_rejected() {
    let none: [&AnyLatent; 0] = [];
    assert!(matches!(
        AudioLatentStats::pooled_any(none),
        Err(Error::Validation(_))
    ));
    let no_continuous: [&Latent<Continuous>; 0] = [];
    assert!(matches!(
        AudioLatentStats::pooled_continuous(no_continuous),
        Err(Error::Validation(_))
    ));
}
