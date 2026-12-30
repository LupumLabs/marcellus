use super::*;

fn score(item: usize, system: usize, value: f64) -> MetricScore {
    MetricScore {
        item,
        system,
        value,
    }
}

fn permutation() -> PairedPermutationTest {
    PairedPermutationTest::new(NonZeroUsize::new(512).unwrap(), 17)
}

fn bootstrap() -> ClusterBootstrap {
    ClusterBootstrap::new(NonZeroUsize::new(64).unwrap(), 0.90, 23).unwrap()
}

#[test]
fn kendall_perfect_concordance_and_discordance() {
    let xs = [1.0, 2.0, 3.0, 4.0];
    let asc = [10.0, 20.0, 30.0, 40.0];
    let desc = [40.0, 30.0, 20.0, 10.0];
    assert!((kendall_tau_b(&xs, &asc).unwrap() - 1.0).abs() < 1e-12);
    assert!((kendall_tau_b(&xs, &desc).unwrap() + 1.0).abs() < 1e-12);
}

#[test]
fn kendall_matches_hand_count() {
    // 4 points, one discordant pair: (3,4) vs their y order is swapped.
    // pairs = 6, concordant = 5, discordant = 1 => tau = 4/6.
    let xs = [1.0, 2.0, 3.0, 4.0];
    let ys = [1.0, 2.0, 4.0, 3.0];
    assert!((kendall_tau_b(&xs, &ys).unwrap() - (4.0 / 6.0)).abs() < 1e-12);
}

#[test]
fn spearman_perfect_and_reversed() {
    let xs = [1.0, 2.0, 3.0, 4.0, 5.0];
    let asc = [2.0, 4.0, 6.0, 8.0, 10.0];
    let desc = [10.0, 8.0, 6.0, 4.0, 2.0];
    assert!((spearman_rho(&xs, &asc).unwrap() - 1.0).abs() < 1e-12);
    assert!((spearman_rho(&xs, &desc).unwrap() + 1.0).abs() < 1e-12);
}

#[test]
fn matching_ties_stay_perfect() {
    // The tie block lines up on both coordinates, so the tie correction recovers a
    // perfect +1: the tied pair leaves the numerator and the normalizer together.
    let xs = [1.0, 1.0, 3.0];
    let ys = [5.0, 5.0, 9.0];
    assert!((kendall_tau_b(&xs, &ys).unwrap() - 1.0).abs() < 1e-12);
    assert!((spearman_rho(&xs, &ys).unwrap() - 1.0).abs() < 1e-12);
}

#[test]
fn one_sided_ties_reduce_the_magnitude() {
    // A tie on y that x resolves is a genuine disagreement in rank, so neither
    // statistic reaches 1: tau-b = 2/sqrt(6), rho = 1.5/sqrt(3) by hand.
    let xs = [1.0, 2.0, 3.0];
    let ys = [5.0, 5.0, 9.0];
    assert!((kendall_tau_b(&xs, &ys).unwrap() - 2.0 / 6.0_f64.sqrt()).abs() < 1e-12);
    assert!((spearman_rho(&xs, &ys).unwrap() - 1.5 / 3.0_f64.sqrt()).abs() < 1e-12);
}

#[test]
fn signed_zero_ties_consistently_across_both() {
    // -0.0 and +0.0 are numerically equal, so both statistics must treat them as one
    // tied value. Spearman sorts with total_cmp, which orders -0.0 before +0.0; were
    // tie grouping to follow that order it would split the pair and disagree with
    // Kendall's partial_cmp. Both must read +1 here.
    let xs = [-0.0, 0.0, 1.0];
    let ys = [5.0, 5.0, 9.0];
    assert!((kendall_tau_b(&xs, &ys).unwrap() - 1.0).abs() < 1e-12);
    assert!((spearman_rho(&xs, &ys).unwrap() - 1.0).abs() < 1e-12);
}

#[test]
fn correlations_reject_degenerate_inputs() {
    assert!(kendall_tau_b(&[1.0], &[2.0]).is_err()); // < 2 points
    assert!(kendall_tau_b(&[1.0, 2.0], &[3.0]).is_err()); // length mismatch
    assert!(kendall_tau_b(&[1.0, 2.0], &[f64::NAN, 3.0]).is_err()); // non-finite
    assert!(kendall_tau_b(&[7.0, 7.0, 7.0], &[1.0, 2.0, 3.0]).is_err()); // constant x
    assert!(spearman_rho(&[1.0, 2.0, 3.0], &[4.0, 4.0, 4.0]).is_err()); // constant y
}

/// A study comparing systems 0 and 1 over four items whose human preference margins
/// vary (+1, +0.5, 0, -0.5) and whose metric deltas track them (+4, +2, 0, -1). The
/// varying margins are what make the rank agreement well-defined: a metric cannot be
/// validated against a human signal that never moves.
fn agreeing_study() -> (Vec<Judgment>, MetricScores) {
    let judgments = vec![
        Judgment::new(0, 0, 0, 1, Outcome::AWins).unwrap(),
        Judgment::new(0, 1, 0, 1, Outcome::AWins).unwrap(), // item 0 margin +1.0
        Judgment::new(1, 0, 0, 1, Outcome::AWins).unwrap(),
        Judgment::new(1, 1, 0, 1, Outcome::Tie).unwrap(), // item 1 margin +0.5
        Judgment::new(2, 0, 0, 1, Outcome::Tie).unwrap(),
        Judgment::new(2, 1, 0, 1, Outcome::Tie).unwrap(), // item 2 margin 0.0
        Judgment::new(3, 0, 0, 1, Outcome::BWins).unwrap(),
        Judgment::new(3, 1, 0, 1, Outcome::Tie).unwrap(), // item 3 margin -0.5
    ];
    let scores = MetricScores::new(vec![
        score(0, 0, 5.0),
        score(0, 1, 1.0), // delta +4
        score(1, 0, 3.0),
        score(1, 1, 1.0), // delta +2
        score(2, 0, 1.0),
        score(2, 1, 1.0), // delta 0
        score(3, 0, 1.0),
        score(3, 1, 2.0), // delta -1
    ])
    .unwrap();
    (judgments, scores)
}

#[test]
fn rank_agreement_is_perfect_when_metric_matches_humans() {
    let (judgments, scores) = agreeing_study();
    let agreement = rank_agreement(&judgments, &scores).unwrap();
    assert!((agreement.kendall_tau() - 1.0).abs() < 1e-12);
    assert!((agreement.spearman_rho() - 1.0).abs() < 1e-12);
    // One matched unit per item.
    assert_eq!(agreement.units(), 4);
}

#[test]
fn rank_agreement_inverts_for_a_reversed_metric() {
    let (judgments, agreeing) = agreeing_study();
    // Negate every score: the same human margins, a metric ordered backwards.
    let reversed = MetricScores::new(
        [
            (0, 0, -5.0),
            (0, 1, -1.0),
            (1, 0, -3.0),
            (1, 1, -1.0),
            (2, 0, -1.0),
            (2, 1, -1.0),
            (3, 0, -1.0),
            (3, 1, -2.0),
        ]
        .map(|(i, s, v)| score(i, s, v))
        .to_vec(),
    )
    .unwrap();
    assert_eq!(agreeing.get(0, 0), Some(5.0));
    let agreement = rank_agreement(&judgments, &reversed).unwrap();
    assert!((agreement.kendall_tau() + 1.0).abs() < 1e-12);
    assert!((agreement.spearman_rho() + 1.0).abs() < 1e-12);
}

#[test]
fn rank_agreement_drops_unmatched_units() {
    // Each item judges 0-vs-1 and 1-vs-2, but the metric never scored system 2, so
    // only the 0-vs-1 unit survives per item. Their margins differ (+1, +0.5), so
    // the two surviving units still define a correlation.
    let judgments = vec![
        Judgment::new(0, 0, 0, 1, Outcome::AWins).unwrap(),
        Judgment::new(0, 0, 1, 2, Outcome::AWins).unwrap(),
        Judgment::new(1, 0, 0, 1, Outcome::AWins).unwrap(),
        Judgment::new(1, 1, 0, 1, Outcome::Tie).unwrap(),
        Judgment::new(1, 0, 1, 2, Outcome::AWins).unwrap(),
    ];
    let scores = MetricScores::new(vec![
        score(0, 0, 2.0),
        score(0, 1, 1.0),
        score(1, 0, 4.0),
        score(1, 1, 1.0),
    ])
    .unwrap();
    let agreement = rank_agreement(&judgments, &scores).unwrap();
    assert_eq!(agreement.units(), 2);
}

#[test]
fn rank_agreement_canonicalizes_presentation_order() {
    // The same item/pair judged both ways with consistent preference is one unit;
    // the flipped presentation must not change the margin's sign.
    let judgments = vec![
        Judgment::new(0, 0, 0, 1, Outcome::AWins).unwrap(),
        Judgment::new(0, 1, 1, 0, Outcome::BWins).unwrap(),
        Judgment::new(1, 0, 0, 1, Outcome::BWins).unwrap(),
    ];
    let scores = MetricScores::new(vec![
        score(0, 0, 5.0),
        score(0, 1, 1.0),
        score(1, 0, 1.0),
        score(1, 1, 5.0),
    ])
    .unwrap();
    // Item 0: both judgments prefer system 0 (margin +1, delta +4). Item 1: prefer
    // system 1 (margin -1, delta -4). Perfect agreement.
    let agreement = rank_agreement(&judgments, &scores).unwrap();
    assert_eq!(agreement.units(), 2);
    assert!((agreement.kendall_tau() - 1.0).abs() < 1e-12);
}

#[test]
fn rank_agreement_rejects_empty_and_too_few_units() {
    let scores = MetricScores::new(vec![score(0, 0, 1.0), score(0, 1, 2.0)]).unwrap();
    assert!(rank_agreement(&[], &scores).is_err());
    // One judged-and-scored pair: a single matched unit cannot be correlated.
    let one = vec![Judgment::new(0, 0, 0, 1, Outcome::AWins).unwrap()];
    assert!(rank_agreement(&one, &scores).is_err());
}

#[test]
fn rank_agreement_rejects_duplicate_rater_on_a_unit() {
    // Same rater, same comparison, twice (here via the flipped presentation order):
    // a margin is one vote per rater, so this is rejected, not silently doubled. The
    // sibling reliability read rejects the same shape.
    let scores = MetricScores::new(vec![score(0, 0, 2.0), score(0, 1, 1.0)]).unwrap();
    let js = vec![
        Judgment::new(0, 0, 0, 1, Outcome::AWins).unwrap(),
        Judgment::new(0, 0, 1, 0, Outcome::BWins).unwrap(),
    ];
    assert!(rank_agreement(&js, &scores).is_err());
}

#[test]
fn metric_scores_reject_duplicate_empty_and_nonfinite() {
    assert!(MetricScores::new(vec![]).is_err());
    assert!(MetricScores::new(vec![score(0, 0, f64::NAN)]).is_err());
    assert!(MetricScores::new(vec![score(0, 0, 1.0), score(0, 0, 2.0)]).is_err());
}

#[test]
fn paired_permutation_orients_preferences() {
    let p = permutation();
    assert!(p.p_value(&[1.0; 8]).unwrap() < 0.05);
    assert!(p.p_value(&[-1.0; 8]).unwrap() > 0.95);
    assert!((p.p_value(&[0.0; 8]).unwrap() - 0.5).abs() < 1e-12);
    assert!(p.p_value(&[]).is_err());
    assert!(p.p_value(&[1.0, f64::NAN]).is_err());
}

fn complete_three_system_study(reversed_metric: bool) -> (Vec<Judgment>, MetricScores) {
    let mut judgments = Vec::new();
    let mut scores = Vec::new();
    for item in 0..8 {
        judgments.push(Judgment::new(item, 0, 0, 1, Outcome::AWins).unwrap());
        judgments.push(Judgment::new(item, 0, 0, 2, Outcome::AWins).unwrap());
        judgments.push(Judgment::new(item, 0, 1, 2, Outcome::AWins).unwrap());
        let values = if reversed_metric {
            [1.0, 2.0, 3.0]
        } else {
            [3.0, 2.0, 1.0]
        };
        for (system, value) in values.into_iter().enumerate() {
            scores.push(score(item, system, value));
        }
    }
    (judgments, MetricScores::new(scores).unwrap())
}

#[test]
fn soft_pairwise_accuracy_rewards_matching_system_preferences() {
    let (judgments, scores) = complete_three_system_study(false);
    let spa = soft_pairwise_accuracy(3, &judgments, &scores, &permutation()).unwrap();
    assert_eq!(spa.pairs(), 3);
    assert_eq!(spa.units(), 24);
    assert!(spa.score() > 0.98, "{}", spa.score());
}

#[test]
fn soft_pairwise_accuracy_penalizes_reversed_system_preferences() {
    let (judgments, scores) = complete_three_system_study(true);
    let spa = soft_pairwise_accuracy(3, &judgments, &scores, &permutation()).unwrap();
    assert!(spa.score() < 0.05, "{}", spa.score());
}

#[test]
fn soft_pairwise_accuracy_is_exact_for_identical_margins_and_deltas() {
    let margins = [
        (Outcome::AWins, Outcome::AWins, 1.0),
        (Outcome::AWins, Outcome::AWins, 1.0),
        (Outcome::AWins, Outcome::AWins, 1.0),
        (Outcome::BWins, Outcome::BWins, -1.0),
        (Outcome::BWins, Outcome::BWins, -1.0),
        (Outcome::AWins, Outcome::Tie, 0.5),
        (Outcome::BWins, Outcome::Tie, -0.5),
        (Outcome::Tie, Outcome::Tie, 0.0),
    ];
    let mut judgments = Vec::new();
    let mut scores = Vec::new();
    for (item, (r0, r1, delta)) in margins.into_iter().enumerate() {
        judgments.push(Judgment::new(item, 0, 0, 1, r0).unwrap());
        judgments.push(Judgment::new(item, 1, 0, 1, r1).unwrap());
        scores.push(score(item, 0, delta));
        scores.push(score(item, 1, 0.0));
    }
    let scores = MetricScores::new(scores).unwrap();
    let permutation = PairedPermutationTest::new(NonZeroUsize::new(64).unwrap(), 17);
    let spa = soft_pairwise_accuracy(2, &judgments, &scores, &permutation).unwrap();
    assert_eq!(spa.score(), 1.0);
}

#[test]
fn soft_pairwise_accuracy_requires_declared_pair_coverage() {
    let judgments = vec![Judgment::new(0, 0, 0, 1, Outcome::AWins).unwrap()];
    let scores = MetricScores::new(vec![score(0, 0, 2.0), score(0, 1, 1.0)]).unwrap();
    assert!(soft_pairwise_accuracy(1, &judgments, &scores, &permutation()).is_err());
    assert!(soft_pairwise_accuracy(3, &judgments, &scores, &permutation()).is_err());
    let bad_scores = MetricScores::new(vec![score(0, 0, 2.0), score(0, 3, 1.0)]).unwrap();
    assert!(soft_pairwise_accuracy(3, &judgments, &bad_scores, &permutation()).is_err());
}

fn varied_two_system_study() -> (Vec<Judgment>, MetricScores) {
    let patterns = [
        (Outcome::AWins, Outcome::AWins, 4.0, 1.0),
        (Outcome::AWins, Outcome::Tie, 3.0, 1.0),
        (Outcome::Tie, Outcome::Tie, 2.0, 2.0),
        (Outcome::BWins, Outcome::Tie, 1.0, 2.0),
        (Outcome::BWins, Outcome::BWins, 1.0, 4.0),
        (Outcome::AWins, Outcome::AWins, 5.0, 0.0),
        (Outcome::Tie, Outcome::AWins, 3.0, 2.0),
        (Outcome::BWins, Outcome::BWins, 0.0, 5.0),
    ];
    let mut judgments = Vec::new();
    let mut scores = Vec::new();
    for (item, (r0, r1, s0, s1)) in patterns.into_iter().enumerate() {
        judgments.push(Judgment::new(item, 0, 0, 1, r0).unwrap());
        judgments.push(Judgment::new(item, 1, 0, 1, r1).unwrap());
        scores.push(score(item, 0, s0));
        scores.push(score(item, 1, s1));
    }
    (judgments, MetricScores::new(scores).unwrap())
}

#[test]
fn rank_agreement_intervals_resample_items() {
    let (judgments, scores) = varied_two_system_study();
    let point = rank_agreement(&judgments, &scores).unwrap();
    let intervals = rank_agreement_intervals(&judgments, &scores, &bootstrap()).unwrap();
    assert_eq!(intervals.units(), point.units());
    assert!((intervals.kendall_tau().point() - point.kendall_tau()).abs() < 1e-12);
    assert!((intervals.spearman_rho().point() - point.spearman_rho()).abs() < 1e-12);
    assert!(intervals.kendall_tau().width() >= 0.0);
    assert!(intervals.spearman_rho().width() >= 0.0);
}

#[test]
fn soft_pairwise_accuracy_interval_resamples_items() {
    let (judgments, scores) = complete_three_system_study(false);
    let point = soft_pairwise_accuracy(3, &judgments, &scores, &permutation()).unwrap();
    let interval =
        soft_pairwise_accuracy_interval(3, &judgments, &scores, &permutation(), &bootstrap())
            .unwrap();
    assert_eq!(interval.pairs(), point.pairs());
    assert_eq!(interval.units(), point.units());
    assert!((interval.score().point() - point.score()).abs() < 1e-12);
    assert!(interval.score().lo() >= 0.0);
    assert!(interval.score().hi() <= 1.0);
}

use proptest::prelude::*;

/// Paired integer-valued vectors (as `f64`), 2..12 long. Integers make ties common,
/// exercising the tie corrections; the value range keeps things small.
fn arb_pairs() -> impl Strategy<Value = (Vec<f64>, Vec<f64>)> {
    (2usize..12).prop_flat_map(|n| {
        let col = || proptest::collection::vec((-5i8..5).prop_map(f64::from), n);
        (col(), col())
    })
}

proptest! {
    #[test]
    fn correlations_stay_in_range((xs, ys) in arb_pairs()) {
        // Only defined when both coordinates vary; when defined, both are in [-1, 1].
        if let Ok(tau) = kendall_tau_b(&xs, &ys) {
            prop_assert!((-1.0 - 1e-9..=1.0 + 1e-9).contains(&tau), "tau {tau}");
        }
        if let Ok(rho) = spearman_rho(&xs, &ys) {
            prop_assert!((-1.0 - 1e-9..=1.0 + 1e-9).contains(&rho), "rho {rho}");
        }
    }

    #[test]
    fn correlations_are_symmetric((xs, ys) in arb_pairs()) {
        // corr(x, y) == corr(y, x); both branches agree on definedness.
        match (kendall_tau_b(&xs, &ys), kendall_tau_b(&ys, &xs)) {
            (Ok(a), Ok(b)) => prop_assert!((a - b).abs() < 1e-9),
            (Err(_), Err(_)) => {}
            _ => prop_assert!(false, "kendall definedness differs under swap"),
        }
        match (spearman_rho(&xs, &ys), spearman_rho(&ys, &xs)) {
            (Ok(a), Ok(b)) => prop_assert!((a - b).abs() < 1e-9),
            (Err(_), Err(_)) => {}
            _ => prop_assert!(false, "spearman definedness differs under swap"),
        }
    }

    #[test]
    fn correlations_are_permutation_invariant((xs, ys) in arb_pairs(), seed in any::<u64>()) {
        // Reordering the paired observations together cannot change a correlation.
        let mut idx: Vec<usize> = (0..xs.len()).collect();
        // A deterministic shuffle from the seed (Fisher-Yates, SplitMix-style step).
        let mut state = seed;
        for i in (1..idx.len()).rev() {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            idx.swap(i, (state >> 33) as usize % (i + 1));
        }
        let px: Vec<f64> = idx.iter().map(|&i| xs[i]).collect();
        let py: Vec<f64> = idx.iter().map(|&i| ys[i]).collect();
        if let (Ok(a), Ok(b)) = (kendall_tau_b(&xs, &ys), kendall_tau_b(&px, &py)) {
            prop_assert!((a - b).abs() < 1e-9);
        }
        if let (Ok(a), Ok(b)) = (spearman_rho(&xs, &ys), spearman_rho(&px, &py)) {
            prop_assert!((a - b).abs() < 1e-9);
        }
    }

    #[test]
    fn strictly_monotone_is_perfect(xs in proptest::collection::vec(-50.0f64..50.0, 2..10)) {
        // Distinct, strictly increasing x and y => both correlations are exactly +1.
        let mut sorted: Vec<f64> = xs;
        sorted.sort_by(f64::total_cmp);
        sorted.dedup();
        prop_assume!(sorted.len() >= 2);
        let ys: Vec<f64> = sorted.iter().map(|v| v * 2.0 + 1.0).collect();
        prop_assert!((kendall_tau_b(&sorted, &ys).unwrap() - 1.0).abs() < 1e-9);
        prop_assert!((spearman_rho(&sorted, &ys).unwrap() - 1.0).abs() < 1e-9);
    }

    #[test]
    fn correlations_are_reproducible((xs, ys) in arb_pairs()) {
        prop_assert_eq!(kendall_tau_b(&xs, &ys).ok(), kendall_tau_b(&xs, &ys).ok());
        prop_assert_eq!(spearman_rho(&xs, &ys).ok(), spearman_rho(&xs, &ys).ok());
    }
}
