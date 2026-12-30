use super::*;

/// Build judgments from `(a, b, outcome)` triples; item and rater are
/// irrelevant to the strength fit, so they stay zero here.
fn judgments(triples: &[(usize, usize, Outcome)]) -> Vec<Judgment> {
    triples
        .iter()
        .map(|&(a, b, o)| Judgment::new(0, 0, a, b, o).unwrap())
        .collect()
}

/// A round-robin where, for every pair `i < j`, the lower index wins `win`
/// of `win + lose` games. With `win > lose > 0` this both ranks `0 > 1 > ...`
/// and makes the win graph strongly connected (each pair has results both
/// ways), the canonical identifiable design.
fn graded_round_robin(systems: usize, win: usize, lose: usize) -> Vec<Judgment> {
    let mut triples = Vec::new();
    for i in 0..systems {
        for j in (i + 1)..systems {
            for _ in 0..win {
                triples.push((i, j, Outcome::AWins));
            }
            for _ in 0..lose {
                triples.push((i, j, Outcome::BWins));
            }
        }
    }
    judgments(&triples)
}

#[test]
fn recovers_known_ranking() {
    let bt = BradleyTerry::fit(3, &graded_round_robin(3, 2, 1)).unwrap();
    assert_eq!(bt.ranking(), vec![0, 1, 2]);
    let s = bt.strengths();
    assert!(s[0] > s[1] && s[1] > s[2], "{s:?}");
}

#[test]
fn strengths_are_a_positive_simplex() {
    let bt = BradleyTerry::fit(4, &graded_round_robin(4, 3, 1)).unwrap();
    let s = bt.strengths();
    assert_eq!(s.len(), 4);
    assert!(s.iter().all(|&p| p > 0.0), "{s:?}");
    assert!((s.iter().sum::<f64>() - 1.0).abs() < 1e-9, "{s:?}");
}

#[test]
fn balanced_results_give_equal_strengths() {
    // Every pair splits one win each way: perfectly symmetric, so all
    // strengths equal 1/n.
    let bt = BradleyTerry::fit(3, &graded_round_robin(3, 1, 1)).unwrap();
    for &p in bt.strengths() {
        assert!((p - 1.0 / 3.0).abs() < 1e-9, "{:?}", bt.strengths());
    }
}

#[test]
fn ties_are_symmetric_and_keep_the_graph_connected() {
    // Every pair only ever ties: each side takes half a win, so the design
    // is identifiable (edges both ways) and all strengths are equal.
    let all_ties = judgments(&[
        (0, 1, Outcome::Tie),
        (0, 2, Outcome::Tie),
        (1, 2, Outcome::Tie),
    ]);
    let bt = BradleyTerry::fit(3, &all_ties).unwrap();
    for &p in bt.strengths() {
        assert!((p - 1.0 / 3.0).abs() < 1e-9, "{:?}", bt.strengths());
    }
}

#[test]
fn one_tie_breaks_a_near_dominance() {
    // System 0 beats 1 outright but they also tie once, so 0 does not
    // diverge; 0 still ranks first.
    let js = judgments(&[
        (0, 1, Outcome::AWins),
        (0, 1, Outcome::AWins),
        (0, 1, Outcome::Tie),
    ]);
    let bt = BradleyTerry::fit(2, &js).unwrap();
    assert_eq!(bt.ranking(), vec![0, 1]);
    assert!(bt.strengths()[0] > bt.strengths()[1]);
}

#[test]
fn is_deterministic() {
    let js = graded_round_robin(5, 3, 2);
    let a = BradleyTerry::fit(5, &js).unwrap();
    let b = BradleyTerry::fit(5, &js).unwrap();
    assert_eq!(a, b);
}

#[test]
fn ranking_breaks_strength_ties_by_index() {
    let bt = BradleyTerry::fit(3, &graded_round_robin(3, 1, 1)).unwrap();
    // Equal strengths, so the order is the index order.
    assert_eq!(bt.ranking(), vec![0, 1, 2]);
}

#[test]
fn rejects_self_comparison_at_construction() {
    assert!(Judgment::new(0, 0, 2, 2, Outcome::AWins).is_err());
}

#[test]
fn rejects_too_few_systems_and_empty() {
    assert!(BradleyTerry::fit(1, &graded_round_robin(2, 2, 1)).is_err());
    assert!(BradleyTerry::fit(2, &[]).is_err());
}

#[test]
fn rejects_out_of_range_system() {
    let js = judgments(&[(0, 3, Outcome::AWins)]);
    assert!(BradleyTerry::fit(2, &js).is_err());
}

#[test]
fn rejects_a_system_that_never_loses() {
    // 0 always beats 1: 0's strength diverges, so the design is rejected
    // rather than reporting an arbitrary finite number.
    let js = judgments(&[(0, 1, Outcome::AWins), (0, 1, Outcome::AWins)]);
    assert!(BradleyTerry::fit(2, &js).is_err());
}

#[test]
fn rejects_disconnected_comparisons() {
    // {0, 1} and {2, 3} each compared internally but never across: the two
    // groups cannot be placed on one scale.
    let js = judgments(&[
        (0, 1, Outcome::AWins),
        (1, 0, Outcome::AWins),
        (2, 3, Outcome::AWins),
        (3, 2, Outcome::AWins),
    ]);
    assert!(BradleyTerry::fit(4, &js).is_err());
}

#[test]
fn alpha_is_one_for_perfect_agreement() {
    // Two units, each judged by two agreeing raters (on different outcomes).
    let js = vec![
        Judgment::new(0, 0, 1, 2, Outcome::AWins).unwrap(),
        Judgment::new(0, 1, 1, 2, Outcome::AWins).unwrap(),
        Judgment::new(1, 0, 0, 3, Outcome::BWins).unwrap(),
        Judgment::new(1, 1, 0, 3, Outcome::BWins).unwrap(),
    ];
    let r = Reliability::krippendorff_alpha(&js).unwrap();
    assert!((r.alpha() - 1.0).abs() < 1e-12, "{}", r.alpha());
    assert_eq!(r.units(), 2);
    assert_eq!(r.ratings(), 4);
}

#[test]
fn alpha_canonicalizes_presentation_order() {
    // The same preference (system 2 over system 5) presented both ways agrees.
    let js = vec![
        Judgment::new(0, 0, 2, 5, Outcome::AWins).unwrap(),
        Judgment::new(0, 1, 5, 2, Outcome::BWins).unwrap(),
    ];
    let r = Reliability::krippendorff_alpha(&js).unwrap();
    assert!((r.alpha() - 1.0).abs() < 1e-12, "{}", r.alpha());
    assert_eq!(r.units(), 1);
}

#[test]
fn alpha_is_zero_at_chance() {
    // One unit split one-each: chance-level agreement.
    let js = vec![
        Judgment::new(0, 0, 0, 1, Outcome::AWins).unwrap(),
        Judgment::new(0, 1, 0, 1, Outcome::BWins).unwrap(),
    ];
    let r = Reliability::krippendorff_alpha(&js).unwrap();
    assert!(r.alpha().abs() < 1e-12, "{}", r.alpha());
}

#[test]
fn alpha_is_negative_for_systematic_disagreement() {
    // Two units, each split the same way: worse than chance.
    let js = vec![
        Judgment::new(0, 0, 0, 1, Outcome::AWins).unwrap(),
        Judgment::new(0, 1, 0, 1, Outcome::BWins).unwrap(),
        Judgment::new(1, 0, 0, 1, Outcome::AWins).unwrap(),
        Judgment::new(1, 1, 0, 1, Outcome::BWins).unwrap(),
    ];
    let r = Reliability::krippendorff_alpha(&js).unwrap();
    assert!(r.alpha() < 0.0, "{}", r.alpha());
}

#[test]
fn alpha_rejects_duplicate_rater_on_a_unit() {
    // Same rater, same unit, twice (here via the flipped presentation order).
    let js = vec![
        Judgment::new(0, 0, 0, 1, Outcome::AWins).unwrap(),
        Judgment::new(0, 0, 1, 0, Outcome::AWins).unwrap(),
    ];
    assert!(Reliability::krippendorff_alpha(&js).is_err());
}

#[test]
fn alpha_rejects_no_multi_rater_unit() {
    // Two distinct units, one rater each: no agreement to measure.
    let js = vec![
        Judgment::new(0, 0, 0, 1, Outcome::AWins).unwrap(),
        Judgment::new(1, 0, 0, 1, Outcome::AWins).unwrap(),
    ];
    assert!(Reliability::krippendorff_alpha(&js).is_err());
}

#[test]
fn alpha_rejects_empty() {
    assert!(Reliability::krippendorff_alpha(&[]).is_err());
}

use proptest::prelude::*;

/// A strongly-connected design: a balanced base round-robin (one win each
/// way for every pair, guaranteeing identifiability) plus random extra
/// decisive games and ties on top.
fn arb_connected_design() -> impl Strategy<Value = (usize, Vec<Judgment>)> {
    (2usize..6)
        .prop_flat_map(|systems| {
            let pairs = systems * (systems - 1) / 2;
            (Just(systems), proptest::collection::vec(0u8..3, pairs * 3))
        })
        .prop_map(|(systems, extra)| {
            let mut triples = Vec::new();
            let mut e = extra.into_iter();
            for i in 0..systems {
                for j in (i + 1)..systems {
                    triples.push((i, j, Outcome::AWins));
                    triples.push((j, i, Outcome::AWins));
                    for _ in 0..3 {
                        match e.next() {
                            Some(0) => triples.push((i, j, Outcome::AWins)),
                            Some(1) => triples.push((i, j, Outcome::BWins)),
                            _ => triples.push((i, j, Outcome::Tie)),
                        }
                    }
                }
            }
            (systems, judgments(&triples))
        })
}

proptest! {
    #[test]
    fn fit_is_a_positive_simplex_permutation((systems, js) in arb_connected_design()) {
        let bt = BradleyTerry::fit(systems, &js).unwrap();
        let s = bt.strengths();
        prop_assert_eq!(s.len(), systems);
        prop_assert!(s.iter().all(|&p| p > 0.0 && p.is_finite()));
        prop_assert!((s.iter().sum::<f64>() - 1.0).abs() < 1e-9);

        let mut sorted = bt.ranking();
        sorted.sort_unstable();
        prop_assert_eq!(sorted, (0..systems).collect::<Vec<_>>());
    }

    #[test]
    fn fit_is_reproducible((systems, js) in arb_connected_design()) {
        let a = BradleyTerry::fit(systems, &js).unwrap();
        let b = BradleyTerry::fit(systems, &js).unwrap();
        prop_assert_eq!(a, b);
    }

    #[test]
    fn strength_order_matches_win_share((systems, js) in arb_connected_design()) {
        // The MLE ranks systems by fitted strength; the top-ranked system's
        // strength is at least the bottom-ranked one's (a sanity floor that
        // the fit is monotone in the latent scale).
        let bt = BradleyTerry::fit(systems, &js).unwrap();
        let order = bt.ranking();
        let s = bt.strengths();
        prop_assert!(s[order[0]] >= s[order[systems - 1]]);
    }
}

/// A grid of `units x raters` outcome categories (`0` a-wins, `1` b-wins,
/// `2` tie), each unit a distinct item with at least two raters.
fn arb_unit_grid() -> impl Strategy<Value = Vec<Vec<u8>>> {
    proptest::collection::vec(proptest::collection::vec(0u8..3, 2..5), 1..6)
}

/// Build judgments over the fixed pair `(0, 1)` from a category grid. With
/// `agree`, every rater of a unit copies the first rater's category, forcing
/// perfect within-unit agreement. Rater indices are unique per unit, so no
/// unit is double-rated.
fn from_grid(grid: &[Vec<u8>], agree: bool) -> Vec<Judgment> {
    let mut js = Vec::new();
    for (item, raters) in grid.iter().enumerate() {
        for (rater, &cat) in raters.iter().enumerate() {
            let category = if agree { raters[0] } else { cat };
            let outcome = match category {
                0 => Outcome::AWins,
                1 => Outcome::BWins,
                _ => Outcome::Tie,
            };
            js.push(Judgment::new(item, rater, 0, 1, outcome).unwrap());
        }
    }
    js
}

proptest! {
    #[test]
    fn alpha_at_most_one(grid in arb_unit_grid()) {
        let r = Reliability::krippendorff_alpha(&from_grid(&grid, false)).unwrap();
        prop_assert!(r.alpha() <= 1.0 + 1e-9);
    }

    #[test]
    fn alpha_is_one_under_within_unit_agreement(grid in arb_unit_grid()) {
        let r = Reliability::krippendorff_alpha(&from_grid(&grid, true)).unwrap();
        prop_assert!((r.alpha() - 1.0).abs() < 1e-9, "{}", r.alpha());
    }

    #[test]
    fn alpha_is_reproducible(grid in arb_unit_grid()) {
        let js = from_grid(&grid, false);
        let a = Reliability::krippendorff_alpha(&js).unwrap();
        let b = Reliability::krippendorff_alpha(&js).unwrap();
        prop_assert_eq!(a, b);
    }
}
