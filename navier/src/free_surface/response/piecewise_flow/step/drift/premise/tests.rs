//! Checks of the proposer's sampling: the mesh holds every layer it reads,
//! a layer far below the old fixed `2 um` spacing is read where that mesh
//! fell short, benchmark cells keep the fixed mesh's words where it held
//! the layer, the onset cell is sampled toward the onset and bounded on its
//! onset piece, a layer below the native resolution is refused, the far
//! words at every node match a converged mesh, and close edges merge
//! without losing a T9 boundary or an end.
use super::super::super::super::{PiecewiseFlowLimits, PiecewiseOperator};
use super::super::tests::{BENCHMARK, WIND_10, forcing, operator};
use super::super::{CertificateCells, DriftLayer, DriftRadauPlan};
use super::*;
use crate::free_surface::response::Budget;

const MASS: usize = 7;
const LIFT: usize = 8;

/// The mesh before the layer rule: first spacing `2 um`.
fn fixed(depth: f64) -> Fine {
    Fine::graded(depth, 2e-6, GRADING)
}

/// A finer mesh than the rule: `delta / 64`, ratio `1.05`.
fn finer(depth: f64, delta: f64) -> Fine {
    Fine::graded(depth, delta / 64.0, 1.05)
}

/// One committed cell `[start, start + duration]` from rest under the 10 m/s
/// stress switched on at `onset`, in certificate cells of 1/8 s from the
/// start's whole second.
fn receipt(op: &PiecewiseOperator, duration: f64, start: f64, onset: f64) -> DriftReceipt<'_> {
    let limits = PiecewiseFlowLimits::default();
    let mut budget = Budget::new(1 << 60);
    let plan = DriftRadauPlan::new(
        op,
        duration,
        DriftLayer::new(WIND_10, onset).unwrap(),
        DriftTerms::KINETIC,
        CertificateCells::new(start.floor(), 0.125, 64).unwrap(),
        limits,
        &mut budget,
    )
    .unwrap();
    let mut state = op.rest(start).unwrap();
    let cell = op
        .traction_cell(start, duration, forcing(start), forcing(start + duration))
        .unwrap();
    plan.prepare(&mut state, &cell, limits, &mut budget)
        .unwrap()
        .commit()
}

/// The split level of the sharp allowance, node 5.
fn node() -> DepthNode {
    DepthNode::new(5).unwrap()
}

/// Its native depth.
fn level() -> f64 {
    node().level()
}

fn relative(a: f64, b: f64) -> f64 {
    if b == 0.0 {
        if a == 0.0 { 0.0 } else { f64::INFINITY }
    } else {
        ((a - b) / b).abs()
    }
}

fn standard() -> Vec<f64> {
    [0.0, 1.0 / 3.0, 1.0]
        .into_iter()
        .chain(TIME.iter().map(|&(theta, _)| theta))
        .collect()
}

fn thetas(plan: &SamplePlan) -> Vec<f64> {
    plan.samples.iter().map(|sample| sample.theta).collect()
}

fn plan_of(r: &DriftReceipt<'_>, thetas: Vec<f64>) -> SamplePlan {
    SamplePlan {
        samples: thetas.into_iter().map(|theta| r.sample(theta)).collect(),
        onset: None,
        thinnest: None,
    }
}

#[test]
fn the_mesh_holds_eight_sub_elements_in_every_layer_it_reads() {
    let h = BENCHMARK[0];
    assert_eq!(Fine::layered(h, None).unwrap().widths.len(), T9_ELEMENTS);
    let floor = THINNEST * h;
    for delta in [floor, 1e-8 * h, 1e-5 * h, 0.1 * h] {
        let fine = Fine::layered(h, Some(delta)).unwrap();
        let mut depth = 0.0;
        let inside = fine
            .widths
            .iter()
            .rev()
            .take_while(|&&w| {
                depth += w * h;
                depth <= delta * (1.0 + 1e-9)
            })
            .count();
        assert!(inside >= 8, "{delta}: {inside}");
        assert!(fine.widths.len() <= 140, "{delta}: {}", fine.widths.len());
        assert_eq!(fine.points.len(), POINTS * fine.widths.len());
    }
    let thin = floor.next_down();
    assert_eq!(
        Fine::layered(h, Some(thin)).err(),
        Some(DriftPremiseRefusal::Unresolved { delta: thin, floor })
    );
    assert!(Fine::layered(h, Some(f64::NAN)).is_err());
}

/// The reviewer's case, far down: a cell of `1e-11 s` one duration after the
/// onset reads layers of 3 to 5 nm, under a 400th of the old first spacing. On
/// the same samples the old mesh reads the true layer at under half and the
/// lift of the difference below half of a finer mesh's words; the rule's
/// mesh agrees with the finer one.
#[test]
fn a_layer_far_below_the_fixed_spacing_is_read_where_the_fixed_mesh_fell_short() {
    let op = operator();
    let h = BENCHMARK[0];
    let r = receipt(&op, 1e-11, 1e-11, 0.0);
    let plan = r.sample_plan();
    assert!(plan.onset.is_none() && thetas(&plan) == standard());
    let delta = plan.thinnest.unwrap();
    assert!(delta < 4e-9);
    let reference = r.propose_on(&finer(h, delta), &plan, level());
    let old = r.propose_on(&fixed(h), &plan, level());
    let new = r.propose_premise(node()).unwrap();
    let mut worst = [0.0_f64; 2];
    for i in 0..2 {
        for k in 0..9 {
            let slot = usize::from(k == MASS);
            worst[slot] = worst[slot]
                .max(relative(new.difference[i][k], reference.difference[i][k]))
                .max(relative(new.truth[i][k], reference.truth[i][k]));
        }
    }
    eprintln!(
        "layer {delta:.2e} m, mode 0: lift of c - c~ old {:.4e} new {:.4e} finer {:.4e}; \
         weight of c old {:.4e} new {:.4e} finer {:.4e}; new against finer: {:.1e}, mass {:.1e}",
        old.difference[0][LIFT],
        new.difference[0][LIFT],
        reference.difference[0][LIFT],
        old.truth[0][0],
        new.truth[0][0],
        reference.truth[0][0],
        worst[0],
        worst[1],
    );
    for i in 0..2 {
        assert!(old.truth[i][0] < 0.5 * reference.truth[i][0]);
        assert!(old.difference[i][LIFT] < 0.5 * reference.difference[i][LIFT]);
        for k in 0..9 {
            // `|U|` in the mass word is integrated by Gauss points.
            let tolerance = if k == MASS { 1e-3 } else { 1e-6 };
            for (a, b) in [
                (new.difference[i][k], reference.difference[i][k]),
                (new.truth[i][k], reference.truth[i][k]),
            ] {
                assert!(
                    relative(a, b) <= tolerance,
                    "mode {i} word {k}: {a:e} {b:e}"
                );
            }
        }
    }
}

/// Where the old mesh held the layer (radius cells of 1/256 s at 10 m/s,
/// one duration and more after the onset), the rule's mesh keeps its
/// words: to `1e-9` in the quadratic and lift words without `|.|`, `1e-5`
/// in carry and cross, `1e-2` in mass (`|U|` by Gauss points on shifted
/// edges), the far words to `1e-12` of their near words, the remainder to
/// `1e-10`.
#[test]
fn benchmark_cells_keep_the_fixed_mesh_words_where_it_held_the_layer() {
    let op = operator();
    let h = BENCHMARK[0];
    let duration = 1.0 / 256.0;
    for n in [1, 64, 2047] {
        let r = receipt(&op, duration, n as f64 * duration, 0.0);
        let plan = r.sample_plan();
        assert!(plan.onset.is_none() && thetas(&plan) == standard());
        let old = r.propose_on(&fixed(h), &plan, level());
        let new = r.propose_premise(node()).unwrap();
        for i in 0..2 {
            let (a, b) = (&new.difference[i], &old.difference[i]);
            for k in [0, 3, 5, LIFT] {
                assert!(relative(a[k], b[k]) <= 1e-9, "cell {n} mode {i} word {k}");
            }
            for k in [1, CROSS] {
                assert!(relative(a[k], b[k]) <= 1e-5, "cell {n} mode {i} word {k}");
            }
            assert!(relative(a[MASS], b[MASS]) <= 1e-2, "cell {n} mode {i}");
            assert!((a[4] - b[4]).abs() <= 1e-12 * b[3], "cell {n} mode {i}");
            assert!((a[6] - b[6]).abs() <= 1e-12 * b[5], "cell {n} mode {i}");
            assert!(relative(new.remainder[i], old.remainder[i]) <= 1e-10);
        }
    }
}

/// The benchmark's first cell of 1/256 s: samples down to the onset piece
/// `[0, 2^-20]`, the mesh resolving the layer at its end. The bound covers
/// the difference at times inside the piece and stays an order below the
/// sampled words. Against 121 uniform times the proposal reads at least 93 %
/// in every word; the eight samples alone read 86 % in the weight word.
#[test]
fn the_onset_cell_is_sampled_toward_the_onset_and_bounded_on_its_piece() {
    let op = operator();
    let [h, rho, mu, ..] = BENCHMARK;
    let duration = 1.0 / 256.0;
    let r = receipt(&op, duration, 0.0, 0.0);
    let plan = r.sample_plan();
    let onset = plan.onset.unwrap();
    assert_eq!(onset.piece, [0.0, ONSET_PIECE]);
    assert_eq!(
        onset.anchor,
        Sample {
            theta: ONSET_PIECE,
            age: ONSET_PIECE * duration
        }
    );
    let delta = plan.thinnest.unwrap();
    assert!(relative(delta, (mu / rho * ONSET_PIECE * duration).sqrt()) < 1e-12);
    assert!(
        thetas(&plan)
            .iter()
            .all(|&theta| theta == 0.0 || theta >= ONSET_PIECE)
    );
    assert!(standard().iter().all(|theta| thetas(&plan).contains(theta)));
    let fine = Fine::layered(h, plan.thinnest).unwrap();
    let proposal = r.propose_on(&fine, &plan, level());
    let bound = r.propose_on(
        &fine,
        &SamplePlan {
            samples: Vec::new(),
            ..plan.clone()
        },
        level(),
    );
    let sampled = r.propose_on(
        &fine,
        &SamplePlan {
            onset: None,
            ..plan.clone()
        },
        level(),
    );
    let inside: Vec<f64> = (0..=20)
        .map(|k| ONSET_PIECE * 2_f64.powf(-0.5 * k as f64))
        .collect();
    let thinnest = (mu / rho * inside[20] * duration).sqrt();
    let within = r.propose_on(
        &Fine::graded(h, thinnest / 4.0, GRADING),
        &plan_of(&r, inside),
        level(),
    );
    let uniform = r.propose_on(
        &fine,
        &plan_of(&r, (0..=120).map(|k| k as f64 / 120.0).collect()),
        level(),
    );
    let eight = r.propose_on(&fine, &plan_of(&r, standard()), level());
    let ratios = |a: &DriftPremiseProposal, b: &DriftPremiseProposal| -> Vec<String> {
        (0..9)
            .filter(|&k| b.difference[0][k] > 0.0)
            .map(|k| format!("{:.4}", a.difference[0][k] / b.difference[0][k]))
            .collect()
    };
    eprintln!(
        "onset cell, mode 0, {} samples: proposal / uniform {:?}; eight / uniform {:?}; bound / sampled {:?}",
        plan.samples.len(),
        ratios(&proposal, &uniform),
        ratios(&eight, &uniform),
        ratios(&bound, &sampled),
    );
    for i in 0..2 {
        for k in 0..9 {
            assert!(within.difference[i][k] <= bound.difference[i][k], "{i} {k}");
            assert!(
                bound.difference[i][k] <= 0.1 * sampled.difference[i][k],
                "{i} {k}"
            );
            assert_eq!(proposal.difference[i][k], sampled.difference[i][k]);
            assert!(
                proposal.difference[i][k] >= 0.93 * uniform.difference[i][k],
                "{i} {k}"
            );
            assert!(proposal.difference[i][k] >= eight.difference[i][k]);
        }
        assert!(eight.difference[i][0] < 0.9 * uniform.difference[i][0]);
    }
}

/// A cell of `1e-8 s` from the onset would read its onset anchor at a layer
/// of 0.1 nm: refused. One duration after the onset it reads `sqrt(nu D)`.
/// With the onset inside a cell, samples before it read no layer.
#[test]
fn a_layer_below_the_native_resolution_is_refused() {
    let op = operator();
    let h = BENCHMARK[0];
    let short = receipt(&op, 1e-8, 0.0, 0.0);
    let floor = THINNEST * h;
    assert!(matches!(
        short.propose_premise(node()),
        Err(DriftPremiseRefusal::Unresolved { delta, floor: f }) if delta < floor && f == floor
    ));
    assert!(
        receipt(&op, 1e-8, 1e-8, 0.0)
            .propose_premise(node())
            .is_ok()
    );
    let duration = 1.0 / 32.0;
    let inside = receipt(&op, duration, 1.0, 1.0 + 0.4 * duration);
    let plan = inside.sample_plan();
    let onset = plan.onset.unwrap();
    assert!(relative(onset.piece[0], 0.4) < 1e-12);
    let end = onset.anchor.age;
    assert!(
        plan.samples
            .iter()
            .all(|sample| sample.age <= 0.0 || sample.age >= end)
    );
    assert!(plan.samples.iter().any(|sample| sample.age < 0.0));
    let proposal = inside.propose_premise(node()).unwrap();
    for i in 0..2 {
        assert!(proposal.difference[i].iter().all(|w| w.is_finite()));
        assert!(proposal.truth[i][0] > 0.0);
    }
}

/// A shifted onset, `start = onset = 1e6 s`: the anchor keeps its age `eps
/// D` though it lies far below the start's ulp, so a cell of `1e-8 s` is
/// refused as at the origin, and a cell of 1/256 s reads the ages, layer
/// and true words of the cell at the origin; its difference words move by
/// the stepper's node times, rounded at `1e6 s` (`3e-7`).
#[test]
fn a_shifted_onset_keeps_the_age_of_its_anchor() {
    let op = operator();
    let [_, rho, mu, ..] = BENCHMARK;
    let late: f64 = 1e6;
    let short = 1e-8;
    assert!(late.next_up() - late > 1e4 * ONSET_PIECE * short);
    let cell = receipt(&op, short, late, late);
    let plan = cell.sample_plan();
    assert_eq!(plan.onset.unwrap().anchor.age, ONSET_PIECE * short);
    let expected = (mu / rho * ONSET_PIECE * short).sqrt();
    assert!(matches!(
        cell.propose_premise(node()),
        Err(DriftPremiseRefusal::Unresolved { delta, .. }) if delta == expected
    ));
    let duration = 1.0 / 256.0;
    let shifted = receipt(&op, duration, late, late);
    let origin = receipt(&op, duration, 0.0, 0.0);
    let (a, b) = (shifted.sample_plan(), origin.sample_plan());
    assert_eq!(a.samples, b.samples);
    assert_eq!(a.thinnest, b.thinnest);
    let p = shifted.propose_premise(node()).unwrap();
    let q = origin.propose_premise(node()).unwrap();
    assert_eq!(p.truth, q.truth);
    let worst = (0..2)
        .flat_map(|i| (0..9).map(move |k| (i, k)))
        .map(|(i, k)| relative(p.difference[i][k], q.difference[i][k]))
        .fold(0.0, f64::max);
    eprintln!("shifted onset against the origin: difference words within {worst:.1e}");
    assert!(worst <= 1e-5);
}

/// Every split level is a depth node, a mesh boundary by construction: at
/// every node, the bed and surface ends and their neighbours included, the
/// far words of a thin layer, of a benchmark layer and of a layer as deep as
/// the slab (an onset long past) match those of a finer mesh; under the deep
/// layer the node next to the bed reads positive far words.
#[test]
fn the_far_words_at_every_node_match_a_converged_mesh() {
    let op = operator();
    let h = BENCHMARK[0];
    assert!(DepthNode::new(T9_ELEMENTS + 1).is_none());
    let cells = [
        ("thin", receipt(&op, 1e-11, 1e-11, 0.0)),
        ("benchmark", receipt(&op, 1.0 / 256.0, 2.0, 0.0)),
        ("deep", receipt(&op, 1.0 / 256.0, 2.0, 2.0 - 1e6)),
    ];
    for (label, r) in &cells {
        let plan = r.sample_plan();
        let delta = plan.thinnest.unwrap();
        let reference = |level: f64| r.propose_on(&finer(h, delta), &plan, level);
        for index in 0..=T9_ELEMENTS {
            let node = DepthNode::new(index).unwrap();
            assert_eq!(node.level(), left(index));
            let new = r.propose_premise(node).unwrap();
            let fine = reference(node.level());
            for i in 0..2 {
                for k in [4, 6] {
                    // A far word to `1e-6` of its own size, or to `1e-12` of
                    // the true whole-depth word: the difference far words
                    // under a deep layer are residuals of a close fit.
                    let scale = fine.truth[i][k - 1];
                    for (a, b) in [
                        (new.difference[i][k], fine.difference[i][k]),
                        (new.truth[i][k], fine.truth[i][k]),
                    ] {
                        assert!(
                            (a - b).abs() <= 1e-6 * b.abs() + 1e-12 * scale,
                            "{label} node {index} mode {i} word {k}: {a:e} {b:e}"
                        );
                    }
                }
            }
            if index == 0 {
                assert!(
                    new.truth
                        .iter()
                        .all(|words| words[4] == 0.0 && words[6] == 0.0)
                );
            }
            if index == T9_ELEMENTS {
                for words in new.truth {
                    assert_eq!((words[4], words[6]), (words[3], words[5]), "{label}");
                }
            }
            if *label == "deep" && index == 1 {
                assert!(
                    new.truth
                        .iter()
                        .all(|words| words[4] > 0.0 && words[6] > 0.0)
                );
            }
        }
    }
}

/// A graded edge within the merging tolerance of a T9 boundary is dropped,
/// never the boundary: the mesh spans `[0, 1]` with every T9 node an edge.
#[test]
fn close_edges_merge_without_losing_the_domain_or_the_t9_boundaries() {
    let h = BENCHMARK[0];
    for e in 1..T9_ELEMENTS {
        for offset in [-5e-15, 5e-15] {
            let y0 = (1.0 - left(e)) * h + offset;
            let fine = Fine::graded(h, y0, GRADING);
            let mut edge = 0.0;
            let mut edges = vec![edge];
            for width in &fine.widths {
                assert!(*width > 0.0);
                edge += width;
                edges.push(edge);
            }
            assert!(
                (edge - 1.0).abs() <= 1e-15,
                "node {e} {offset:e}: ends at {edge:e}"
            );
            for node in 0..=T9_ELEMENTS {
                assert!(
                    edges.iter().any(|x| (x - left(node)).abs() <= 1e-15),
                    "node {e} {offset:e}: boundary {node} lost"
                );
            }
        }
    }
}
