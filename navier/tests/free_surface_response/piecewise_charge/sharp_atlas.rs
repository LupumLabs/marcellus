//! The similarity atlas tests cover the node table, a refusal control
//! for every node row, the cell rows against their Lean transcription with a
//! refusal control for every cell row, an atlas history that carries the
//! drift radius to a readout, an atlas of other moment words that a history
//! refuses; and,
//! ignored (run in release), the atlas built once with its timing, the
//! 64-cell histories at 10 and 5 m/s on both routes in both rate forms, and
//! the same atlas over other winds and horizons with the refusals the range
//! of validity demands.
use super::port_allowance::ratio_to_f64;
use super::sharp::{f, lowered, raised};
use super::sharp_atlas_support::*;
use super::sharp_history::{CELLS, MODEL_5, reserve, words_above};
use super::sharp_support::*;
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::definite::DefiniteRefusal;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use std::time::{Duration, Instant};

type NodeChange = fn(&mut NodeProposal);
type Expect = fn(&AtlasRefusal) -> bool;

fn check<'b>(
    model: &'b Model,
    cell: &AtlasCell,
    form: SharpRateForm,
) -> Result<AtlasCellAssessment<'b>, SharpRefusal> {
    evaluate_atlas_cell(&ATLAS, &model.basis, &cell.words, cell.relaxation, form)
}

fn timed<'b>(
    model: &'b Model,
    cell: &AtlasCell,
    form: SharpRateForm,
) -> (Result<AtlasCellAssessment<'b>, SharpRefusal>, Duration) {
    let started = Instant::now();
    let out = check(model, cell, form);
    (out, started.elapsed())
}

#[test]
fn atlas_parameters_are_the_node_table() {
    for j in 0..=ATLAS_NODES {
        assert_eq!(atlas_parameter(j), Some((j as f64 / 8.0).to_bits()));
    }
    assert_eq!(atlas_parameter(ATLAS_NODES + 1), None);
}

/// Node 1 accepts (the call then refuses node 2, whose box is node 1's),
/// its words are the least words of the transcribed Lean rows, and each of
/// its rows refuses with its variant at `cell = 1`.
#[test]
fn atlas_node_rows_refuse_each_failing_check() {
    let model = &*MODEL_10;
    let first = node_proposal(model, 1);
    let w = first.words;
    let zq = z(1);
    let star = least(f(w.norm), |a| node_norm(model, &zq, a));
    assert_eq!(f(w.norm), star);
    let top = least(f(w.top), |k| node_tail(&value(w.lambda), &value(w.norm), k));
    assert_eq!(f(w.top), top);
    let run = |p: &NodeProposal| {
        let nodes = [p.words; ATLAS_NODES];
        let boxes: Box<[_; ATLAS_NODES]> = vec![*p.matrix; ATLAS_NODES]
            .into_boxed_slice()
            .try_into()
            .unwrap();
        let factors: Box<[_; ATLAS_NODES]> = vec![*p.factor; ATLAS_NODES]
            .into_boxed_slice()
            .try_into()
            .unwrap();
        evaluate_atlas(&model.basis, &nodes, &boxes, &factors).expect_err("node 2 accepted")
    };
    let node_two = run(&first);
    assert!(
        matches!(
            node_two,
            AtlasRefusal::Node(SharpRefusal::Imaginary { cell: 2, .. })
        ),
        "{node_two:?}"
    );
    let copy = |p: &NodeProposal| NodeProposal {
        words: p.words,
        matrix: p.matrix.clone(),
        factor: p.factor.clone(),
        top: p.top,
        refused: p.refused,
    };
    let cases: [(NodeChange, Expect); 8] = [
        (
            |p| p.words.lambda = f64::NAN.to_bits(),
            |r| {
                matches!(
                    r,
                    AtlasRefusal::Node(SharpRefusal::Word {
                        cell: 1,
                        word: SharpWord::Lambda
                    })
                )
            },
        ),
        (
            |p| p.words.norm = 0,
            |r| {
                matches!(
                    r,
                    AtlasRefusal::Node(SharpRefusal::Word {
                        cell: 1,
                        word: SharpWord::Norm
                    })
                )
            },
        ),
        (
            |p| p.words.top = (-1.0_f64).to_bits(),
            |r| {
                matches!(
                    r,
                    AtlasRefusal::Node(SharpRefusal::Word {
                        cell: 1,
                        word: SharpWord::Relaxed
                    })
                )
            },
        ),
        (
            |p| p.matrix.floor[10] = raised(p.matrix.floor[10]),
            |r| {
                matches!(
                    r,
                    AtlasRefusal::Node(SharpRefusal::Floor { cell: 1, row: 10 })
                )
            },
        ),
        (
            |p| {
                let value = f(p.factor.multipliers[40][39].real);
                p.factor.multipliers[40][39].real = (value * 1.001).to_bits();
            },
            |r| {
                matches!(
                    r,
                    AtlasRefusal::Node(SharpRefusal::Definite {
                        cell: 1,
                        refusal: DefiniteRefusal::Undominated(_)
                    })
                )
            },
        ),
        (
            |p| p.words.norm = lowered(p.words.norm),
            |r| matches!(r, AtlasRefusal::Node(SharpRefusal::Norm { cell: 1 })),
        ),
        (
            |p| p.words.norm = 150.0_f64.to_bits(),
            |r| matches!(r, AtlasRefusal::Node(SharpRefusal::Margin { cell: 1 })),
        ),
        (
            |p| p.words.top = lowered(p.words.top),
            |r| matches!(r, AtlasRefusal::Node(SharpRefusal::Tail { cell: 1 })),
        ),
    ];
    for (change, expected) in cases {
        let mut p = copy(&first);
        change(&mut p);
        let r = run(&p);
        assert!(expected(&r), "{r:?}");
    }
    let mut pi = model.basis;
    pi.premises.pi.lower = raised(pi.premises.pi.upper);
    let nodes = [w; ATLAS_NODES];
    let boxes: Box<[_; ATLAS_NODES]> = vec![*first.matrix; ATLAS_NODES]
        .into_boxed_slice()
        .try_into()
        .unwrap();
    let factors: Box<[_; ATLAS_NODES]> = vec![*first.factor; ATLAS_NODES]
        .into_boxed_slice()
        .try_into()
        .unwrap();
    assert!(matches!(
        evaluate_atlas(&pi, &nodes, &boxes, &factors),
        Err(AtlasRefusal::Pi)
    ));
    for (basis, word) in super::sharp::pi_inside(&model.basis) {
        let r = evaluate_atlas(&basis, &nodes, &boxes, &factors);
        assert!(
            matches!(r, Err(AtlasRefusal::PiSeparated { word: w }) if w == word),
            "{word:?}: {r:?}"
        );
    }
}

/// On lookup cells at 10 m/s the relaxed word is the least word of the
/// transcribed Lean interpolation row and the bracket is the only one;
/// every cell row refuses with its variant; past the table the norm
/// fallback accepts where the lookup leaves the table; a basis with other
/// moment or pi words is unbound; an atlas history carries the drift radius
/// to a readout.
#[test]
fn atlas_cell_rows_are_the_lean_rows_and_refuse_each_failing_check() {
    let bench = &*MODEL_10;
    let kinetic = SharpRateForm::Kinetic;
    let d = &bench.d;
    let mut slowest = Duration::ZERO;
    for index in [0, 31, 63] {
        let cell = atlas_cell(bench, &ATLAS, index, kinetic, true);
        let AtlasRelaxationV1::Lookup { node } = cell.relaxation else {
            panic!("cell {index} left the table");
        };
        let w = cell.words;
        let (a1, t1) = (value(w.scale), value(w.end));
        let k = least(f(w.relaxed), |k| {
            lookup_rows(&ATLAS, node, d, &a1, &t1, k)[2]
        });
        assert_eq!(f(w.relaxed), k);
        let k = value(w.relaxed);
        assert_eq!(
            lookup_rows(&ATLAS, node, d, &a1, &t1, &k)[..2],
            [true, true]
        );
        if node > 0 {
            assert!(!lookup_rows(&ATLAS, node - 1, d, &a1, &t1, &k)[1]);
        }
        assert!(!lookup_rows(&ATLAS, node + 1, d, &a1, &t1, &k)[0]);
        let (out, elapsed) = timed(bench, &cell, kinetic);
        let assessed = out.unwrap();
        assert_eq!(assessed.relaxation(), cell.relaxation);
        slowest = slowest.max(elapsed);
        let refused = |mutate: &dyn Fn(&mut AtlasCell)| {
            let mut changed = cell;
            mutate(&mut changed);
            check(bench, &changed, kinetic).expect_err("mutation accepted")
        };
        let r = refused(&|c| c.words.relaxed = lowered(c.words.relaxed));
        assert!(
            matches!(r, SharpRefusal::Interpolation { cell: i, node: n } if i == index && n == node),
            "{r:?}"
        );
        if node > 0 {
            let r = refused(&|c| c.relaxation = AtlasRelaxationV1::Lookup { node: node - 1 });
            assert!(
                matches!(r, SharpRefusal::Above { cell: i, node: n } if i == index && n + 1 == node),
                "{r:?}"
            );
        }
        let r = refused(&|c| c.relaxation = AtlasRelaxationV1::Lookup { node: node + 1 });
        assert!(
            matches!(r, SharpRefusal::Below { cell: i, node: n } if i == index && n == node + 1),
            "{r:?}"
        );
        let r = refused(&|c| c.relaxation = AtlasRelaxationV1::Lookup { node: ATLAS_NODES });
        assert!(matches!(r, SharpRefusal::Candidate { cell: i, node: ATLAS_NODES } if i == index));
        let r = refused(&|c| c.words.lambda = 1e-6_f64.to_bits());
        assert!(matches!(
            r,
            SharpRefusal::Word {
                word: SharpWord::Lambda,
                ..
            }
        ));
        let r = refused(&|c| c.words.norm = 1e-6_f64.to_bits());
        assert!(matches!(
            r,
            SharpRefusal::Word {
                word: SharpWord::Norm,
                ..
            }
        ));
        let r = refused(&|c| c.words.remote = lowered(c.words.remote));
        assert!(matches!(r, SharpRefusal::Remote { cell: i } if i == index));
    }
    // The fallback is valid at every z: on cell 63 at 10 m/s it accepts with
    // the larger word `k = a*`, and its rows refuse with their variants.
    let inside = atlas_cell(bench, &ATLAS, 63, kinetic, true);
    let w = inside.words;
    let a1 = value(w.scale);
    let star = least(f(w.scale) * 0.3, |a| fallback_rows(bench, &a1, a, a)[0]);
    let mut norm = inside;
    norm.relaxation = AtlasRelaxationV1::Norm;
    norm.words.norm = star.to_bits();
    norm.words.relaxed = star.to_bits();
    norm.words.modes = mode_words(bench, &value(w.end), f(w.root), star, f(w.remote), kinetic);
    assert!(star > f(w.relaxed));
    check(bench, &norm, kinetic).unwrap();
    let mut low = norm;
    low.words.relaxed = lowered(low.words.relaxed);
    assert!(matches!(
        check(bench, &low, kinetic),
        Err(SharpRefusal::Cover { cell: 63 })
    ));
    let mut short = norm;
    short.words.norm = lowered(short.words.norm);
    assert!(matches!(
        check(bench, &short, kinetic),
        Err(SharpRefusal::Norm { cell: 63 })
    ));
    let mut bare = norm;
    bare.words.lambda = 1e-6_f64.to_bits();
    assert!(matches!(
        check(bench, &bare, kinetic),
        Err(SharpRefusal::Word {
            cell: 63,
            word: SharpWord::Lambda
        })
    ));
    // Past the table: at 20 m/s the last cell's z exceeds 8; the lookup at
    // the last bracket refuses, the fallback accepts.
    let strong = model(588.0);
    let past = atlas_cell(&strong, &ATLAS, 63, kinetic, false);
    assert_eq!(past.relaxation, AtlasRelaxationV1::Lookup { node: 63 });
    assert!(matches!(
        evaluate_atlas_cell(&ATLAS, &strong.basis, &past.words, past.relaxation, kinetic),
        Err(SharpRefusal::Above { cell: 63, node: 63 })
    ));
    let fallback = atlas_cell(&strong, &ATLAS, 63, kinetic, true);
    assert_eq!(fallback.relaxation, AtlasRelaxationV1::Norm);
    let fw = fallback.words;
    let [norm_row, cover] = fallback_rows(
        &strong,
        &value(fw.scale),
        &value(fw.norm),
        &value(fw.relaxed),
    );
    assert!(norm_row && cover);
    evaluate_atlas_cell(&ATLAS, &strong.basis, &fw, fallback.relaxation, kinetic).unwrap();
    // A basis with other moment or pi words is not the atlas's.
    let cell = atlas_cell(bench, &ATLAS, 31, kinetic, true);
    let mut wide = bench.basis;
    wide.premises.moments[40][1].lower = lowered(wide.premises.moments[40][1].lower);
    let mut pi = bench.basis;
    pi.premises.pi.upper = raised(pi.premises.pi.upper);
    for basis in [&wide, &pi] {
        assert!(matches!(
            evaluate_atlas_cell(&ATLAS, basis, &cell.words, cell.relaxation, kinetic),
            Err(SharpRefusal::Unbound { cell: 31 })
        ));
    }
    // The rate rows of an atlas cell on the h = 2.5, k0 = 1.3 medium, in both
    // forms; one ulp low refuses with the binding row's variant.
    let deep = model_with([2.5, 1000.0, 0.001, 9.81, 0.072, 1.3], WIND_10);
    for form in [SharpRateForm::Curvature, kinetic] {
        let cell = atlas_cell(&deep, &ATLAS, 7, form, true);
        evaluate_atlas_cell(&ATLAS, &deep.basis, &cell.words, cell.relaxation, form).unwrap();
        for (position, &mode) in SHARP_MODES.iter().enumerate() {
            let mut low = cell;
            low.words.modes[position].rate = lowered(low.words.modes[position].rate);
            let r = evaluate_atlas_cell(&ATLAS, &deep.basis, &low.words, low.relaxation, form)
                .expect_err("one ulp low accepted");
            let [kr, small] = rate_parts(&cell.words, position);
            let binds = kinetic_rate(&deep, position, &kr, &small) == &kr + &small;
            let fine = match (form, binds) {
                (SharpRateForm::Curvature, _) => {
                    matches!(r, SharpRefusal::Rate { cell: 7, mode: m } if m == mode)
                }
                (SharpRateForm::Kinetic, true) => {
                    matches!(r, SharpRefusal::KineticRate { cell: 7, mode: m } if m == mode)
                }
                (SharpRateForm::Kinetic, false) => {
                    matches!(r, SharpRefusal::Kinetic { cell: 7, mode: m } if m == mode)
                }
            };
            assert!(fine, "{form:?} {r:?}");
        }
    }
    // A four-cell atlas history: route `Atlas`, which carries the drift
    // radius chain to a readout with the matrix route's radius words; the
    // readout differs only by the growth word (Lean `RouteRows.atlas`,
    // `route_height_bound`).
    let cells: [AtlasCellAssessment; 4] = std::array::from_fn(|c| {
        let cell = atlas_cell(bench, &ATLAS, c, kinetic, true);
        check(bench, &cell, kinetic).unwrap()
    });
    let candidates = words_above(&joint(cells.iter().map(|c| c.words())));
    let history =
        evaluate_atlas_history(&ATLAS, &bench.basis, &cells, reserve(), &candidates).unwrap();
    assert_eq!(history.route(), SharpHistoryRoute::Atlas);
    assert!(history.atlas().is_some());
    assert_eq!(history.words(3), Some(cells[3].words()));
    assert!(history.cell(3).is_none());
    assert_eq!(history.atlas_cell(3).map(|c| c.form()), Some(kinetic));
    let [radius, height] = super::sharp_radius::carried(&history);
    let [landed, landed_height] = super::sharp_radius::carried(&super::sharp_radius::history());
    assert_eq!(radius, landed);
    let approximate = super::port::approximate;
    let growth = f(history.growth());
    assert!(approximate(height) >= growth * approximate(radius));
    eprintln!(
        "atlas route: R_N {:e} as on the matrix route; H {:e} at G {growth}, matrix route H {:e}",
        approximate(radius),
        approximate(height),
        approximate(landed_height),
    );
    let swapped = [cells[1], cells[0], cells[2], cells[3]];
    assert!(matches!(
        evaluate_atlas_history(&ATLAS, &bench.basis, &swapped, reserve(), &candidates),
        Err(SharpRefusal::Order { position: 0, .. })
    ));
    eprintln!("atlas cell, debug build: slowest call {slowest:?}");
}

/// `reserve + sum_c max_m K_{c,m} D_c` of cell words.
pub(super) fn joint<'a>(cells: impl Iterator<Item = &'a SharpCellWordsV1>) -> Q {
    let mut sum = value(reserve());
    for w in cells {
        let rate = value(w.modes[0].rate).max(value(w.modes[1].rate));
        sum += rate * (value(w.end) - value(w.start));
    }
    sum
}

/// An atlas history, or the first cell it refuses.
type Outcome = Result<Run, SharpRefusal>;

/// What an atlas history certifies or where it refuses.
pub(super) struct Run {
    pub(super) exponent: f64,
    pub(super) growth: f64,
    pub(super) modes: [f64; 2],
    pub(super) fallbacks: usize,
    pub(super) cells: usize,
    /// The widest intermediate of any cell call, in bits.
    pub(super) bits: u32,
    pub(super) slowest: Duration,
    pub(super) total: Duration,
    /// The history's own refusal of its least words, if any.
    pub(super) refused: Option<SharpRefusal>,
    /// The refusal of the claim `X = 0.0477`, `G = 1.05`, if any.
    pub(super) claim: Option<SharpRefusal>,
}

/// The atlas history of `C` cells of 1/8 s at one wind, with the fallback
/// past the table when `norm`; the first refused cell otherwise.
pub(super) fn atlas_run<const C: usize>(
    model: &Model,
    form: SharpRateForm,
    norm: bool,
) -> Result<Run, SharpRefusal> {
    let mut assessed = Vec::with_capacity(C);
    let (mut slowest, mut total, mut fallbacks) = (Duration::ZERO, Duration::ZERO, 0);
    for index in 0..C {
        let cell = atlas_cell(model, &ATLAS, index, form, norm);
        let started = Instant::now();
        let out = evaluate_atlas_cell(&ATLAS, &model.basis, &cell.words, cell.relaxation, form);
        let elapsed = started.elapsed();
        slowest = slowest.max(elapsed);
        total += elapsed;
        if cell.relaxation == AtlasRelaxationV1::Norm {
            fallbacks += 1;
        }
        assessed.push(out?);
    }
    let cells: [AtlasCellAssessment; C] = assessed.try_into().unwrap();
    let mut bits = 0;
    for c in &cells {
        bits = bits.max(c.statistics().maximum_intermediate_bits);
    }
    let sum = joint(cells.iter().map(|c| c.words()));
    let candidates = words_above(&sum);
    let basis = &model.basis;
    let refused = evaluate_atlas_history(&ATLAS, basis, &cells, reserve(), &candidates).err();
    let claim = SharpHistoryCandidatesV1 {
        exponent: 0.0477_f64.to_bits(),
        growth: 1.05_f64.to_bits(),
    };
    let claim = evaluate_atlas_history(&ATLAS, basis, &cells, reserve(), &claim).err();
    let modes = std::array::from_fn(|position| {
        let mut s = value(reserve());
        for c in &cells {
            let w = c.words();
            s += value(w.modes[position].rate) * (value(w.end) - value(w.start));
        }
        ratio_to_f64(&s)
    });
    Ok(Run {
        exponent: ratio_to_f64(&value(candidates.exponent)),
        growth: f(candidates.growth),
        modes,
        fallbacks,
        cells: C,
        bits,
        slowest,
        total,
        refused,
        claim,
    })
}

fn report(label: &str, run: &Result<Run, SharpRefusal>) {
    match run {
        Ok(r) => eprintln!(
            "{label}: joint exponent {:.8}, growth word {:.6}, modes {:.8} {:.8}, fallback cells {}, history {:?}, 5% claim {:?}, slowest cell {:?}, mean cell {:?}, max bits {}",
            r.exponent,
            r.growth,
            r.modes[0],
            r.modes[1],
            r.fallbacks,
            r.refused,
            r.claim,
            r.slowest,
            r.total / r.cells as u32,
            r.bits
        ),
        Err(refusal) => eprintln!("{label}: cell refused {refusal:?}"),
    }
}

#[test]
#[ignore = "64 node certificates and 64-cell histories; run in release"]
fn atlas_builds_once_and_certifies_the_benchmark_histories() {
    let started = Instant::now();
    let input = &*ATLAS_INPUT;
    let proposed = started.elapsed();
    let started = Instant::now();
    let atlas =
        evaluate_atlas(&MODEL_10.basis, &input.nodes, &input.boxes, &input.factors).unwrap();
    let checked = started.elapsed();
    eprintln!(
        "atlas: proposer {proposed:?} ({} refused grid words), check {checked:?} ({:?} per node), max bits {}",
        input.refused,
        checked / ATLAS_NODES as u32,
        atlas.statistics().maximum_intermediate_bits
    );
    for j in 1..=ATLAS_NODES {
        let w = atlas.nodes()[j - 1];
        let zq = z(j);
        assert_eq!(
            f(w.norm),
            least(f(w.norm), |a| node_norm(&MODEL_10, &zq, a))
        );
        let tail = |k: &Q| node_tail(&value(w.lambda), &value(w.norm), k);
        assert_eq!(f(w.top), least(f(w.top), tail));
        if [1, 8, 16, 32, 48, 64].contains(&j) {
            eprintln!(
                "node {j}: z {}, lambda {:.10e} (float top {:.10e}), a* {:.6e}, K {:.10e}, K / z^2 {:.6}",
                j as f64 / 8.0,
                f(w.lambda),
                input.tops[j - 1],
                f(w.norm),
                f(w.top),
                f(w.top) / (j as f64 / 8.0).powi(2)
            );
        }
    }
    let ten = atlas_run::<CELLS>(&MODEL_10, SharpRateForm::Curvature, true);
    report("10 m/s atlas curvature", &ten);
    let ten_kinetic = atlas_run::<CELLS>(&MODEL_10, SharpRateForm::Kinetic, true);
    report("10 m/s atlas kinetic", &ten_kinetic);
    let five = atlas_run::<CELLS>(&MODEL_5, SharpRateForm::Curvature, true);
    report("5 m/s atlas curvature", &five);
    let five_kinetic = atlas_run::<CELLS>(&MODEL_5, SharpRateForm::Kinetic, true);
    report("5 m/s atlas kinetic", &five_kinetic);
    let [ten, ten_kinetic, five, five_kinetic] =
        [ten, ten_kinetic, five, five_kinetic].map(Result::unwrap);
    for run in [&ten, &ten_kinetic, &five, &five_kinetic] {
        assert!(run.refused.is_none() && run.fallbacks == 0);
    }
    // The interpolation costs a little against the landed matrix words; the
    // kinetic rows win it back.
    assert!(ten.exponent > 0.03685204 && ten.exponent < 0.03685204 + 1e-4);
    assert!(ten_kinetic.exponent < 0.03685204);
    assert!(five_kinetic.exponent < 0.00233305);
    // The 5 % sentence holds at 10 m/s over 8 s.
    assert!(ten_kinetic.claim.is_none());
}

#[test]
#[ignore = "histories of up to 128 cells; run in release"]
fn atlas_scales_over_winds_and_horizons_and_refuses_past_its_range() {
    let kinetic = SharpRateForm::Kinetic;
    let _ = &*ATLAS;
    // `S = 1.47 U^2`.
    for (wind, label) in [
        (9.1875, "2.5 m/s"),
        (82.6875, "7.5 m/s"),
        (211.68, "12 m/s"),
    ] {
        let run = atlas_run::<CELLS>(&model(wind), kinetic, true);
        report(&format!("{label}, 8 s"), &run);
        let run = run.unwrap();
        assert!(run.refused.is_none() && run.fallbacks == 0);
    }
    let ten = &*MODEL_10;
    let two = atlas_run::<16>(ten, kinetic, true);
    report("10 m/s, 2 s", &two);
    let four = atlas_run::<32>(ten, kinetic, true);
    report("10 m/s, 4 s", &four);
    assert!(two.unwrap().exponent < four.unwrap().exponent);
    // Past the range: the identity-energy route is proved refused at 15 and
    // 20 m/s over 8 s and at 10 m/s over 16 s (q = 0.7). The lookup
    // leaves the table (`Above` at node 63); with the fallback the history
    // certifies a growth word above 1.05, so the 5 % claim is refused by the
    // exponent row, or the history by its range row.
    let fifteen = model(330.75);
    let twenty = model(588.0);
    let cases: [(&str, Outcome, Outcome); 3] = [
        (
            "15 m/s, 8 s",
            atlas_run::<CELLS>(&fifteen, kinetic, false),
            atlas_run::<CELLS>(&fifteen, kinetic, true),
        ),
        (
            "20 m/s, 8 s",
            atlas_run::<CELLS>(&twenty, kinetic, false),
            atlas_run::<CELLS>(&twenty, kinetic, true),
        ),
        (
            "10 m/s, 16 s",
            atlas_run::<128>(ten, kinetic, false),
            atlas_run::<128>(ten, kinetic, true),
        ),
    ];
    for (label, lookup, fallback) in cases {
        report(&format!("{label}, lookup only"), &lookup);
        report(&format!("{label}, with fallback"), &fallback);
        assert!(matches!(lookup, Err(SharpRefusal::Above { node: 63, .. })));
        let run = fallback.unwrap();
        assert!(run.fallbacks > 0);
        // ln(21/20) < 0.0488.
        assert!(run.exponent > 0.0488);
        match run.refused {
            None => assert!(matches!(run.claim, Some(SharpRefusal::Exponent))),
            Some(refusal) => assert!(matches!(refusal, SharpRefusal::GrowthRange)),
        }
    }
}

/// An atlas checked on wider moment words (`F_2(0)` below `-2^-250`, which
/// every box still encloses) is another atlas: a history over it refuses the
/// cells of the benchmark atlas, and a benchmark cell is unbound by it.
#[test]
fn atlas_of_other_moment_words_is_foreign() {
    let input = &*ATLAS_INPUT;
    let mut wide = MODEL_10.basis;
    wide.premises.moments[0][2].lower = (-(2f64.powi(-250))).to_bits();
    let other = evaluate_atlas(&wide, &input.nodes, &input.boxes, &input.factors).unwrap();
    let kinetic = SharpRateForm::Kinetic;
    let model = &*MODEL_10;
    let cells: [AtlasCellAssessment; 2] = std::array::from_fn(|c| {
        let cell = atlas_cell(model, &ATLAS, c, kinetic, true);
        check(model, &cell, kinetic).unwrap()
    });
    let cell = atlas_cell(model, &ATLAS, 1, kinetic, true);
    assert!(matches!(
        evaluate_atlas_cell(&other, &model.basis, &cell.words, cell.relaxation, kinetic),
        Err(SharpRefusal::Unbound { cell: 1 })
    ));
    let theirs = evaluate_atlas_cell(&other, &wide, &cell.words, cell.relaxation, kinetic).unwrap();
    let candidates = words_above(&joint(cells.iter().map(|c| c.words())));
    assert!(matches!(
        evaluate_atlas_history(&other, &model.basis, &cells, reserve(), &candidates),
        Err(SharpRefusal::ForeignAtlas { position: 0 })
    ));
    let mixed = [cells[0], theirs];
    assert!(matches!(
        evaluate_atlas_history(&ATLAS, &model.basis, &mixed, reserve(), &candidates),
        Err(SharpRefusal::ForeignAtlas { position: 1 })
    ));
}
