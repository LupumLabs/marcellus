//! Sharp cell rows at the Lean regression constants. The checks compare the
//! assembly forms, validate the first four cells and the precision of the
//! benchmark values, and exercise refusal on the worst cell.
use super::definite::{SHAPE, unit160};
use super::sharp_support::*;
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::definite::DefiniteRefusal;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use std::time::Instant;

type Change = fn(&mut SharpCellWordsV1);
type Expect = fn(&SharpRefusal) -> bool;
type ConstantChange = fn(&mut SharpConstantsV1);
/// Cell index, `finite_upper`, `scalar_upper` (as fractions), Ritz value.
type Published = (usize, (i64, i64), (i64, i64), f64);

pub(super) fn f(bits: u64) -> f64 {
    f64::from_bits(bits)
}

pub(super) fn lowered(bits: u64) -> u64 {
    f(bits).next_down().to_bits()
}

pub(super) fn raised(bits: u64) -> u64 {
    f(bits).next_up().to_bits()
}

/// The refusal of one cell call with mutated words.
fn refusal(model: &Model, p: &Proposal) -> SharpRefusal {
    let (out, _) = run(model, p);
    out.expect_err("mutation accepted")
}

pub(super) fn mutated(p: &Proposal, change: impl FnOnce(&mut SharpCellWordsV1)) -> Proposal {
    let mut words = p.words;
    change(&mut words);
    Proposal {
        words,
        matrix: p.matrix.clone(),
        factor: p.factor.clone(),
    }
}

/// The decimals of Lean `PiSeparated` as exact rationals.
pub(super) fn pi_decimals() -> [Q; 2] {
    let scale = BigInt::from(10_u64.pow(16));
    [
        Q::new(BigInt::from(31_415_926_535_897_932_u64), scale.clone()),
        Q::new(BigInt::from(31_415_926_535_897_933_u64), scale),
    ]
}

/// Bases whose pi words are ordered but one binary64 word inside a decimal
/// of Lean `PiSeparated`, with the word each fails at: `pi_lo` raised to
/// the next-up of `pi`, `pi_hi` lowered to `pi`. Binary64 has no word
/// between `pi`, the decimals and its next-up, so these are the nearest.
pub(super) fn pi_inside(basis: &SharpBasisV1) -> [(SharpBasisV1, SharpPiWord); 2] {
    let pi = basis.premises.pi;
    let [below, above] = pi_decimals();
    assert_eq!(f(pi.lower), std::f64::consts::PI);
    assert_eq!(pi.upper, raised(pi.lower));
    assert!(exact(f(pi.lower)) <= below && below < above && above <= exact(f(pi.upper)));
    let mut lower = *basis;
    lower.premises.pi.lower = raised(pi.lower);
    let mut upper = *basis;
    upper.premises.pi.upper = lowered(pi.upper);
    assert!(below < exact(f(lower.premises.pi.lower)));
    assert!(exact(f(upper.premises.pi.upper)) < above);
    [(lower, SharpPiWord::Lower), (upper, SharpPiWord::Upper)]
}

fn under(model: &Model, basis: &SharpBasisV1, p: &Proposal) -> SharpRefusal {
    let _ = model;
    evaluate_sharp_cell(
        basis,
        &p.words,
        &p.matrix,
        &p.factor,
        SharpRateForm::Curvature,
    )
    .expect_err("basis mutation accepted")
}

#[test]
fn shape_forms_agree_with_the_package_assembly() {
    let data = &*PACKAGE_MOMENTS;
    let shape = &*SHAPE;
    let unit = unit160();
    let mut widest = q(0);
    for (i, row) in shape.iter().enumerate() {
        for (j, published) in row.iter().enumerate().take(i) {
            let [lo, hi] = form_interval(data, &form(i, j));
            let (lo, hi) = (lo / q(20), hi / q(20));
            let plo = Q::new(published[0].clone(), unit.clone());
            let phi = Q::new(published[1].clone(), unit.clone());
            assert!(
                lo <= phi && plo <= hi,
                "B[{i}][{j}] disjoint from the package"
            );
            if &hi - &lo > widest {
                widest = &hi - &lo;
            }
        }
    }
    // The forms on the package's 2^-160 moments are as tight as its assembly.
    assert!(widest < Q::new(BigInt::from(1), BigInt::from(10).pow(38)));
}

#[test]
fn first_four_cells_accept() {
    let model = &*MODEL_10;
    let started = Instant::now();
    let cells: Vec<Searched> = (0..4).map(|c| search(model, c)).collect();
    for s in &cells {
        let w = s.assessment.words();
        eprintln!(
            "cell {}: top {:.12e}, lambda {:.12e}, k {:.6e}, K {:.6e} {:.6e}, refused {}, {:?}, bits {}",
            w.index,
            s.top,
            f(w.lambda),
            f(w.relaxed),
            f(w.modes[0].rate),
            f(w.modes[1].rate),
            s.refused,
            s.elapsed,
            s.assessment.statistics().maximum_intermediate_bits
        );
        assert!(s.assessment.statistics().maximum_intermediate_bits < 10240);
    }
    eprintln!("four cells: {:?}", started.elapsed());
}

/// Every check of the worst cell (63, `t1 = 8`) refuses with its variant
/// when its word moves by one unit.
#[test]
fn worst_cell_refuses_each_failing_check() {
    let model = &*MODEL_10;
    let s = search(model, 63);
    let p = &s.proposal;
    let w = p.words;
    eprintln!(
        "cell 63: top {:.13e}, lambda {:.13e} ({} refused), {:?}",
        s.top,
        f(w.lambda),
        s.refused,
        s.elapsed
    );
    // lambda one grid unit below the accepted word.
    let below = proposal(model, 63, f(w.lambda) - UNIT);
    assert!(matches!(
        refusal(model, &below),
        SharpRefusal::Definite {
            cell: 63,
            refusal: DefiniteRefusal::Undominated(_)
        }
    ));
    // Each scalar word one ulp low.
    let cases: [(Change, Expect); 5] = [
        (
            |w| w.scale = lowered(w.scale),
            |r| matches!(r, SharpRefusal::Scale { cell: 63 }),
        ),
        (
            |w| w.norm = lowered(w.norm),
            |r| matches!(r, SharpRefusal::Norm { cell: 63 }),
        ),
        (
            |w| w.relaxed = lowered(w.relaxed),
            |r| matches!(r, SharpRefusal::Tail { cell: 63 }),
        ),
        (
            |w| w.remote = lowered(w.remote),
            |r| matches!(r, SharpRefusal::Remote { cell: 63 }),
        ),
        (
            |w| w.root = lowered(w.root),
            |r| matches!(r, SharpRefusal::Root { cell: 63 }),
        ),
    ];
    for (change, expected) in cases {
        let r = refusal(model, &mutated(p, change));
        assert!(expected(&r), "{r:?}");
    }
    for (position, &mode) in SHARP_MODES.iter().enumerate() {
        let jet = refusal(
            model,
            &mutated(p, |w| {
                w.modes[position].jet = lowered(w.modes[position].jet)
            }),
        );
        assert!(
            matches!(jet, SharpRefusal::Jet { cell: 63, mode: m } if m == mode),
            "{jet:?}"
        );
        let coupling = refusal(
            model,
            &mutated(p, |w| {
                w.modes[position].coupling = lowered(w.modes[position].coupling)
            }),
        );
        assert!(matches!(coupling, SharpRefusal::Coupling { cell: 63, mode: m } if m == mode));
        let surface = refusal(
            model,
            &mutated(p, |w| {
                w.modes[position].surface = lowered(w.modes[position].surface)
            }),
        );
        assert!(matches!(surface, SharpRefusal::Surface { cell: 63, mode: m } if m == mode));
        let rate = refusal(
            model,
            &mutated(p, |w| {
                w.modes[position].rate = lowered(w.modes[position].rate)
            }),
        );
        assert!(matches!(rate, SharpRefusal::Rate { cell: 63, mode: m } if m == mode));
    }
    // Margin, window, interval, word form.
    let wide = refusal(
        model,
        &mutated(p, |w| w.norm = (150.0 * 0.49 / 8.0_f64).to_bits()),
    );
    assert!(
        matches!(wide, SharpRefusal::Margin { cell: 63 }),
        "{wide:?}"
    );
    let far = refusal(model, &mutated(p, |w| w.end = 4000.0_f64.to_bits()));
    assert!(matches!(far, SharpRefusal::Window { cell: 63 }), "{far:?}");
    let flat = refusal(model, &mutated(p, |w| w.start = w.end));
    assert!(matches!(flat, SharpRefusal::Interval { cell: 63 }));
    let nan = refusal(model, &mutated(p, |w| w.lambda = f64::NAN.to_bits()));
    assert!(matches!(
        nan,
        SharpRefusal::Word {
            cell: 63,
            word: SharpWord::Lambda
        }
    ));
    // Box words: a floor one ulp high, a far real interval off zero, a
    // capacity word.
    let mut high = mutated(p, |_| {});
    high.matrix.floor[10] = raised(high.matrix.floor[10]);
    assert!(matches!(
        refusal(model, &high),
        SharpRefusal::Floor { cell: 63, row: 10 }
    ));
    let mut off = mutated(p, |_| {});
    off.matrix.lower[20][5].real.lower = 1e-30_f64.to_bits();
    assert!(matches!(
        refusal(model, &off),
        SharpRefusal::Real {
            cell: 63,
            row: 20,
            column: 5
        }
    ));
    let mut fine = mutated(p, |_| {});
    fine.matrix.lower[20][5].imaginary.lower = (-(2.0_f64.powi(-300))).to_bits();
    assert!(matches!(
        refusal(model, &fine),
        SharpRefusal::Capacity { cell: 63 }
    ));
    let mut moved = mutated(p, |_| {});
    let value = f(moved.factor.multipliers[40][39].real);
    moved.factor.multipliers[40][39].real = (value * 1.001).to_bits();
    assert!(matches!(
        refusal(model, &moved),
        SharpRefusal::Definite {
            cell: 63,
            refusal: DefiniteRefusal::Undominated(_)
        }
    ));
    // Premise words: a moment interval inverted, a moment shifted out of the
    // box, pi inverted.
    let mut inverted = model.basis;
    let interval = inverted.premises.moments[40][1];
    inverted.premises.moments[40][1].lower = interval.upper;
    inverted.premises.moments[40][1].upper = lowered(interval.lower);
    assert!(matches!(
        under(model, &inverted, p),
        SharpRefusal::Moment {
            node: 40,
            moment: 1
        }
    ));
    let mut shifted = model.basis;
    let interval = shifted.premises.moments[40][1];
    shifted.premises.moments[40][1].lower = (f(interval.lower) + 1e-9).to_bits();
    shifted.premises.moments[40][1].upper = (f(interval.upper) + 1e-9).to_bits();
    let r = under(model, &shifted, p);
    assert!(
        matches!(
            r,
            SharpRefusal::Imaginary {
                cell: 63,
                row: 39,
                column: 38
            }
        ),
        "{r:?}"
    );
    let mut pi = model.basis;
    pi.premises.pi.lower = raised(pi.premises.pi.upper);
    assert!(matches!(
        under(model, &pi, p),
        SharpRefusal::Premise(SharpPremise::Pi)
    ));
    // Basis rows: Lean `PiSeparated`, then split, constants.
    for (basis, word) in pi_inside(&model.basis) {
        let r = under(model, &basis, p);
        assert!(
            matches!(r, SharpRefusal::PiSeparated { word: w } if w == word),
            "{word:?}: {r:?}"
        );
    }
    let mut spent = model.basis;
    spent.split.spent = 0.49_f64.to_bits();
    assert!(matches!(under(model, &spent, p), SharpRefusal::Split));
    let mut half = model.basis;
    half.split.spent = 0.5_f64.next_up().to_bits();
    assert!(matches!(under(model, &half, p), SharpRefusal::Split));
    let constants: [(ConstantChange, SharpConstant); 8] = [
        (
            |c| c.inverse_root_pi = lowered(c.inverse_root_pi),
            SharpConstant::InverseRootPi,
        ),
        (|c| c.g0 = lowered(c.g0), SharpConstant::G0),
        (|c| c.f0 = lowered(c.f0), SharpConstant::F0),
        (|c| c.aa = lowered(c.aa), SharpConstant::Aa),
        (|c| c.a2 = lowered(c.a2), SharpConstant::A2),
        (
            |c| c.root_three = lowered(c.root_three),
            SharpConstant::RootThree,
        ),
        (
            |c| c.root_fifteen = lowered(c.root_fifteen),
            SharpConstant::RootFifteen,
        ),
        (
            |c| c.root_depth = lowered(c.root_depth),
            SharpConstant::RootDepth,
        ),
    ];
    for (change, expected) in constants {
        let mut basis = model.basis;
        change(&mut basis.constants);
        let r = under(model, &basis, p);
        assert!(
            matches!(r, SharpRefusal::Constant(c) if c == expected),
            "{r:?}"
        );
    }
    // Window at equality: with nu = 2^-20 and h = 1, `256 nu t1 = h^2` at
    // `t1 = 4096` passes the window and fails the scale row; one ulp later
    // the window refuses.
    let mut dyadic = model.basis;
    dyadic.premises.parameters[1] = 1024.0_f64.to_bits();
    dyadic.premises.parameters[2] = 2f64.powi(-10).to_bits();
    let edge = mutated(p, |w| w.end = 4096.0_f64.to_bits());
    let r = under(model, &dyadic, &edge);
    assert!(matches!(r, SharpRefusal::Scale { cell: 63 }), "{r:?}");
    let past = mutated(p, |w| w.end = 4096.0_f64.next_up().to_bits());
    let r = under(model, &dyadic, &past);
    assert!(matches!(r, SharpRefusal::Window { cell: 63 }), "{r:?}");
}

/// `finite_upper` and `scalar_upper` of cells 7, 31, 63 of
/// `sharp_certificate.json`, with its floating Ritz value.
const PUBLISHED: [Published; 3] = [
    (
        7,
        (74_267, 1_000_000_000),
        (823, 10_000_000),
        7.41664581893246e-05,
    ),
    (
        31,
        (954_329, 500_000_000),
        (204_529, 100_000_000),
        0.0019085578181961757,
    ),
    (
        63,
        (14_597_331, 1_000_000_000),
        (3_826_549, 250_000_000),
        0.014597230584406144,
    ),
];

/// Rates at `t = 8` of `combined_height_certificate.json`: strain, the two
/// jet parts, the seven coupling parts and the tangential part, per mode.
const PORTS_AT_EIGHT: [[f64; 11]; 2] = [
    [
        5.9412745e-6,
        1.613221085e-6,
        2.2238568011e-5,
        6.84621606e-7,
        1.21058756e-7,
        1.51e-13,
        4.5075e-11,
        3.524e-12,
        2.5594956e-8,
        1.6684630776e-5,
        6.01996663e-7,
    ],
    [
        1.485318625e-4,
        1.07882596e-6,
        7.4359133769e-5,
        1.530849438e-6,
        5.4138733e-8,
        3.38e-13,
        5.03949e-10,
        7.878e-12,
        1.144633e-8,
        3.7307700255e-5,
        5.977720218e-6,
    ],
];

#[test]
fn cells_agree_with_the_published_package() {
    let model = &*MODEL_10;
    for &(index, (fn_, fd), (kn, kd), ritz) in &PUBLISHED {
        let finite = Q::new(BigInt::from(fn_), BigInt::from(fd));
        let scalar = Q::new(BigInt::from(kn), BigInt::from(kd));
        let s = search(model, index);
        let w = s.proposal.words;
        // Our floating top agrees with the package's floating Ritz value to
        // its own float accuracy; its rounded finite upper sits above our
        // accepted word (by 1e-7 at t = 1, where the package rounded wide,
        // and by 1e-10 at t = 8).
        assert!(
            (s.top - ritz).abs() < 1e-8 * ritz,
            "top {} vs {ritz}",
            s.top
        );
        let ours = value(w.lambda);
        assert!(ours <= finite && (&finite - &ours) * q(500) < finite);
        // The kernel accepts the package's finite upper as lambda.
        let theirs = proposal(model, index, f(above_q(&finite)));
        let (out, _) = run(model, &theirs);
        out.unwrap();
        // The package's own TAIL (0.302, pi > 3.14159) holds for its pair;
        // the cheap TAIL refuses its scalar upper.
        let t1 = q(index as i64 + 1) / q(8);
        let delta2 = q(1) / q(1_000_000) * &t1;
        let a = Q::new(BigInt::from(302), BigInt::from(1000)) * q(7) / q(10) * q(147);
        let a_up = &a * a_root(&delta2);
        let c2 =
            &delta2 * q(1) / q(25) / (Q::new(BigInt::from(314_159), BigInt::from(100_000))).pow(2);
        let margin = q(49) / q(100) / q(1_000_000) - &a_up * &c2;
        assert!(margin > q(0));
        assert!((&scalar - &finite) * &margin >= &c2 * (&scalar + &a_up) * (&scalar + &a_up));
        let cheap = mutated(&theirs, |x| x.relaxed = above_q(&scalar));
        assert!(matches!(
            refusal(model, &cheap),
            SharpRefusal::Tail { cell } if cell == index
        ));
        eprintln!(
            "cell {index}: lambda {:.12e} (package {:.12e}), k cheap {:.9e} vs package {:.9e}",
            f(w.lambda),
            ratio(&finite),
            f(w.relaxed),
            ratio(&scalar)
        );
        if index == 63 {
            let t1 = exact(8.0);
            let sigma = value(w.root);
            for position in 0..2 {
                let m = &model.modes[position];
                let ports = ports(model, position, &t1, &sigma);
                let [jet, coupling, surface] = paper(model, position, &ports);
                let p = PORTS_AT_EIGHT[position];
                let close = |ours: f64, theirs: f64| (ours / theirs - 1.0).abs() < 1e-9;
                let strain = ratio(&ports.strain);
                assert!(close(strain, p[0]), "strain {strain}");
                assert!(close(jet, p[1] + p[2]), "jet {jet}");
                let c: f64 = p[3..10].iter().sum();
                assert!(close(coupling, c), "coupling {coupling} vs {c}");
                assert!(close(surface, p[10]), "surface {surface}");
                // Jet and lift words are the report's majorants up to the
                // rounding of one word; the surface word is the Lean one,
                // smaller by `2 q h (1 + q h / sqrt 2)^2`.
                let words = w.modes[position];
                assert!(close(f(words.jet), jet) && f(words.jet) >= jet);
                assert!(close(f(words.coupling), coupling) && f(words.coupling) >= coupling);
                let qh = ratio(&m.q2).sqrt() * ratio(&model.h);
                let factor = 2.0 * qh * (1.0 + qh / 2f64.sqrt()).powi(2);
                assert!(close(surface / f(words.surface), factor));
                eprintln!(
                    "mode {:?} at t = 8: surface word {:.6e}, report {:.6e}, ratio {:.4}",
                    navier::free_surface::response::WAVES[SHARP_MODES[position]],
                    f(words.surface),
                    surface,
                    factor
                );
            }
        }
    }
}

pub(super) fn ratio(x: &Q) -> f64 {
    super::port_allowance::ratio_to_f64(x)
}

fn above_q(x: &Q) -> u64 {
    super::definite::above(x)
}

/// An exact upper bound of `sqrt(x)` (the least binary64 above it).
fn a_root(x: &Q) -> Q {
    exact(least(ratio(x).sqrt(), |r| r * r >= *x))
}

/// Each port row the kernel checks is equivalent to its Lean row at the
/// model point: on fixtures with `h != 1` and `k0 != 1` the least word that
/// passes the transcribed Lean row is the least word the kernel accepts, the
/// kernel refuses it one ulp low with the row's variant, and each unit trap
/// moves the least word or fails a row.
#[test]
fn port_rows_are_the_lean_rows_at_the_model_point() {
    let deep = model_with([2.5, 1000.0, 0.001, 9.81, 0.072, 1.3], WIND_10);
    let shallow = model_with([0.75, 1000.0, 0.001, 9.81, 0.072, 0.7], WIND_10);
    // Exact differential on three media and two cell ends, both modes.
    for model in [&*MODEL_10, &deep, &shallow] {
        for t1 in [exact(1.0), exact(8.0)] {
            let layer = &model.nu * &t1;
            let sigma = exact(least(ratio(&layer).powf(0.25), |s| s.pow(4) >= layer));
            for position in 0..2 {
                let ports = ports(model, position, &t1, &sigma);
                for row in ROWS {
                    let ours = port_word(model, position, &ports, row);
                    let lean = lean_word(model, position, &ports, row, Trap::None);
                    assert_eq!(ours, lean, "{row:?} at mode {position}");
                }
            }
        }
    }
    // The traps at h = 2.5, k0 = 1.3: native norms read as physical ones and
    // the model speed read as the physical one move the least word; the
    // trace word k0 |n| moves the jet word (k0 > 1) and fails the trace row
    // `|n|^2 <= Tw^2` when k0 < 1.
    let t1 = exact(1.0);
    let layer = &deep.nu * &t1;
    let sigma = exact(least(ratio(&layer).powf(0.25), |s| s.pow(4) >= layer));
    for position in 0..2 {
        let ports = ports(&deep, position, &t1, &sigma);
        let word = |row, trap| lean_word(&deep, position, &ports, row, trap);
        assert_ne!(word(Row::Jet, Trap::Native), word(Row::Jet, Trap::None));
        assert_ne!(word(Row::Lift, Trap::Native), word(Row::Lift, Trap::None));
        assert_ne!(word(Row::Jet, Trap::Trace), word(Row::Jet, Trap::None));
        assert_ne!(
            word(Row::Surface, Trap::Speed),
            word(Row::Surface, Trap::None)
        );
    }
    // Lean `trace`, `waveSquare <= Tw^2`, at the benchmark's k0 = 0.7.
    let k0 = &MODEL_10.alpha;
    for mode in &MODEL_10.modes {
        let wave_square = q(mode.count);
        assert!(wave_square > k0 * k0 * &wave_square);
    }
    // The kernel on a cell of the h = 2.5, k0 = 1.3 medium: the searched
    // cell carries the least words, and each one ulp low refuses.
    let s = search(&deep, 7);
    let p = &s.proposal;
    let w = p.words;
    let sigma = value(w.root);
    for (position, &mode) in SHARP_MODES.iter().enumerate() {
        let ports = ports(&deep, position, &exact(1.0), &sigma);
        let words = w.modes[position];
        let checked = [words.jet, words.coupling, words.surface];
        for (row, bits) in ROWS.into_iter().zip(checked) {
            assert_eq!(f(bits), lean_word(&deep, position, &ports, row, Trap::None));
        }
        let jet = refusal(
            &deep,
            &mutated(p, |w| {
                w.modes[position].jet = lowered(w.modes[position].jet)
            }),
        );
        assert!(
            matches!(jet, SharpRefusal::Jet { cell: 7, mode: m } if m == mode),
            "{jet:?}"
        );
        let lift = refusal(
            &deep,
            &mutated(p, |w| {
                w.modes[position].coupling = lowered(w.modes[position].coupling)
            }),
        );
        assert!(
            matches!(lift, SharpRefusal::Coupling { cell: 7, mode: m } if m == mode),
            "{lift:?}"
        );
        let surface = refusal(
            &deep,
            &mutated(p, |w| {
                w.modes[position].surface = lowered(w.modes[position].surface)
            }),
        );
        assert!(
            matches!(surface, SharpRefusal::Surface { cell: 7, mode: m } if m == mode),
            "{surface:?}"
        );
        eprintln!(
            "h 2.5, k0 1.3, cell 7, mode {:?}: k_J {:.6e}, k_C {:.6e}, k_s {:.6e}, K {:.6e}",
            navier::free_surface::response::WAVES[mode],
            f(words.jet),
            f(words.coupling),
            f(words.surface),
            f(words.rate)
        );
    }
}
