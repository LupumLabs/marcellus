//! Kinetic rate rows of the sharp cell (Lean `SharpModeRowsKinetic`).
//! The test compares the least kinetic word with the Lean rows at the model point on
//! media with `h != 1` and `k0 != 1`, the kernel at that word and one ulp
//! below it with each row's variant, the drift radius carried by a kinetic
//! history as by a curvature one, and the 64-cell matrix histories at 10 and
//! 5 m/s in both forms (ignored; run in release).
use super::sharp::{f, lowered, ratio};
use super::sharp_history::{CELLS, MODEL_5, joint_sum, reserve, words_above};
use super::sharp_support::*;
use super::*;
use navier::free_surface::response::MODES;
use navier::free_surface::response::piecewise_flow::charge::radius::RadiusWordsV1;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use std::time::Instant;

/// Lean `KineticLayerRows.main` and `.kinetic`, transcribed at the model
/// point of the mode (depth `k0 h`, density `rho / k0`, viscosity `k0 mu`,
/// `waveSquare = |n|^2`) at the main word `2 (K - s)` of
/// `kineticLayerRows_of_kernel`, `kr = k + r`.
fn lean_rows(model: &Model, position: usize, kr: &Q, small: &Q, rate: &Q) -> bool {
    let k0 = &model.alpha;
    let count = q(model.modes[position].count);
    let density = &model.rho / k0;
    let viscosity = k0 * &model.mu;
    let depth = k0 * &model.h;
    let theta = &model.theta;
    let main = q(2) * (rate - small);
    let first = q(2) * kr <= main;
    let lead = q(4) * theta * &density * kr
        + q(2) * &model.d * (theta + q(1)) * &viscosity * &count * &count * &depth * &depth;
    let second = lead <= theta * &density * (q(2) + &count * &depth * &depth) * &main;
    first && second
}

/// Whether the first kinetic row binds the least kinetic word.
fn rate_binds(model: &Model, position: usize, kr: &Q, small: &Q) -> bool {
    kinetic_rate(model, position, kr, small) == kr + small
}

fn media() -> [Model; 3] {
    [
        model(WIND_10),
        model_with([2.5, 1000.0, 0.001, 9.81, 0.072, 1.3], WIND_10),
        model_with([0.75, 1000.0, 0.001, 9.81, 0.072, 0.7], WIND_10),
    ]
}

/// On three media and both modes, at synthetic words on either side of the
/// switch between the two rows, the least binary64 word of the transcribed
/// Lean rows is the least word above `kinetic_rate`, which never exceeds the
/// curvature sum (`kinetic_gain`). Then on two cells of the `h = 2.5`,
/// `k0 = 1.3` medium the kernel accepts that word in the kinetic form,
/// refuses it one ulp low with the variant of the binding row, and refuses
/// it in the curvature form.
#[test]
fn kinetic_rows_are_the_lean_rows_at_the_model_point() {
    let media = media();
    let (mut rate, mut kinetic) = (0, 0);
    for model in &media {
        for position in 0..2 {
            for kr in [1e-9, 1e-6, 1e-4, 1e-2] {
                for small in [1e-8, 1e-5] {
                    let (kr, small) = (exact(kr), exact(small));
                    let bound = kinetic_rate(model, position, &kr, &small);
                    let lean = least(ratio(&bound), |k| {
                        lean_rows(model, position, &kr, &small, k)
                    });
                    assert_eq!(lean.to_bits(), super::definite::above(&bound));
                    let strain = &model.d
                        * (q(1) + &model.theta)
                        * &model.nu
                        * model.modes[position].q2.pow(2)
                        * model.h.pow(2)
                        / (q(2) * &model.theta);
                    assert!(bound <= &kr + &small + strain);
                    if rate_binds(model, position, &kr, &small) {
                        rate += 1;
                    } else {
                        kinetic += 1;
                    }
                }
            }
        }
    }
    assert!(rate > 0 && kinetic > 0, "rate {rate}, kinetic {kinetic}");
    let deep = &media[1];
    let mut variants = [false; 2];
    for index in [0, 63] {
        let s = search(deep, index);
        let p = &s.proposal;
        let words = kinetic_words(deep, &p.words);
        let cell = Proposal {
            words,
            matrix: p.matrix.clone(),
            factor: p.factor.clone(),
        };
        let (out, _) = run_in(deep, &cell, SharpRateForm::Kinetic);
        assert_eq!(out.unwrap().form(), SharpRateForm::Kinetic);
        for (position, &mode) in SHARP_MODES.iter().enumerate() {
            let [kr, small] = rate_parts(&words, position);
            let guess = ratio(&kinetic_rate(deep, position, &kr, &small));
            let lean = least(guess, |k| lean_rows(deep, position, &kr, &small, k));
            assert_eq!(f(words.modes[position].rate), lean);
            let mut low = words;
            low.modes[position].rate = lowered(low.modes[position].rate);
            let short = Proposal {
                words: low,
                matrix: p.matrix.clone(),
                factor: p.factor.clone(),
            };
            let (out, _) = run_in(deep, &short, SharpRateForm::Kinetic);
            let r = out.expect_err("one ulp low accepted");
            if rate_binds(deep, position, &kr, &small) {
                assert!(
                    matches!(r, SharpRefusal::KineticRate { cell, mode: m } if cell == index && m == mode),
                    "{r:?}"
                );
                variants[0] = true;
            } else {
                assert!(
                    matches!(r, SharpRefusal::Kinetic { cell, mode: m } if cell == index && m == mode),
                    "{r:?}"
                );
                variants[1] = true;
            }
            eprintln!(
                "h 2.5, k0 1.3, cell {index}, mode {:?}: kinetic K {:.9e}, curvature K {:.9e}",
                WAVES[mode],
                f(words.modes[position].rate),
                f(p.words.modes[position].rate)
            );
        }
        let (out, _) = run_in(deep, &cell, SharpRateForm::Curvature);
        let r = out.expect_err("kinetic word passed the curvature row");
        assert!(
            matches!(r, SharpRefusal::Rate { cell, mode: 0 } if cell == index),
            "{r:?}"
        );
    }
    assert_eq!(variants, [true, true]);
}

fn rest() -> [navier::free_surface::response::piecewise_flow::PiecewiseModeWords; MODES] {
    [navier::free_surface::response::piecewise_flow::PiecewiseModeWords {
        poloidal: [[0; 2]; 54],
        transverse: [[0; 2]; 54],
        height: [0; 2],
    }; MODES]
}

fn history_of<'b>(
    basis: &'b SharpBasisV1,
    cells: &'b [SharpCellAssessment<'b>; 4],
) -> SharpHistoryAssessment<'b> {
    let candidates = words_above(&joint_sum(cells));
    evaluate_sharp_history(basis, cells, reserve(), &candidates).unwrap()
}

/// One kinetic cell makes the history `Kinetic`, and the kinetic exponent is
/// the smaller. The drift radius reads every route (Lean `RouteRows`,
/// `route_height_bound`): a kinetic and a mixed history carry the radius
/// chain to a readout with the curvature route's radius words, and the
/// readout differs only by the growth word.
#[test]
fn drift_radius_reads_kinetic_histories() {
    let model = &*MODEL_10;
    let searched: Vec<Searched> = (0..4).map(|c| search(model, c)).collect();
    let landed: [SharpCellAssessment; 4] = std::array::from_fn(|c| searched[c].assessment);
    let kinetic: [SharpCellAssessment; 4] = std::array::from_fn(|c| {
        let p = &searched[c].proposal;
        let cell = Proposal {
            words: kinetic_words(model, &p.words),
            matrix: p.matrix.clone(),
            factor: p.factor.clone(),
        };
        run_in(model, &cell, SharpRateForm::Kinetic).0.unwrap()
    });
    let mixed = [landed[0], kinetic[1], landed[2], landed[3]];
    let basis = &model.basis;
    let plain = history_of(basis, &landed);
    let fast = history_of(basis, &kinetic);
    let both = history_of(basis, &mixed);
    assert_eq!(plain.route(), SharpHistoryRoute::Curvature);
    assert_eq!(fast.route(), SharpHistoryRoute::Kinetic);
    assert_eq!(both.route(), SharpHistoryRoute::Kinetic);
    assert!(value(fast.exponent()) < value(plain.exponent()));
    let premise = DriftEntryPremise::assumed(rest(), RadiusWordsV1::ZERO).unwrap();
    let approximate = super::port::approximate;
    let [radius, height] = super::sharp_radius::carried(&plain);
    let mut kinetic = [0.0; 2];
    for (i, history) in [&fast, &both].into_iter().enumerate() {
        evaluate_declared_entry(history, &premise, RadiusWordsV1::ZERO).unwrap();
        let [r, h] = super::sharp_radius::carried(history);
        assert_eq!(r, radius);
        assert!(f(history.growth()) <= f(plain.growth()));
        assert!(approximate(h) <= approximate(height));
        kinetic[i] = approximate(h);
    }
    eprintln!(
        "four cells: curvature exponent {:e}, kinetic {:e}; R_N {:e} on every route, H {:e} curvature, {:e} kinetic, {:e} mixed",
        f(plain.exponent()),
        f(fast.exponent()),
        approximate(radius),
        approximate(height),
        kinetic[0],
        kinetic[1],
    );
}

/// The certified exponent and growth of a matrix history, with its per-mode
/// sums (diagnostics).
pub(super) struct Certified {
    pub(super) exponent: f64,
    pub(super) growth: f64,
    pub(super) modes: [f64; 2],
}

pub(super) fn certified<const C: usize>(
    basis: &SharpBasisV1,
    cells: &[SharpCellAssessment; C],
) -> Certified {
    let history = evaluate_sharp_history(basis, cells, reserve(), &words_above(&joint_sum(cells)))
        .expect("history");
    let modes = std::array::from_fn(|position| {
        let mut sum = value(reserve());
        for cell in cells {
            let w = cell.words();
            sum += value(w.modes[position].rate) * (value(w.end) - value(w.start));
        }
        ratio(&sum)
    });
    Certified {
        exponent: f(history.exponent()),
        growth: f(history.growth()),
        modes,
    }
}

/// The matrix histories of one wind in the curvature and kinetic forms, on
/// the same searched cells.
fn both_forms(model: &Model, label: &str) -> [Certified; 2] {
    let started = Instant::now();
    let searched: Vec<Searched> = (0..CELLS).map(|c| search(model, c)).collect();
    let landed: [SharpCellAssessment; CELLS] = std::array::from_fn(|c| searched[c].assessment);
    let kinetic: [SharpCellAssessment; CELLS] = std::array::from_fn(|c| {
        let p = &searched[c].proposal;
        let cell = Proposal {
            words: kinetic_words(model, &p.words),
            matrix: p.matrix.clone(),
            factor: p.factor.clone(),
        };
        run_in(model, &cell, SharpRateForm::Kinetic).0.unwrap()
    });
    let out = [
        certified(&model.basis, &landed),
        certified(&model.basis, &kinetic),
    ];
    for (form, c) in ["curvature", "kinetic"].iter().zip(&out) {
        eprintln!(
            "{label} matrix {form}: joint exponent {:.8}, growth word {:.6}, modes (1, 0) {:.8} (1, 2) {:.8}",
            c.exponent, c.growth, c.modes[0], c.modes[1]
        );
    }
    eprintln!("{label}: {:?}", started.elapsed());
    out
}

#[test]
#[ignore = "64 cells per wind in both forms; run in release"]
fn kinetic_matrix_history_at_ten_and_five_meters_per_second() {
    let [landed, kinetic] = both_forms(&MODEL_10, "10 m/s");
    // The landed certificate, and the Lean author's floating estimate of
    // the (1, 2) sum with the two-row form, 0.0357346; the certified sum is
    // 2.2e-5 below it.
    assert!((landed.exponent - 0.03685204).abs() < 1e-7);
    assert!(kinetic.exponent < landed.exponent);
    assert!((kinetic.modes[1] - 0.0357346).abs() < 5e-5);
    let [landed, kinetic] = both_forms(&MODEL_5, "5 m/s");
    assert!((landed.exponent - 0.00233305).abs() < 1e-7);
    assert!(kinetic.exponent < landed.exponent);
}
