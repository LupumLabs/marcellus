//! The step profile's layer words on closed-form rows.
//! The tests compare `evaluate_step_layer` with an exact-rational transcription of every
//! field of Lean `LayerClosedRows` at the physical point, on two media with
//! `h != 1` and `k0 != 1`. The transcription's least words are the
//! proposer's (`sharp_allowance::step_words`), word for word; two unit traps
//! (the rows at the model point, and `q^2 = |n|^2`) move them, and the kernel
//! follows the physical rows, not the traps. Least words for the ten layer
//! words and the four root words; the three branches of each far row; a
//! refusal control for every variant; and the binding of a checked layer in
//! the allowance. The chain with checked layers on stepper cells is
//! `sharp_allowance::checked_allowances_chain_through_four_sharp_cells`.
use super::definite::above;
use super::port::approximate;
use super::port_allowance::ratio_to_f64;
use super::sharp::{f, lowered, raised};
use super::sharp_allowance::{
    DEEP, NODE, SHALLOW, Trap, assumed_layers, large, least_candidates, level, readers, step_words,
};
use super::sharp_history::{joint_sum, reserve, words_above};
use super::sharp_radius::{FINE, FINE_CHARGES, FOUR, history, propose};
use super::sharp_support::*;
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::RadiusWordsV1;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use std::sync::LazyLock;
use std::time::{Duration, Instant};

static MEDIA: LazyLock<[Model; 2]> =
    LazyLock::new(|| [DEEP, SHALLOW].map(|medium| model_with(medium, WIND_10)));
static CELLS: LazyLock<[[SharpCellAssessment<'static>; 1]; 2]> =
    LazyLock::new(|| std::array::from_fn(|i| [search(&MEDIA[i], 0).assessment]));

/// The one-cell history of medium `i`.
fn media_history(i: usize) -> SharpHistoryAssessment<'static> {
    let cells = &CELLS[i];
    let candidates = words_above(&joint_sum(cells));
    evaluate_sharp_history(&MEDIA[i].basis, cells, reserve(), &candidates).unwrap()
}

/// Where the transcription reads the rows: Lean's physical point, or a unit
/// trap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Convention {
    Physical,
    /// The model point of `modelWords`: depth `k0 h`, `nu k0^2`,
    /// `q^2 = |n|^2`.
    Model,
    /// `q^2 = |n|^2` at the physical depth: `k0` dropped from `waveSq`.
    Wave,
}

/// The words of Lean `LayerClosedRows b c k`, as exact rationals.
struct Lean {
    h: Q,
    nu: Q,
    q2: Q,
    alpha: Q,
    s: Q,
    psi: Q,
    pi_lo: Q,
    pi_hi: Q,
    g0: Q,
    f0: Q,
    aa: Q,
    a2: Q,
    s3: Q,
    s15: Q,
    eta: Q,
    t1: Q,
    sigma: Q,
}

fn lean(model: &Model, cell: &SharpCellWordsV1, position: usize, at: Convention) -> Lean {
    let k0 = &model.alpha;
    let count = q(model.modes[position].count);
    let (h, nu, q2) = match at {
        Convention::Physical => (
            model.h.clone(),
            model.nu.clone(),
            model.modes[position].q2.clone(),
        ),
        Convention::Model => (k0 * &model.h, k0 * k0 * &model.nu, count),
        Convention::Wave => (model.h.clone(), model.nu.clone(), count),
    };
    Lean {
        h,
        nu,
        q2,
        alpha: k0.clone(),
        s: model.shear.clone(),
        psi: model.psi.clone(),
        pi_lo: model.pi_lo.clone(),
        pi_hi: model.pi_hi.clone(),
        g0: model.g0.clone(),
        f0: model.f0.clone(),
        aa: model.aa.clone(),
        a2: model.a2.clone(),
        s3: model.s3.clone(),
        s15: model.s15.clone(),
        eta: model.eta.clone(),
        t1: value(cell.end),
        sigma: value(cell.root),
    }
}

impl Lean {
    /// `D = nu t1`.
    fn d(&self) -> Q {
        &self.nu * &self.t1
    }

    /// Lean `jetMajorant`: `S (aJ sigma^7 / h^3 + q^2 f0 sigma^5)`,
    /// `aJ = g0 (s15 + 6 s3 psi)`.
    fn jet(&self) -> Q {
        let aj = &self.g0 * (&self.s15 + q(6) * (&self.s3 * &self.psi));
        let s = |n: i32| self.sigma.pow(n);
        &self.s * (aj * s(7) / self.h.pow(3) + &self.q2 * &self.f0 * s(5))
    }

    /// Lean `liftMajorant`.
    fn lift(&self) -> Q {
        let aj = &self.g0 * (&self.s15 + q(6) * (&self.s3 * &self.psi));
        let aa_lift = &self.g0 * (q(6) * (&self.s3 * &self.psi) + q(18) + q(12) * &self.psi);
        let s = |n: i32| self.sigma.pow(n);
        let h3 = self.h.pow(3);
        let (nu, sh, q2) = (&self.nu, &self.s, &self.q2);
        nu * sh * (q2 * &self.g0 * s(1) + (aa_lift * s(3) + q2 * &aj * s(7)) / &h3)
            + nu * sh * q2 * &self.eta * (q2 * s(4) + q(24) * &self.psi * s(6) / &h3)
            + &self.alpha * sh * sh * (&self.aa * s(9) / &h3 + q2 * &self.eta * &self.a2 * s(6))
    }

    /// Lean `farDepth`: `(h (1 - s0))^2 / (4 D)`.
    fn far_depth(&self, s0: &Q) -> Q {
        (&self.h * (q(1) - s0)).pow(2) / (q(4) * self.d())
    }
}

/// Lean `cubicDecay`.
fn cubic_decay(z: &Q) -> Q {
    q(1) / (q(1) + z + z * z / q(2) + z * z * z / q(6))
}

/// A failing row, as the kernel names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fail {
    Root(StepRoot),
    Closed(DriftLayerWord),
    Branch(DriftLayerWord, FarBranch),
}

fn kernel_fail(refusal: &StepLayerRefusal) -> Fail {
    match *refusal {
        StepLayerRefusal::Root { root, .. } => Fail::Root(root),
        StepLayerRefusal::Closed { word, .. } => Fail::Closed(word),
        StepLayerRefusal::Branch { word, branch, .. } => Fail::Branch(word, branch),
        other => panic!("not a row: {other:?}"),
    }
}

/// The far rows, verbatim: `speedFarRow` (`four = false`) or `shearFarRow`
/// on the claimed disjunct; `Err` names the side condition that fails.
fn far_row(l: &Lean, s0: &Q, word: &Q, branch: FarBranch, shear: bool) -> Result<bool, ()> {
    let (h, d2) = (&l.h, l.d().pow(2));
    let s2 = l.s.pow(2);
    match branch {
        FarBranch::Empty if *s0 == q(0) => Ok(q(0) <= *word),
        FarBranch::Far if *s0 < q(1) => {
            let x2 = l.far_depth(s0);
            let c = cubic_decay(&(q(2) * &x2));
            Ok(if shear {
                q(4) * &s2 * &d2 * c <= word * (&l.pi_lo * h.pow(4))
            } else {
                &s2 * &d2 * c <= word * (&l.pi_lo * x2.pow(2) * h.pow(2))
            })
        }
        FarBranch::Whole => Ok(if shear {
            (q(3) - q(8) / &l.pi_hi) * &s2 * &d2 / h.pow(4) <= *word
        } else {
            (q(4) / &l.pi_lo - q(1)) * &s2 * &d2 / h.pow(2) <= *word
        }),
        _ => Err(()),
    }
}

/// The first field of `LayerClosedRows` that fails at the words, in the
/// kernel's order, each transcribed from the Lean field.
fn first_failing(l: &Lean, w: &DriftLayerWordsV1, r: &StepLayerCandidatesV1) -> Option<Fail> {
    use DriftLayerWord as W;
    let (h, s, psi, sigma) = (&l.h, &l.s, &l.psi, &l.sigma);
    let d = l.d();
    let [half, two, inverse, rw] = [r.half, r.two, r.inverse, r.weight].map(value);
    let s0 = value(w.level);
    assert!(q(0) <= s0 && s0 <= q(1), "levelRow");
    let jet = l.jet() * &inverse / (&l.q2 * h);
    let rows = [
        (
            q(0) < half && q(1) <= q(2) * half.pow(2),
            Fail::Root(StepRoot::Half),
        ),
        (q(0) <= two && q(2) <= two.pow(2), Fail::Root(StepRoot::Two)),
        (
            q(0) <= inverse && q(1) <= inverse.pow(2) * h,
            Fail::Root(StepRoot::Inverse),
        ),
        (
            q(0) <= rw && value(w.weight) <= rw.pow(2),
            Fail::Root(StepRoot::Weight),
        ),
        (
            q(4) * s.pow(2) * &d * sigma.pow(2) * psi * &half / h <= value(w.weight),
            Fail::Closed(W::Weight),
        ),
        (
            (q(4) / &l.pi_lo - q(1)) * s.pow(2) * d.pow(2) / h.pow(2) <= value(w.speed),
            Fail::Closed(W::Speed),
        ),
        (
            (q(3) - q(8) / &l.pi_hi) * s.pow(2) * d.pow(2) / h.pow(4) <= value(w.shear),
            Fail::Closed(W::Shear),
        ),
    ];
    for (holds, fail) in rows {
        if !holds {
            return Some(fail);
        }
    }
    let far = [
        (W::SpeedFar, w.speed_far, r.speed_far, false),
        (W::ShearFar, w.shear_far, r.shear_far, true),
    ];
    for (name, word, branch, shear) in far {
        match far_row(l, &s0, &value(word), branch, shear) {
            Err(()) => return Some(Fail::Branch(name, branch)),
            Ok(false) => return Some(Fail::Closed(name)),
            Ok(true) => {}
        }
    }
    let rows = [
        (
            q(16) * &two / q(15) * psi * s * &d * sigma * &inverse / h <= value(w.mass),
            W::Mass,
        ),
        (
            q(2) * s * sigma.pow(2) * psi <= value(w.surface),
            W::Surface,
        ),
        (
            (q(2) * s * &d / h + &jet).pow(2) <= value(w.carry),
            W::Carry,
        ),
        (
            (q(2) + q(4) / &l.pi_lo) * s.pow(2) * d.pow(2) / h.pow(2) + &rw * &jet
                <= value(w.cross),
            W::Cross,
        ),
        (l.lift() * &inverse <= value(w.lift), W::Lift),
    ];
    rows.into_iter()
        .find(|(holds, _)| !holds)
        .map(|(_, name)| Fail::Closed(name))
}

/// The least binary64 `x` with `x^2 >= target`.
fn root_word(target: &Q) -> u64 {
    least(ratio_to_f64(target).sqrt().max(f64::MIN_POSITIVE), |x| {
        x * x >= *target
    })
    .to_bits()
}

/// The far form of a claimed branch at `s0 < 1`, or the whole form.
fn far_form(l: &Lean, s0: &Q, branch: FarBranch, shear: bool) -> Q {
    let (h, s2, d2) = (&l.h, l.s.pow(2), l.d().pow(2));
    match branch {
        FarBranch::Empty => q(0),
        FarBranch::Whole if shear => (q(3) - q(8) / &l.pi_hi) * s2 * d2 / h.pow(4),
        FarBranch::Whole => (q(4) / &l.pi_lo - q(1)) * s2 * d2 / h.pow(2),
        FarBranch::Far => {
            let x2 = l.far_depth(s0);
            let c = cubic_decay(&(q(2) * &x2));
            if shear {
                q(4) * s2 * d2 * c / (&l.pi_lo * h.pow(4))
            } else {
                s2 * d2 * c / (&l.pi_lo * x2.pow(2) * h.pow(2))
            }
        }
    }
}

/// The least words of the transcribed rows at `node`, each far word the
/// smaller of its far and whole forms, on the root words `half`, `two`,
/// `inverse` of `roots` and the least weight root.
fn least_words(
    l: &Lean,
    node: usize,
    roots: &StepLayerCandidatesV1,
) -> (DriftLayerWordsV1, StepLayerCandidatesV1) {
    let (h, s, psi, sigma) = (&l.h, &l.s, &l.psi, &l.sigma);
    let d = l.d();
    let [half, two, inverse] = [roots.half, roots.two, roots.inverse].map(value);
    let s0 = value(level(node));
    let pick = |shear: bool| -> (Q, FarBranch) {
        if node == 0 {
            return (q(0), FarBranch::Empty);
        }
        let whole = far_form(l, &s0, FarBranch::Whole, shear);
        if node == 9 {
            return (whole, FarBranch::Whole);
        }
        let far = far_form(l, &s0, FarBranch::Far, shear);
        if far < whole {
            (far, FarBranch::Far)
        } else {
            (whole, FarBranch::Whole)
        }
    };
    let (speed_far, speed_branch) = pick(false);
    let (shear_far, shear_branch) = pick(true);
    let weight = above(&(q(4) * s.pow(2) * &d * sigma.pow(2) * psi * &half / h));
    let rw = root_word(&value(weight));
    let jet = l.jet() * &inverse / (&l.q2 * h);
    let words = DriftLayerWordsV1 {
        level: level(node),
        weight,
        carry: above(&(q(2) * s * &d / h + &jet).pow(2)),
        cross: above(
            &((q(2) + q(4) / &l.pi_lo) * s.pow(2) * d.pow(2) / h.pow(2) + value(rw) * &jet),
        ),
        speed: above(&far_form(l, &s0, FarBranch::Whole, false)),
        speed_far: above(&speed_far),
        shear: above(&far_form(l, &s0, FarBranch::Whole, true)),
        shear_far: above(&shear_far),
        mass: above(&(q(16) * &two / q(15) * psi * s * &d * sigma * &inverse / h)),
        lift: above(&(l.lift() * &inverse)),
        surface: above(&(q(2) * s * sigma.pow(2) * psi)),
    };
    let candidates = StepLayerCandidatesV1 {
        weight: rw,
        speed_far: speed_branch,
        shear_far: shear_branch,
        ..*roots
    };
    (words, candidates)
}

const WORDS: [DriftLayerWord; 10] = [
    DriftLayerWord::Weight,
    DriftLayerWord::Carry,
    DriftLayerWord::Cross,
    DriftLayerWord::Speed,
    DriftLayerWord::SpeedFar,
    DriftLayerWord::Shear,
    DriftLayerWord::ShearFar,
    DriftLayerWord::Mass,
    DriftLayerWord::Lift,
    DriftLayerWord::Surface,
];

const ROOTS: [StepRoot; 4] = [
    StepRoot::Half,
    StepRoot::Two,
    StepRoot::Inverse,
    StepRoot::Weight,
];

fn slot(w: &mut DriftLayerWordsV1, name: DriftLayerWord) -> &mut u64 {
    use DriftLayerWord as W;
    match name {
        W::Weight => &mut w.weight,
        W::Carry => &mut w.carry,
        W::Cross => &mut w.cross,
        W::Speed => &mut w.speed,
        W::SpeedFar => &mut w.speed_far,
        W::Shear => &mut w.shear,
        W::ShearFar => &mut w.shear_far,
        W::Mass => &mut w.mass,
        W::Lift => &mut w.lift,
        W::Surface => &mut w.surface,
    }
}

fn root_slot(r: &mut StepLayerCandidatesV1, root: StepRoot) -> &mut u64 {
    match root {
        StepRoot::Half => &mut r.half,
        StepRoot::Two => &mut r.two,
        StepRoot::Inverse => &mut r.inverse,
        StepRoot::Weight => &mut r.weight,
    }
}

/// Deterministic steps in `-2..=2`.
struct Steps(u64);

impl Steps {
    fn next(&mut self) -> i64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 40) % 5) as i64 - 2
    }
}

/// `bits` moved by `delta` ulps; a zero word stays zero.
fn moved(bits: u64, delta: i64) -> u64 {
    if bits == 0 {
        return 0;
    }
    (bits as i64 + delta) as u64
}

/// The kernel's failing row, or none.
fn verdict(
    history: &SharpHistoryAssessment,
    position: usize,
    w: &DriftLayerWordsV1,
    r: &StepLayerCandidatesV1,
) -> Option<Fail> {
    let mode = SHARP_MODES[position];
    evaluate_step_layer(history, 0, mode, w, r)
        .err()
        .map(|refusal| kernel_fail(&refusal))
}

/// On both media and modes: the transcription's least words are the
/// proposer's at five levels, the kernel accepts them and 12 perturbations
/// each within two ulps agree with the transcription; at the proposer's
/// level each word and root one ulp low is refused at its own row; each unit
/// trap moves the least words, and on the trap's words the kernel's verdict
/// is the physical transcription's.
#[test]
fn step_layer_rows_are_the_lean_rows_at_the_physical_point() {
    large(physical_rows);
}

fn physical_rows() {
    for i in 0..2 {
        let model = &MEDIA[i];
        let history = media_history(i);
        let cell = *history.words(0).unwrap();
        let (mut bits, mut spent, mut calls) = (0, Duration::ZERO, 0);
        let mut outcomes = [0; 2];
        let mut seed = Steps(41 + i as u64);
        for (position, mode) in SHARP_MODES.into_iter().enumerate() {
            let l = lean(model, &cell, position, Convention::Physical);
            for node in [0, 1, 5, 8, 9] {
                let (w, r) = step_words(model, position, &cell, node);
                assert_eq!(least_words(&l, node, &r), (w, r), "node {node}");
                assert_eq!(first_failing(&l, &w, &r), None);
                let started = Instant::now();
                let step = evaluate_step_layer(&history, 0, mode, &w, &r).unwrap();
                spent += started.elapsed();
                calls += 1;
                bits = bits.max(step.statistics().maximum_intermediate_bits);
                assert_eq!((*step.words(), *step.candidates()), (w, r));
                assert_eq!(
                    (step.position(), step.mode(), *step.cell()),
                    (0, mode, cell)
                );
                for case in 0..12 {
                    // Odd cases move every word and root; even cases only
                    // raise the words the root rows do not read, so that
                    // some sets are accepted.
                    let (mut pw, mut pr) = (w, r);
                    for name in WORDS {
                        let delta = seed.next();
                        let word = slot(&mut pw, name);
                        if case % 2 == 1 {
                            *word = moved(*word, delta);
                        } else if name != DriftLayerWord::Weight {
                            *word = moved(*word, delta.abs());
                        }
                    }
                    for root in ROOTS {
                        let delta = seed.next();
                        if case % 2 == 1 {
                            let word = root_slot(&mut pr, root);
                            *word = moved(*word, delta);
                        }
                    }
                    let (kernel, transcribed) = (
                        verdict(&history, position, &pw, &pr),
                        first_failing(&l, &pw, &pr),
                    );
                    assert_eq!(kernel, transcribed, "node {node}, case {case}");
                    outcomes[usize::from(kernel.is_some())] += 1;
                }
            }
            let (w, r) = step_words(model, position, &cell, NODE);
            assert_eq!((r.speed_far, r.shear_far), (FarBranch::Far, FarBranch::Far));
            for name in WORDS {
                let mut low = w;
                *slot(&mut low, name) = lowered(*slot(&mut low, name));
                assert_eq!(first_failing(&l, &low, &r), Some(Fail::Closed(name)));
                assert_eq!(
                    verdict(&history, position, &low, &r),
                    Some(Fail::Closed(name))
                );
            }
            for root in ROOTS {
                let mut low = r;
                *root_slot(&mut low, root) = lowered(*root_slot(&mut low, root));
                assert_eq!(first_failing(&l, &w, &low), Some(Fail::Root(root)));
                assert_eq!(
                    verdict(&history, position, &w, &low),
                    Some(Fail::Root(root))
                );
            }
            for at in [Convention::Model, Convention::Wave] {
                traps(&history, model, &cell, position, at, (&w, &r));
            }
        }
        assert!(outcomes[0] > 0 && outcomes[1] > 0, "{outcomes:?}");
        eprintln!(
            "h {}, k0 {}: step layer {:.2} ms per call over {calls}, bits {bits}; perturbed sets accepted {}, refused {}",
            model.basis.premises.parameters.map(f)[0],
            model.basis.premises.parameters.map(f)[5],
            spent.as_secs_f64() * 1e3 / calls as f64,
            outcomes[0],
            outcomes[1],
        );
    }
}

/// Each unit trap moves the least words it should, and with any one trap
/// word in place of the proposer's the kernel's verdict is the physical
/// transcription's, and differs from the trap's at least once. Under the
/// model point the shear words and the surface word do not move: `D^2 / h^4`,
/// `h^2 / D` and `S sigma^2 psi` are invariant under `h -> k0 h`,
/// `nu -> k0^2 nu`.
fn traps(
    history: &SharpHistoryAssessment,
    model: &Model,
    cell: &SharpCellWordsV1,
    position: usize,
    at: Convention,
    (w, r): (&DriftLayerWordsV1, &StepLayerCandidatesV1),
) {
    use DriftLayerWord as W;
    let l = lean(model, cell, position, Convention::Physical);
    let trap = lean(model, cell, position, at);
    let (tw, _) = least_words(&trap, NODE, r);
    let get = |w: &DriftLayerWordsV1, name| *slot(&mut w.clone(), name);
    let moves: Vec<DriftLayerWord> = WORDS
        .into_iter()
        .filter(|&name| get(&tw, name) != get(w, name))
        .collect();
    let expected: &[DriftLayerWord] = match at {
        Convention::Model => &[
            W::Weight,
            W::Carry,
            W::Cross,
            W::Speed,
            W::SpeedFar,
            W::Mass,
            W::Lift,
        ],
        _ => &[W::Carry, W::Cross, W::Lift],
    };
    assert_eq!(moves, expected, "{at:?}");
    let mut disagree = 0;
    for name in moves {
        let (mut x, mut xr) = (*w, *r);
        *slot(&mut x, name) = get(&tw, name);
        if name == W::Weight {
            xr.weight = root_word(&value(x.weight));
        }
        let kernel = verdict(history, position, &x, &xr);
        assert_eq!(kernel, first_failing(&l, &x, &xr), "{at:?} {name:?}");
        if kernel != first_failing(&trap, &x, &xr) {
            disagree += 1;
        }
    }
    assert!(disagree > 0, "{at:?}");
}

/// The three disjuncts of each far row at the levels that decide them,
/// against the transcription: `Empty` only at `s0 = 0`, `Far` only at
/// `s0 < 1`, `Whole` anywhere; each at its least word, and one ulp low.
#[test]
fn far_rows_check_the_claimed_branch() {
    large(far_branches);
}

/// The word a far case proposes.
#[derive(Clone, Copy, Debug)]
enum Proposed {
    Zero,
    Least,
    Low,
    /// The whole form, for a branch whose own form is undefined there.
    WholeWord,
}

fn far_branches() {
    use FarBranch::{Empty, Far, Whole};
    use Proposed::{Least, Low, WholeWord, Zero};
    let model = &MEDIA[0];
    let history = media_history(0);
    let cell = *history.words(0).unwrap();
    for position in 0..2 {
        let l = lean(model, &cell, position, Convention::Physical);
        for (name, shear) in [
            (DriftLayerWord::SpeedFar, false),
            (DriftLayerWord::ShearFar, true),
        ] {
            let cases = [
                (0, Empty, Zero, None),
                (0, Empty, WholeWord, None),
                (5, Empty, WholeWord, Some(Fail::Branch(name, Empty))),
                (9, Whole, Least, None),
                (9, Whole, Low, Some(Fail::Closed(name))),
                (5, Whole, Least, None),
                (0, Whole, Zero, Some(Fail::Closed(name))),
                (5, Far, Least, None),
                (5, Far, Low, Some(Fail::Closed(name))),
                (9, Far, WholeWord, Some(Fail::Branch(name, Far))),
                (0, Far, Least, None),
                (0, Far, Low, Some(Fail::Closed(name))),
            ];
            for (node, branch, proposed, expected) in cases {
                let (mut w, mut r) = step_words(model, position, &cell, node);
                let s0 = value(w.level);
                let word = match proposed {
                    Zero => 0,
                    WholeWord => above(&far_form(&l, &s0, Whole, shear)),
                    Least => above(&far_form(&l, &s0, branch, shear)),
                    Low => lowered(above(&far_form(&l, &s0, branch, shear))),
                };
                *slot(&mut w, name) = word;
                if shear {
                    r.shear_far = branch;
                } else {
                    r.speed_far = branch;
                }
                let label = format!("{name:?} node {node} {branch:?} {proposed:?}");
                assert_eq!(first_failing(&l, &w, &r), expected, "{label}");
                assert_eq!(verdict(&history, position, &w, &r), expected, "{label}");
            }
        }
    }
}

/// Controls: every refusal variant of the step layer once on the four
/// sharp cells at 10 m/s, and the binding of a checked layer in the
/// allowance: another cell, another mode, another basis.
#[test]
fn step_layer_refuses_each_failing_check() {
    large(refusals);
}

fn refusals() {
    use StepLayerRefusal as R;
    let history = history();
    let model = &*MODEL_10;
    let position = 1;
    let cell = *history.words(position).unwrap();
    let (w, r) = step_words(model, 0, &cell, NODE);
    let run = |mode: usize, w: &DriftLayerWordsV1, r: &StepLayerCandidatesV1| {
        evaluate_step_layer(&history, position, mode, w, r)
    };
    let mine = run(0, &w, &r).unwrap();
    assert!(matches!(
        evaluate_step_layer(&history, 4, 0, &w, &r),
        Err(R::Cell { position: 4 })
    ));
    for mode in [1, 3] {
        assert!(matches!(run(mode, &w, &r), Err(R::Mode { mode: m }) if m == mode));
    }
    for off in [
        0.5_f64.to_bits(),
        raised(level(NODE)),
        (-0.25_f64).to_bits(),
    ] {
        let mut moved = w;
        moved.level = off;
        assert!(
            matches!(run(2, &moved, &r), Err(R::Level { mode: 2 })),
            "{off:x}"
        );
    }
    for (k, name) in WORDS.into_iter().enumerate() {
        let mut bad = w;
        *slot(&mut bad, name) = if k % 2 == 0 { f64::NAN } else { -1e-3 }.to_bits();
        let refused = run(2, &bad, &r).err().unwrap();
        assert!(
            matches!(refused, R::Word { mode: 2, word } if word == name),
            "{refused:?}"
        );
    }
    for (k, root) in ROOTS.into_iter().enumerate() {
        let mut bad = r;
        *root_slot(&mut bad, root) = if k % 2 == 0 { f64::INFINITY } else { -0.0 }.to_bits();
        let refused = run(0, &w, &bad).err().unwrap();
        assert!(
            matches!(refused, R::RootWord { mode: 0, root: got } if got == root),
            "{refused:?}"
        );
        let mut low = r;
        *root_slot(&mut low, root) = lowered(*root_slot(&mut low, root));
        let refused = run(0, &w, &low).err().unwrap();
        assert!(
            matches!(refused, R::Root { mode: 0, root: got } if got == root),
            "{refused:?}"
        );
    }
    for name in WORDS {
        let mut low = w;
        *slot(&mut low, name) = lowered(*slot(&mut low, name));
        let refused = run(0, &low, &r).err().unwrap();
        assert!(
            matches!(refused, R::Closed { mode: 0, word } if word == name),
            "{refused:?}"
        );
    }
    let (top, mut far) = step_words(model, 0, &cell, 9);
    far.speed_far = FarBranch::Far;
    assert!(matches!(
        run(0, &top, &far),
        Err(R::Branch {
            mode: 0,
            word: DriftLayerWord::SpeedFar,
            branch: FarBranch::Far
        })
    ));
    let mut empty = r;
    empty.shear_far = FarBranch::Empty;
    assert!(matches!(
        run(0, &w, &empty),
        Err(R::Branch {
            mode: 0,
            word: DriftLayerWord::ShearFar,
            branch: FarBranch::Empty
        })
    ));
    binding(&history, model, position, mine);
}

/// The four sharp cells at 10 m/s under a basis whose shear word is
/// `146 s^-1` below the cells' `147 s^-1`: every cell row of the higher
/// shear's words passes there, so the history has the same parameters and
/// cell words under another basis. With its model.
pub(super) fn lower_shear() -> (&'static Model, SharpHistoryAssessment<'static>) {
    let low: &'static Model = Box::leak(Box::new(super::sharp_support::model(146.0)));
    let cells: &'static [SharpCellAssessment<'static>; 4] =
        Box::leak(Box::new(std::array::from_fn(|c| {
            let lambda = f(FOUR[c].words().lambda);
            let p = proposal(&MODEL_10, c, lambda);
            assert_eq!(p.words, *FOUR[c].words());
            let form = SharpRateForm::Curvature;
            evaluate_sharp_cell(&low.basis, &p.words, &p.matrix, &p.factor, form).unwrap()
        })));
    let candidates = words_above(&joint_sum(cells));
    let history = evaluate_sharp_history(&low.basis, cells, reserve(), &candidates).unwrap();
    (low, history)
}

/// The allowance admits a checked layer only on its basis, cell and mode,
/// and records the route of each mode.
fn binding(history: &SharpHistoryAssessment, model: &Model, position: usize, mine: StepLayer) {
    use DriftAllowanceRefusal as R;
    let n = 4 * position + 1;
    let packet = &FINE[n].packet;
    let cell = *history.words(position).unwrap();
    let words = [0, 1].map(|i| step_words(model, i, &cell, NODE).0);
    let moments = readers(packet, NODE);
    let least = least_candidates(packet, &words, &moments, Trap::None);
    let other = step_words(model, 1, &cell, NODE);
    let theirs =
        evaluate_step_layer(history, position, SHARP_MODES[1], &other.0, &other.1).unwrap();
    let mixed = [DriftLayer::Step(&mine), DriftLayer::Assumed(words[1])];
    let accepted = evaluate_drift_allowance(history, position, packet, &mixed, &least).unwrap();
    assert_eq!(accepted.layers(), [LayerRoute::Step, LayerRoute::Assumed]);
    let both = [DriftLayer::Step(&mine), DriftLayer::Step(&theirs)];
    let checked = evaluate_drift_allowance(history, position, packet, &both, &least).unwrap();
    let plain = assumed_layers(&words);
    let premised = evaluate_drift_allowance(history, position, packet, &plain, &least).unwrap();
    assert_eq!(checked.layers(), [LayerRoute::Step; 2]);
    assert_eq!(premised.layers(), [LayerRoute::Assumed; 2]);
    assert_eq!(
        (checked.words(), checked.modes()),
        (premised.words(), premised.modes())
    );
    // Another mode's layer in this mode's slot.
    let swapped = [DriftLayer::Step(&theirs), DriftLayer::Step(&mine)];
    assert!(matches!(
        evaluate_drift_allowance(history, position, packet, &swapped, &least),
        Err(R::ForeignLayer { mode: 0 })
    ));
    // Another sharp cell: this cell's layer at the next position.
    let next = &FINE[n + 4].packet;
    let elsewhere = [DriftLayer::Assumed(words[0]), DriftLayer::Step(&theirs)];
    assert!(matches!(
        evaluate_drift_allowance(history, position + 1, next, &elsewhere, &least),
        Err(R::ForeignLayer { mode: 2 })
    ));
    // Another basis: the same parameters and cell words under a lower shear.
    let (low, foreign) = lower_shear();
    assert_eq!(foreign.words(position), history.words(position));
    assert!(matches!(
        evaluate_drift_allowance(&foreign, position, packet, &both, &least),
        Err(R::ForeignLayer { mode: 0 })
    ));
    // The lower shear's least layer words: checked there, below the closed
    // forms of the higher shear.
    let lower = [0, 1].map(|i| {
        let (w, r) = step_words(low, i, &cell, NODE);
        let refused = evaluate_step_layer(history, position, SHARP_MODES[i], &w, &r);
        assert!(
            matches!(refused, Err(StepLayerRefusal::Closed { .. })),
            "{refused:?}"
        );
        evaluate_step_layer(&foreign, position, SHARP_MODES[i], &w, &r).unwrap()
    });
    let own = [DriftLayer::Step(&lower[0]), DriftLayer::Step(&lower[1])];
    let words = lower.map(|step| *step.words());
    let small = least_candidates(packet, &words, &moments, Trap::None);
    let there = evaluate_drift_allowance(&foreign, position, packet, &own, &small).unwrap();
    assert!(approximate(there.words()) < approximate(checked.words()));
    // The step admits the allowance of its own history only: the lower
    // shear's, with the same parameters, cell words, start and packet, is
    // refused, the own one accepted.
    let prior = &super::sharp_radius::chain(
        history,
        &FINE[..n],
        &FINE_CHARGES[..n],
        &[RadiusWordsV1::ZERO; 5],
    )[n];
    let step = |allowance: &DriftAllowance| {
        let candidates = propose(prior.words(), &FINE_CHARGES[n], allowance.words());
        evaluate_drift_step(
            prior,
            packet,
            &FINE[n].dual,
            DriftStepAllowance::Checked(allowance),
            &candidates,
        )
    };
    step(&checked).unwrap();
    assert!(matches!(
        step(&there),
        Err(DriftRadiusRefusal::Allowance { step: 5 })
    ));
}
