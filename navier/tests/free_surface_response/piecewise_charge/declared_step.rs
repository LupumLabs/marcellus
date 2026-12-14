//! The declared route of the sharp lane's radius on the actual stepper: the
//! declared allowance (Lean `cellTraction_le_of_rows`,
//! `cellMismatch_le_of_rows`) and the root-form step (Lean
//! `DeclaredRadiusRows`) over four water cells of 1/8 s in the step-drift
//! history at 10 m/s. Zero declared words step wherever the landed step with
//! a zero allowance steps, to the same radius up to rounding; with traction
//! the root form is below the outside form; a refusal control for every new
//! variant. Mixed histories are refused by type (compile-fail doc tests on
//! `DeclaredRadius`).
use super::declared::{large, linear_load};
use super::port::{approximate, upper, words};
use super::port_allowance::{Solved, below, ratio_to_f64, upper_root};
use super::sharp::{f, raised};
use super::sharp_allowance::{NODE, Trap, layer_words, lean_least, lean_point, lean_words, level};
use super::sharp_radius::{CHARGES, WATER, chain, height, history};
use super::sharp_support::MODEL_10;
use super::*;
use navier::free_surface::response::MODES;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use navier::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusWordsV1,
};

fn value_of(w: RadiusWordsV1) -> Q {
    super::port::exact(w)
}

fn upper_of(x: &Q) -> RadiusWordsV1 {
    upper(x, ratio_to_f64(x))
}

/// Premise words of no difference and no surface speed.
pub(super) fn quiet() -> [DeclaredLayer<'static>; 2] {
    let difference = DriftLayerWordsV1 {
        level: level(NODE),
        weight: 0,
        carry: 0,
        cross: 0,
        speed: 0,
        speed_far: 0,
        shear: 0,
        shear_far: 0,
        mass: 0,
        lift: 0,
        surface: 0,
    };
    [DeclaredLayer {
        difference: DriftLayer::Assumed(difference),
        surface: 0,
    }; 2]
}

/// The surrogate is nine tenths of the step profile of the sharp cell at
/// `position`: the difference has a tenth of its linear words and a
/// hundredth of its quadratic ones; the surface word is the profile's own.
fn tenth(position: usize) -> [DeclaredLayer<'static>; 2] {
    let cell = *history().cell(position).unwrap().words();
    std::array::from_fn(|i| {
        let full = layer_words(&MODEL_10, i, &cell, NODE);
        let square = |w: u64| (f(w) / 100.0).to_bits();
        let linear = |w: u64| (f(w) / 10.0).to_bits();
        DeclaredLayer {
            difference: DriftLayer::Assumed(DriftLayerWordsV1 {
                level: full.level,
                weight: square(full.weight),
                carry: square(full.carry),
                cross: square(full.cross),
                speed: square(full.speed),
                speed_far: square(full.speed_far),
                shear: square(full.shear),
                shear_far: square(full.shear_far),
                mass: linear(full.mass),
                lift: linear(full.lift),
                surface: linear(full.surface),
            }),
            surface: full.surface,
        }
    })
}

/// The proposer's least words of the declared allowance of `packet`, with
/// the crosswind mismatch word `crosswind`.
pub(super) fn allowance_candidates(
    packet: &PiecewiseCellWordsV1,
    words: &[DeclaredLayer<'_>; 2],
    rho: [RadiusWordsV1; 2],
    crosswind: RadiusWordsV1,
) -> DeclaredAllowanceCandidatesV1 {
    let moments = super::sharp_allowance::readers(packet, NODE);
    let k0 = word(packet.parameters[5]);
    let modes = std::array::from_fn(|i| {
        let point = lean_point(packet, i, Trap::None);
        let layer = lean_words(packet, words[i].difference.words(), Trap::None);
        let difference = lean_least(&point, &layer, &moments[i]);
        let speed = &k0 * word(words[i].surface);
        let traction = value_of(difference.traction) * speed * value_of(difference.height);
        let mismatch = value_of(difference.allowance) + value_of(rho[i]);
        DeclaredModeCandidatesV1 {
            difference,
            traction: upper_of(&traction),
            mismatch: upper_of(&mismatch),
        }
    });
    DeclaredAllowanceCandidatesV1 { modes, crosswind }
}

/// The proposer's least words of the declared step from `prior`.
pub(super) fn step_candidates(
    prior: RadiusWordsV1,
    packet: &PiecewiseCellWordsV1,
    charge: &DeclaredCellCharge,
    allowance: &DeclaredAllowance,
) -> DeclaredStepCandidatesV1 {
    let charges: [RadiusWordsV1; MODES] =
        std::array::from_fn(|m| upper_of(&ratio(&charge.modes()[m])));
    let total: Q = charges.iter().map(|w| value_of(*w)).sum();
    let charge_root = upper_root(&(total / q(2)));
    let quadrature = |w: [RadiusWordsV1; 2], c: RadiusWordsV1| {
        (value_of(w[0]).pow(2) + value_of(w[1]).pow(2) + value_of(c).pow(2)) / q(2)
    };
    let traction_root = upper_root(&quadrature(allowance.traction(), RadiusWordsV1::ZERO));
    let x = value_of(prior);
    let lifted = value_of(charge_root) + value_of(traction_root);
    let combined_root = upper_root(&(&x * &x + &lifted * &lifted));
    let kinematic_root = upper_root(&(word(packet.duration) * ratio(charge.kinematic()) / q(2)));
    let mismatch_root = upper_root(&quadrature(allowance.mismatch(), allowance.crosswind()));
    let next =
        upper_of(&(value_of(combined_root) + value_of(kinematic_root) + value_of(mismatch_root)));
    DeclaredStepCandidatesV1 {
        charges,
        charge_root,
        traction_root,
        combined_root,
        kinematic_root,
        mismatch_root,
        next,
    }
}

/// One checked declared step: its allowance, charge and candidates.
pub(super) struct Checked {
    allowance: DeclaredAllowance,
    charge: DeclaredCellCharge,
    candidates: DeclaredStepCandidatesV1,
}

fn checked(
    history: &SharpHistoryAssessment,
    prior: &DeclaredRadius,
    cell: &Solved,
    declared: &DeclaredLoadWordsV1,
    words: &[DeclaredLayer<'static>; 2],
    rho: [RadiusWordsV1; 2],
) -> Checked {
    let packet = &cell.packet;
    let position = prior.cell();
    let remainder =
        ProjectionRemainderPremise::assumed(position, packet.start, declared, rho).unwrap();
    // The linear loads of these tests declare no crosswind load: its price
    // and mismatch word are zero.
    let candidates = allowance_candidates(packet, words, rho, RadiusWordsV1::ZERO);
    let allowance = evaluate_declared_allowance(
        history,
        position,
        packet,
        declared,
        words,
        &remainder,
        &candidates,
    )
    .unwrap();
    let charge = evaluate_declared_charge(packet, &cell.dual, declared).unwrap();
    let candidates = step_candidates(prior.words(), packet, &charge, &allowance);
    Checked {
        allowance,
        charge,
        candidates,
    }
}

fn rest() -> [PiecewiseModeWords; MODES] {
    empty(super::port::BENCHMARK, 1.0).source
}

pub(super) fn entry<'b>(history: &SharpHistoryAssessment<'b>) -> DeclaredRadius<'b> {
    let premise = DriftEntryPremise::assumed(rest(), RadiusWordsV1::ZERO).unwrap();
    evaluate_declared_entry(history, &premise, RadiusWordsV1::ZERO).unwrap()
}

/// The declared chain over `cells` from the exact start, with the step
/// words of every cell.
pub(super) fn declared_chain<'b>(
    history: &SharpHistoryAssessment<'b>,
    cells: &[Solved],
    declared: &DeclaredLoadWordsV1,
    rho: [RadiusWordsV1; 2],
    premise: fn(usize) -> [DeclaredLayer<'static>; 2],
) -> (Vec<DeclaredRadius<'b>>, Vec<Checked>) {
    let mut radii = vec![entry(history)];
    let mut steps = Vec::new();
    for cell in cells {
        let prior = radii.last().unwrap();
        let words = premise(prior.cell());
        let step = checked(history, prior, cell, declared, &words, rho);
        let next = evaluate_declared_step(
            prior,
            &cell.packet,
            &cell.dual,
            declared,
            &step.allowance,
            &step.candidates,
        )
        .unwrap();
        radii.push(next);
        steps.push(step);
    }
    (radii, steps)
}

/// Zero declared words, no difference, no surface speed and no remainder:
/// `T = Z = 0`, and the root form is the landed recursion with a zero
/// allowance. It steps on every cell the landed step does, to the same
/// radius up to the rounding of its extra words.
#[test]
fn zero_declared_words_step_where_the_landed_step_steps() {
    large(zero_words);
}

fn zero_words() {
    let history = history();
    let landed = chain(&history, &WATER, &CHARGES, &[RadiusWordsV1::ZERO; 4]);
    let zero = DeclaredLoadWordsV1::ZERO;
    let (radii, steps) = declared_chain(&history, &WATER, &zero, [RadiusWordsV1::ZERO; 2], |_| {
        quiet()
    });
    for n in 0..4 {
        assert_eq!(steps[n].allowance.traction(), [RadiusWordsV1::ZERO; 2]);
        assert_eq!(steps[n].allowance.mismatch(), [RadiusWordsV1::ZERO; 2]);
        let (ours, theirs) = (
            value_of(radii[n + 1].words()),
            value_of(landed[n + 1].words()),
        );
        let gap = ratio_to_f64(&((&ours - &theirs) / &theirs));
        eprintln!(
            "cell {n}: declared R {:.6e}, landed R {:.6e}, relative gap {gap:.2e}",
            approximate(radii[n + 1].words()),
            approximate(landed[n + 1].words())
        );
        assert!(gap.abs() <= 2f64.powi(-44));
        assert_eq!(radii[n + 1].cell(), landed[n + 1].cell());
        assert_eq!(radii[n + 1].stepped(), n + 1);
    }
    let top = height(&landed[4]);
    let read = evaluate_declared_readout(&radii[4], upper_of(&(value_of(top) * q(2)))).unwrap();
    assert_eq!(read.history().growth(), history.growth());
}

/// Nonzero declared words, a surrogate at nine tenths of the profile and a
/// remainder word: every step admits its words, at the root form of its
/// words up to rounding. On the words, per mode the claimed
/// `sqrt(X^2 + (sqrt I + T)^2) <= sqrt(X^2 + I) + T` and its joint form
/// with `sqrt(sum I / 2)` and `Ta`; over the modes the outside form
/// `sqrt(R^2 + I/2) + sqrt(D K/2) + sqrt(sum (T + Z)^2) / sqrt 2` is printed
/// beside it: neither joint form dominates the other (Lean `DriftDeclared`).
#[test]
fn declared_steps_put_the_traction_inside_the_root() {
    large(traction_inside);
}

fn traction_inside() {
    let history = history();
    let declared = linear_load(1e-6);
    let rho = [words(1e-7), words(2e-7)];
    let (radii, steps) = declared_chain(&history, &WATER, &declared, rho, tenth);
    for (n, step) in steps.iter().enumerate() {
        let x = approximate(radii[n].words());
        let c = &step.candidates;
        let t = step.allowance.traction().map(approximate);
        let z = step.allowance.mismatch().map(approximate);
        let i: [f64; MODES] = c.charges.map(approximate);
        for (k, m) in SHARP_MODES.into_iter().enumerate() {
            let inside = (x * x + (i[m].sqrt() + t[k]).powi(2)).sqrt();
            let outside = (x * x + i[m]).sqrt() + t[k];
            assert!(inside <= outside * (1.0 + 1e-15), "cell {n}, mode {m}");
        }
        let total: f64 = i.iter().sum();
        let dk = f(WATER[n].packet.duration) * ratio_to_f64(&ratio(step.charge.kinematic()));
        let kinematic = (dk / 2.0).sqrt();
        let outer = (x * x + total / 2.0).sqrt()
            + kinematic
            + ((t[0] + z[0]).powi(2) + (t[1] + z[1]).powi(2)).sqrt() / 2f64.sqrt();
        let ta = ((t[0] * t[0] + t[1] * t[1]) / 2.0).sqrt();
        let lifted = (x * x + ((total / 2.0).sqrt() + ta).powi(2)).sqrt();
        assert!(lifted <= ((x * x + total / 2.0).sqrt() + ta) * (1.0 + 1e-15));
        let root = lifted + kinematic + ((z[0] * z[0] + z[1] * z[1]) / 2.0).sqrt();
        let next = approximate(radii[n + 1].words());
        eprintln!(
            "cell {n}: T {:.3e} {:.3e}, Z {:.3e} {:.3e}; root form {root:.6e}, outside form {outer:.6e}, R' {next:.6e}",
            t[0], t[1], z[0], z[1]
        );
        assert!(t.iter().all(|v| *v > 0.0) && z.iter().all(|v| *v > 0.0));
        assert!((next - root).abs() <= 1e-12 * root);
    }
    let read = evaluate_declared_readout(&radii[4], {
        let target = value(history.growth()) * value_of(radii[4].words());
        upper_of(&target)
    })
    .unwrap();
    assert!(approximate(read.words()) > 0.0);
}

fn value(bits: u64) -> Q {
    word(bits)
}

/// Controls: every new refusal variant once, at step 1 of the chain.
#[test]
fn declared_route_refuses_each_failing_check() {
    large(controls);
}

fn controls() {
    use DeclaredAllowanceRefusal as A;
    use DeclaredStepRefusal as S;
    let history = history();
    let declared = linear_load(1e-6);
    let rho = [words(1e-7), words(2e-7)];
    let (radii, _) = declared_chain(&history, &WATER[..1], &declared, rho, tenth);
    let prior = &radii[1];
    let n = 1;
    let cell = &WATER[n];
    let packet = &cell.packet;
    let position = prior.cell();
    let premise = tenth(position);
    let remainder =
        ProjectionRemainderPremise::assumed(position, packet.start, &declared, rho).unwrap();
    let least = allowance_candidates(packet, &premise, rho, RadiusWordsV1::ZERO);
    let allowed = |packet: &PiecewiseCellWordsV1,
                   declared: &DeclaredLoadWordsV1,
                   premise: &[DeclaredLayer<'static>; 2],
                   remainder: &ProjectionRemainderPremise,
                   candidates: &DeclaredAllowanceCandidatesV1| {
        evaluate_declared_allowance(
            &history, position, packet, declared, premise, remainder, candidates,
        )
    };
    let mine = allowed(packet, &declared, &premise, &remainder, &least).unwrap();

    // The allowance: the checks it shares with the landed allowance.
    assert!(matches!(
        evaluate_declared_allowance(&history, 4, packet, &declared, &premise, &remainder, &least),
        Err(A::Allowance(DriftAllowanceRefusal::Cell { position: 4 }))
    ));
    let mut foreign = packet.clone();
    foreign.parameters[2] = raised(foreign.parameters[2]);
    assert!(matches!(
        allowed(&foreign, &declared, &premise, &remainder, &least),
        Err(A::Allowance(DriftAllowanceRefusal::Foreign))
    ));
    let mut layer = premise;
    let mut nan = *premise[1].difference.words();
    nan.weight = f64::NAN.to_bits();
    layer[1].difference = DriftLayer::Assumed(nan);
    assert!(matches!(
        allowed(packet, &declared, &layer, &remainder, &least),
        Err(A::Allowance(DriftAllowanceRefusal::Layer {
            mode: 2,
            word: DriftLayerWord::Weight
        }))
    ));
    let mut odd = least;
    odd.modes[0].traction = RadiusWordsV1 {
        significand: 1,
        exponent: 0,
    };
    assert!(matches!(
        allowed(packet, &declared, &premise, &remainder, &odd),
        Err(A::Allowance(DriftAllowanceRefusal::Radius(
            RadiusRefusal::Noncanonical
        )))
    ));
    let mut low = least;
    low.modes[1].difference.allowance = below(low.modes[1].difference.allowance);
    assert!(matches!(
        allowed(packet, &declared, &premise, &remainder, &low),
        Err(A::Allowance(DriftAllowanceRefusal::Total { mode: 2 }))
    ));
    // The remainder premise: canonical words only, its own step and words.
    assert!(matches!(
        ProjectionRemainderPremise::assumed(
            position,
            packet.start,
            &declared,
            [
                RadiusWordsV1 {
                    significand: 3,
                    exponent: 0
                },
                rho[1]
            ]
        ),
        Err(A::Allowance(DriftAllowanceRefusal::Radius(
            RadiusRefusal::Noncanonical
        )))
    ));
    for (cell_position, start) in [
        (position + 1, packet.start),
        (position, WATER[0].packet.start),
    ] {
        let elsewhere =
            ProjectionRemainderPremise::assumed(cell_position, start, &declared, rho).unwrap();
        assert!(matches!(
            allowed(packet, &declared, &premise, &elsewhere, &least),
            Err(A::Remainder)
        ));
    }
    // Other words the price admits: one unit in the last place of a nonzero
    // word.
    let mut other = declared.clone();
    other.values[2][1].poloidal[4][0] += 1;
    assert!(matches!(
        allowed(packet, &other, &premise, &remainder, &least),
        Err(A::Declaration)
    ));
    // The surface word, nonfinite or negative, per mode; a zero speed admits
    // only a zero traction word.
    for (k, mode) in SHARP_MODES.into_iter().enumerate() {
        for bad in [f64::NAN, -1e-3, -0.0] {
            let mut moved = premise;
            moved[k].surface = bad.to_bits();
            assert!(
                matches!(allowed(packet, &declared, &moved, &remainder, &least), Err(A::Surface { mode: m }) if m == mode)
            );
        }
    }
    let mut still = premise;
    still[0].surface = 0;
    assert!(matches!(
        allowed(packet, &declared, &still, &remainder, &least),
        Err(A::Allowance(DriftAllowanceRefusal::Radius(
            RadiusRefusal::NonzeroForZero
        )))
    ));
    let quiet_words = allowance_candidates(packet, &still, rho, RadiusWordsV1::ZERO);
    let held = allowed(packet, &declared, &still, &remainder, &quiet_words).unwrap();
    assert_eq!(held.traction()[0], RadiusWordsV1::ZERO);
    // The traction and mismatch rows one unit low, per mode.
    for (k, mode) in SHARP_MODES.into_iter().enumerate() {
        let mut low = least;
        low.modes[k].traction = below(low.modes[k].traction);
        assert!(matches!(
            allowed(packet, &declared, &premise, &remainder, &low),
            Err(A::Traction { mode: m }) if m == mode
        ));
        let mut low = least;
        low.modes[k].mismatch = below(low.modes[k].mismatch);
        assert!(matches!(
            allowed(packet, &declared, &premise, &remainder, &low),
            Err(A::Mismatch { mode: m }) if m == mode
        ));
    }

    // The step.
    let charge = evaluate_declared_charge(packet, &cell.dual, &declared).unwrap();
    let candidates = step_candidates(prior.words(), packet, &charge, &mine);
    let step = |packet: &PiecewiseCellWordsV1,
                declared: &DeclaredLoadWordsV1,
                allowance: &DeclaredAllowance,
                candidates: &DeclaredStepCandidatesV1| {
        evaluate_declared_step(prior, packet, &cell.dual, declared, allowance, candidates)
    };
    assert!(step(packet, &declared, &mine, &candidates).is_ok());
    // The allowance of another packet, cell or start, or of other words.
    let mut shifted = packet.clone();
    shifted.stages[0][0].poloidal[8][0] += 1;
    let shifted_words = allowance_candidates(&shifted, &premise, rho, RadiusWordsV1::ZERO);
    let theirs = allowed(&shifted, &declared, &premise, &remainder, &shifted_words).unwrap();
    assert!(matches!(
        step(packet, &declared, &theirs, &candidates),
        Err(S::Drift(DriftRadiusRefusal::Packet { step: 1 }))
    ));
    let before = &WATER[0].packet;
    let earlier =
        ProjectionRemainderPremise::assumed(position, before.start, &declared, rho).unwrap();
    let early = evaluate_declared_allowance(
        &history,
        position,
        before,
        &declared,
        &premise,
        &earlier,
        &allowance_candidates(before, &premise, rho, RadiusWordsV1::ZERO),
    )
    .unwrap();
    assert!(matches!(
        step(packet, &declared, &early, &candidates),
        Err(S::Drift(DriftRadiusRefusal::Allowance { step: 1 }))
    ));
    let remainder_other =
        ProjectionRemainderPremise::assumed(position, packet.start, &other, rho).unwrap();
    let foreign_words = allowed(packet, &other, &premise, &remainder_other, &least).unwrap();
    assert!(matches!(
        step(packet, &declared, &foreign_words, &candidates),
        Err(S::Declaration { step: 1 })
    ));
    // A nonfinite declared word: the allowance's price refuses it.
    let mut nan = declared.clone();
    nan.values[1][0].poloidal[7][1] = f64::NAN.to_bits();
    let remainder_nan =
        ProjectionRemainderPremise::assumed(position, packet.start, &nan, rho).unwrap();
    assert!(matches!(
        allowed(packet, &nan, &premise, &remainder_nan, &least),
        Err(A::Price(ChargeRefusal::Nonfinite))
    ));
    // A dual word the charge refuses, with an allowance the allowance admits.
    let mut dual = cell.dual.clone();
    dual.values[1][0].poloidal[7][1] = f64::NAN.to_bits();
    assert!(matches!(
        evaluate_declared_step(prior, packet, &dual, &declared, &mine, &candidates),
        Err(S::Charge {
            step: 1,
            refusal: ChargeRefusal::Nonfinite
        })
    ));
    // Each row one unit low.
    for m in 0..MODES {
        let mut low = candidates;
        low.charges[m] = below(low.charges[m]);
        assert!(matches!(
            step(packet, &declared, &mine, &low),
            Err(S::InsufficientCharge { step: 1, mode }) if mode == m
        ));
    }
    type Field = fn(&mut DeclaredStepCandidatesV1) -> &mut RadiusWordsV1;
    type Expected = fn(&DeclaredStepRefusal) -> bool;
    let rows: [(Field, Expected); 6] = [
        (
            |c| &mut c.charge_root,
            |r| matches!(r, S::InsufficientChargeRoot { step: 1 }),
        ),
        (
            |c| &mut c.traction_root,
            |r| matches!(r, S::InsufficientTractionRoot { step: 1 }),
        ),
        (
            |c| &mut c.combined_root,
            |r| matches!(r, S::InsufficientCombinedRoot { step: 1 }),
        ),
        (
            |c| &mut c.kinematic_root,
            |r| matches!(r, S::InsufficientKinematicRoot { step: 1 }),
        ),
        (
            |c| &mut c.mismatch_root,
            |r| matches!(r, S::InsufficientMismatchRoot { step: 1 }),
        ),
        (
            |c| &mut c.next,
            |r| matches!(r, S::InsufficientNext { step: 1 }),
        ),
    ];
    for (field, expected) in rows {
        let mut low = candidates;
        let w = field(&mut low);
        *w = below(*w);
        let refused = step(packet, &declared, &mine, &low).err().unwrap();
        assert!(expected(&refused), "{refused:?}");
    }
    // Shared checks, refused as the landed step refuses them.
    let mut odd = candidates;
    odd.charges[1] = RadiusWordsV1 {
        significand: 5,
        exponent: 0,
    };
    assert!(matches!(
        step(packet, &declared, &mine, &odd),
        Err(S::Drift(DriftRadiusRefusal::Radius(
            RadiusRefusal::Noncanonical
        )))
    ));
    let mut detached = packet.clone();
    detached.source[2].height[0] = raised(detached.source[2].height[0]);
    assert!(matches!(
        step(&detached, &declared, &mine, &candidates),
        Err(S::Drift(DriftRadiusRefusal::Join { step: 1 }))
    ));
    // The entry, the end of the history and the readout.
    let e = words(1e-3);
    let premised = DriftEntryPremise::assumed(rest(), e).unwrap();
    assert!(matches!(
        evaluate_declared_entry(&history, &premised, below(e)),
        Err(S::Drift(DriftRadiusRefusal::InsufficientEntry))
    ));
    assert!(matches!(
        evaluate_declared_readout(prior, words(1.0)),
        Err(S::Drift(DriftRadiusRefusal::Incomplete { cell: 1 }))
    ));
    let (radii, steps) = declared_chain(&history, &WATER, &declared, rho, tenth);
    let last = &radii[4];
    let target = value(history.growth()) * value_of(last.words());
    assert!(matches!(
        evaluate_declared_readout(last, below(upper_of(&target))),
        Err(S::Drift(DriftRadiusRefusal::InsufficientHeight))
    ));
    let again = &steps[3];
    assert!(matches!(
        evaluate_declared_step(
            last,
            &WATER[3].packet,
            &WATER[3].dual,
            &declared,
            &again.allowance,
            &again.candidates
        ),
        Err(S::Drift(DriftRadiusRefusal::Complete))
    ));
}
