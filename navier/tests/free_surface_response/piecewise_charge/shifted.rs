//! The declared shift with no wind (Lean `DeclaredShiftHistory`,
//! `calm_shifted_height_bound`): the radius steps about the reference
//! shifted by its own time defect (shift.rs), with the rows of
//! `ShiftedRadiusRows` at growth one, and reads the stored quadratic out
//! with the size of the shift.
//!
//! The proposer (test side, in the shape of a public proposer): `beta_0`
//! from the stepper's mass and trace (shift.rs); the declared words of the
//! stored quadratic by the landed least squares with the kinetic ridge
//! pulled toward `-(beta / 3, 0, 0)`, greedy per cell over the ridges and
//! the structured words themselves, since the price is that of `Lambda +
//! shiftWords beta`; the dual of the shift packet by the floating least
//! squares of its charge. It grants nothing: the kernel checks every word.
//!
//! Tests: an unshifted step is the landed declared step with no wind, word
//! for word; every row at its rational boundary, one refusal per variant;
//! the other refusals; the chain through four cells; and the release
//! measurement over 8 s.
use super::declared::{large, synthetic};
use super::defect::{
    PRIMAL, Solution, Systems, block, declared_history, declared_words, dual_words, parallel,
    powers, price_roots, proposed, systems,
};
use super::port::{BENCHMARK, approximate, exact as value_of, upper};
use super::port_allowance::{Solved, below, ratio_to_f64, upper_root};
use super::sharp::f;
use super::sharp_allowance::benchmark_operator;
use super::sharp_radius::{DURATION, WATER, water};
use super::shift::{of, restoring_choice};
use super::*;
use navier::free_surface::response::MODES;
use navier::free_surface::response::piecewise_flow::T9_DOF;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use navier::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusWordsV1,
};
use std::time::{Duration, Instant};

fn upper_of(x: &Q) -> RadiusWordsV1 {
    upper(x, ratio_to_f64(x))
}

/// The floating dual of the shift packet against its load words, power by
/// power: constant, since the packet and the load are.
pub(super) fn shift_dual(systems: &Systems, shift: &CellShift) -> DualNodeWords {
    let solutions: [[Solution; 2]; MODES] = std::array::from_fn(|m| {
        std::array::from_fn(|p| {
            let b = block(&systems.depth, &systems.modes[m], shift.packet(), m, p);
            let mut declared = [[0.0; PRIMAL]; 3];
            for (slot, words) in declared[0].iter_mut().zip(&of(shift.load(), 0, m).poloidal) {
                *slot = f(words[p]);
            }
            b.dual_for(&systems.modes[m], declared)
        })
    });
    dual_words(&DualNodeWords::ZERO, &solutions, &[0, 1, 2])
}

/// The powers of `-(beta / 3, 0, 0)` per block: the declared words at which
/// `Lambda + shiftWords beta` vanishes.
fn structured(shift: &CellShift) -> [[[[f64; PRIMAL]; 3]; 2]; MODES] {
    std::array::from_fn(|m| {
        std::array::from_fn(|p| {
            let mut out = [[0.0; PRIMAL]; 3];
            for (i, words) in shift.rate()[m].poloidal.iter().enumerate() {
                let t = powers([-f(words[p]) / 3.0, 0.0, 0.0]);
                for (row, value) in out.iter_mut().zip(t) {
                    row[i] = value;
                }
            }
            out
        })
    })
}

/// Option `k` of a cell: the general least squares at ridge `k` pulled
/// toward the structured words, or the structured words for `k = ridges`.
fn option(
    systems: &Systems,
    solved: &Solved,
    toward: &[[[[f64; PRIMAL]; 3]; 2]; MODES],
    k: usize,
) -> [[Solution; 2]; MODES] {
    std::array::from_fn(|m| {
        std::array::from_fn(|p| {
            let b = block(&systems.depth, &systems.modes[m], &solved.packet, m, p);
            if k == systems.ridges.len() {
                b.dual_for(&systems.modes[m], toward[m][p])
            } else {
                let factor = &systems.factors[m][k];
                b.ridge_toward(&systems.modes[m], factor, systems.ridges[k], &toward[m][p])
            }
        })
    })
}

/// Exact values of one shifted step, read outside the kernel.
pub(super) struct StepValues {
    pub(super) charges: [Q; MODES],
    pub(super) functionals: [Q; MODES],
    pub(super) prices: [Q; MODES],
    pub(super) sizes: [Q; MODES],
    pub(super) kinematic: Q,
    pub(super) profile: Q,
    pub(super) readout: Q,
    pub(super) duration: Q,
}

/// One cell's proposal: the declared words and dual of the stored quadratic,
/// the shift, the shift dual, and the exact values the step will compute.
pub(super) struct Proposal {
    pub(super) declared: DeclaredLoadWordsV1,
    pub(super) dual: DualNodeWords,
    pub(super) shift_dual: DualNodeWords,
    pub(super) values: StepValues,
}

/// The shift part of a cell, before the declared words are chosen: its
/// floating menu of `(charges, prices)` per option.
struct Prepared {
    shift: CellShift,
    shift_dual: DualNodeWords,
    functionals: [Q; MODES],
    sizes: [Q; MODES],
    menu: Vec<([f64; MODES], [f64; MODES])>,
    toward: [[[[f64; PRIMAL]; 3]; 2]; MODES],
}

fn prepare(systems: &Systems, solved: &Solved, choice: &ShiftChoiceV1) -> Prepared {
    let packet = &solved.packet;
    let shift = evaluate_cell_shift(packet, choice).unwrap();
    let shift_dual = shift_dual(systems, &shift);
    let functional = evaluate_declared_charge(shift.packet(), &shift_dual, shift.load()).unwrap();
    let size = evaluate_declared_price(packet, shift.load()).unwrap();
    let plain = evaluate_declared_charge(packet, &solved.dual, &DeclaredLoadWordsV1::ZERO).unwrap();
    let plain = plain.modes().each_ref().map(|m| ratio_to_f64(&ratio(m)));
    let toward = structured(&shift);
    let blocks: Vec<[_; 2]> = (0..MODES)
        .map(|m| std::array::from_fn(|p| block(&systems.depth, &systems.modes[m], packet, m, p)))
        .collect();
    let base: [[f64; 2]; MODES] = std::array::from_fn(|m| {
        std::array::from_fn(|p| {
            blocks[m][p].charge(&systems.modes[m], &proposed(&solved.dual, m, p))
        })
    });
    let menu = (0..=systems.ridges.len())
        .map(|k| {
            let solutions = option(systems, solved, &toward, k);
            let mut charge = plain;
            let mut price = [0.0; MODES];
            for m in 0..MODES {
                for p in 0..2 {
                    let x = &solutions[m][p];
                    charge[m] += blocks[m][p].charge(&systems.modes[m], x) - base[m][p];
                    let gap: [[f64; PRIMAL]; 3] = std::array::from_fn(|t| {
                        std::array::from_fn(|i| x.declared[t][i] - toward[m][p][t][i])
                    });
                    price[m] += blocks[m][p].price_of(&systems.modes[m], &gap);
                }
            }
            (charge, price)
        })
        .collect();
    Prepared {
        functionals: functional.modes().each_ref().map(ratio),
        sizes: size.modes().each_ref().map(ratio),
        shift,
        shift_dual,
        menu,
        toward,
    }
}

/// The floating next radius of option `(charge, price)` from `prior`, the
/// other words of the step fixed: `sqrt(R^2 + (sqrt(I / 2) + T1)^2) + B +
/// sqrt(sum_m (rho_m + D^2 N_m / 36)^2 / 2)`.
fn floating_next(
    prior: f64,
    option: &([f64; MODES], [f64; MODES]),
    fixed: [f64; 2],
    n: [f64; MODES],
    d: f64,
) -> f64 {
    let (charge, price) = option;
    let i: f64 = charge.iter().sum();
    let za: f64 = (0..MODES)
        .map(|m| (price[m].max(0.0).sqrt() + d * d * n[m] / 36.0).powi(2))
        .sum::<f64>()
        / 2.0;
    (prior * prior + ((i / 2.0).max(0.0).sqrt() + fixed[0]).powi(2)).sqrt() + fixed[1] + za.sqrt()
}

/// The proposals of every cell, the declared words chosen greedily along
/// the floating recursion.
pub(super) fn proposals(cells: &[Solved], choice: &ShiftChoiceV1) -> Vec<Proposal> {
    let systems = systems(&cells[0].packet);
    let prepared = parallel(cells, |solved| prepare(&systems, solved, choice));
    let mut prior = 0.0;
    let mut choices = Vec::with_capacity(cells.len());
    for (solved, cell) in cells.iter().zip(&prepared) {
        let d = f(solved.packet.duration);
        let functional: f64 = cell.functionals.iter().map(|l| ratio_to_f64(l) / d).sum();
        let t1 = (d.powi(3) * functional / 1890.0).sqrt();
        let kh = ratio_to_f64(&ratio(cell.shift.kinematic()));
        let q2 = ratio_to_f64(&ratio(cell.shift.profile()));
        let b = (d * kh / 2.0).sqrt() + (d.powi(4) * q2 / 2592.0).sqrt();
        let n: [f64; MODES] =
            std::array::from_fn(|m| (ratio_to_f64(&cell.sizes[m]) / (d * d)).sqrt());
        let mut best = (0, f64::INFINITY);
        for (k, entry) in cell.menu.iter().enumerate() {
            let next = floating_next(prior, entry, [t1, b], n, d);
            if next < best.1 {
                best = (k, next);
            }
        }
        prior = best.1;
        choices.push(best.0);
    }
    let indexed: Vec<(usize, &Solved)> = cells.iter().enumerate().collect();
    let words = parallel(&indexed, |&(n, solved)| {
        let solutions = option(&systems, solved, &prepared[n].toward, choices[n]);
        let declared = declared_words(&solutions, &[0, 1, 2]);
        let dual = dual_words(&solved.dual, &solutions, &[0, 1, 2]);
        let charge = evaluate_declared_charge(&solved.packet, &dual, &declared).unwrap();
        let price =
            evaluate_shifted_price(&solved.packet, &declared, prepared[n].shift.rate()).unwrap();
        (declared, dual, charge, price)
    });
    words
        .into_iter()
        .zip(prepared)
        .zip(cells)
        .map(
            |(((declared, dual, charge, price), cell), solved)| Proposal {
                values: StepValues {
                    charges: charge.modes().each_ref().map(ratio),
                    functionals: cell.functionals,
                    prices: price.modes().each_ref().map(ratio),
                    sizes: cell.sizes,
                    kinematic: ratio(cell.shift.kinematic()),
                    profile: ratio(cell.shift.profile()),
                    readout: ratio(cell.shift.readout()),
                    duration: word(solved.packet.duration),
                },
                declared,
                dual,
                shift_dual: cell.shift_dual,
            },
        )
        .collect()
}

/// The least words of the shifted step from `prior`, by the transcription
/// of the rows of `ShiftedRadiusRows` and of the calm hypotheses.
pub(super) fn step_candidates(prior: RadiusWordsV1, v: &StepValues) -> ShiftedStepCandidatesV1 {
    let d = &v.duration;
    let d2 = d * d;
    let charges = v.charges.each_ref().map(upper_of);
    let total: Q = charges.iter().map(|w| value_of(*w)).sum();
    let charge_root = upper_root(&(total / q(2)));
    // `D L^2 >= modeDeclaredI (shiftPacket, mu)`.
    let functionals = v.functionals.each_ref().map(|i| upper_root(&(i / d)));
    let l2: Q = functionals.iter().map(|w| value_of(*w).pow(2)).sum();
    // `1890 T1^2 >= D^3 L2`.
    let shift_root = upper_root(&(&d2 * d * l2 / q(1890)));
    let charge_sum = upper_of(&(value_of(charge_root) + value_of(shift_root)));
    let x = value_of(prior);
    let s = value_of(charge_sum);
    let combined_root = upper_root(&(&x * &x + &s * &s));
    // `2 Bl^2 >= D KH`, `2 (36 Bp)^2 >= D^4 Q`.
    let height_root = upper_root(&(d * &v.kinematic / q(2)));
    let profile_root = upper_root(&(&d2 * &d2 * &v.profile / q(2592)));
    let kinematic_sum = upper_of(&(value_of(height_root) + value_of(profile_root)));
    // `rho^2 >= price`, `D^2 N^2 >= size`, `Z >= rho + D^2 N / 36`.
    let prices = v.prices.each_ref().map(upper_root);
    let sizes = v.sizes.each_ref().map(|s| upper_root(&(s / &d2)));
    let mismatches: [RadiusWordsV1; MODES] = std::array::from_fn(|m| {
        upper_of(&(value_of(prices[m]) + &d2 * value_of(sizes[m]) / q(36)))
    });
    let z2: Q = mismatches.iter().map(|w| value_of(*w).pow(2)).sum();
    let mismatch_root = upper_root(&(z2 / q(2)));
    let next =
        upper_of(&(value_of(combined_root) + value_of(kinematic_sum) + value_of(mismatch_root)));
    // `2 Y^2 >= Hh`.
    let readout_root = upper_root(&(&v.readout / q(2)));
    ShiftedStepCandidatesV1 {
        charges,
        functionals,
        prices,
        sizes,
        mismatches,
        charge_root,
        shift_root,
        charge_sum,
        combined_root,
        height_root,
        profile_root,
        kinematic_sum,
        mismatch_root,
        readout_root,
        next,
    }
}

/// The least readout word `R_N + (4/81) D_k Y_k` of a shifted radius.
pub(super) fn readout_word(radius: &ShiftedRadius) -> RadiusWordsV1 {
    let (d, y) = radius.peak();
    upper_of(&(value_of(radius.words()) + q(4) * word(d) * value_of(y) / q(81)))
}

fn rest() -> [PiecewiseModeWords; MODES] {
    empty(BENCHMARK, 1.0).source
}

pub(super) fn shifted_entry() -> ShiftedRadius {
    let premise = DriftEntryPremise::assumed(rest(), RadiusWordsV1::ZERO).unwrap();
    evaluate_shifted_entry(
        &premise,
        Parameters::new(BENCHMARK).unwrap().bits(),
        RadiusWordsV1::ZERO,
    )
    .unwrap()
}

/// One shifted chain: per step the candidates and the radius after it, and
/// the kernel's wall time over the steps.
pub(super) struct ShiftedChain {
    pub(super) radii: Vec<ShiftedRadius>,
    pub(super) candidates: Vec<ShiftedStepCandidatesV1>,
    pub(super) elapsed: Duration,
}

pub(super) fn shifted_chain(
    cells: &[Solved],
    proposals: &[Proposal],
    choice: &ShiftChoiceV1,
) -> ShiftedChain {
    let mut radii = vec![shifted_entry()];
    let mut candidates = Vec::with_capacity(cells.len());
    let mut elapsed = Duration::ZERO;
    for (solved, proposal) in cells.iter().zip(proposals) {
        let prior = radii.last().unwrap();
        let words = step_candidates(prior.words(), &proposal.values);
        let started = Instant::now();
        let next = evaluate_shifted_step(
            prior,
            &solved.packet,
            &proposal.dual,
            &proposal.declared,
            choice,
            &proposal.shift_dual,
            &words,
        )
        .unwrap();
        elapsed += started.elapsed();
        radii.push(next);
        candidates.push(words);
    }
    ShiftedChain {
        radii,
        candidates,
        elapsed,
    }
}

// ---------------------------------------------------------------------
// Steps.

const ZERO: RadiusWordsV1 = RadiusWordsV1::ZERO;

/// With no shift every new word is zero (`L = T1 = Bp = N = Y = 0`) and
/// `KH = K`: on the four water cells of 1/8 s the shifted step takes the
/// landed declared step's words with no wind (zero layer words, checked
/// remainder, `Ta = 0`), and they are the least words of the shifted
/// proposer; the radii agree word for word, and the readouts differ only by
/// the growth word of the landed history.
#[test]
fn an_unshifted_step_is_the_landed_declared_step_with_no_wind() {
    large(unshifted);
}

fn unshifted() {
    use super::declared_step::{allowance_candidates, entry, quiet};
    use super::sharp_radius::history;
    let history = history();
    let declared = declared_history(&WATER);
    let mut landed = entry(&history);
    let mut shifted = shifted_entry();
    let none = ShiftChoiceV1::NONE;
    for (solved, d) in WATER.iter().zip(&declared) {
        let packet = &solved.packet;
        let roots = price_roots(&d.price);
        let rho = [roots[0], roots[2]];
        let words = quiet();
        let candidates = allowance_candidates(packet, &words, rho, roots[1]);
        let position = landed.cell();
        let remainder = ProjectionRemainderPremise::checked_without_surrogate(
            position,
            packet,
            &d.declared,
            rho,
        )
        .unwrap();
        let allowance = evaluate_declared_allowance(
            &history,
            position,
            packet,
            &d.declared,
            &words,
            &remainder,
            &candidates,
        )
        .unwrap();
        let step =
            super::declared_step::step_candidates(landed.words(), packet, &d.charge, &allowance);
        let mine = ShiftedStepCandidatesV1 {
            charges: step.charges,
            functionals: [ZERO; MODES],
            prices: roots,
            sizes: [ZERO; MODES],
            mismatches: [
                allowance.mismatch()[0],
                allowance.crosswind(),
                allowance.mismatch()[1],
            ],
            charge_root: step.charge_root,
            shift_root: ZERO,
            charge_sum: step.charge_root,
            combined_root: step.combined_root,
            height_root: step.kinematic_root,
            profile_root: ZERO,
            kinematic_sum: step.kinematic_root,
            mismatch_root: step.mismatch_root,
            readout_root: ZERO,
            next: step.next,
        };
        let shift = evaluate_cell_shift(packet, &none).unwrap();
        assert_eq!(ratio(shift.kinematic()), ratio(d.charge.kinematic()));
        let price = evaluate_shifted_price(packet, &d.declared, shift.rate()).unwrap();
        let values = StepValues {
            charges: d.charge.modes().each_ref().map(ratio),
            functionals: [q(0), q(0), q(0)],
            prices: price.modes().each_ref().map(ratio),
            sizes: [q(0), q(0), q(0)],
            kinematic: ratio(shift.kinematic()),
            profile: ratio(shift.profile()),
            readout: ratio(shift.readout()),
            duration: word(packet.duration),
        };
        let proposed = step_candidates(shifted.words(), &values);
        assert_eq!(format!("{proposed:?}"), format!("{mine:?}"));
        landed = evaluate_declared_step(&landed, packet, &d.dual, &d.declared, &allowance, &step)
            .unwrap();
        shifted = evaluate_shifted_step(
            &shifted,
            packet,
            &d.dual,
            &d.declared,
            &none,
            &DualNodeWords::ZERO,
            &mine,
        )
        .unwrap();
        assert_eq!(shifted.words(), landed.words());
        assert_eq!(shifted.stepped(), landed.stepped());
    }
    assert_eq!(shifted.peak().1, ZERO);
    let height = readout_word(&shifted);
    assert_eq!(height, shifted.words());
    let read = evaluate_shifted_readout(&shifted, height).unwrap();
    assert_eq!(read.steps(), 4);
    let grown = word(history.growth()) * value_of(landed.words());
    evaluate_declared_readout(&landed, upper_of(&grown)).unwrap();
    eprintln!(
        "four cells of 1/8 s, no shift: R_4 {:.6e}, landed G R_4 {:.6e}",
        approximate(read.words()),
        ratio_to_f64(&grown)
    );
}

/// The first two water cells of 1/8 s with the shift, the step at cell 1:
/// the least words of the transcription pass, each word one ulp below its
/// least value is refused by its own row, and the `1890` of the shift row
/// is binding (`3780` refuses, `945` passes).
#[test]
fn shifted_rows_refuse_one_ulp_below_their_rational_boundary() {
    large(boundaries);
}

fn boundaries() {
    use ShiftedStepRefusal as R;
    let choice = restoring_choice(&benchmark_operator());
    let cells = &WATER[..2];
    let proposals = proposals(cells, &choice);
    let chain = shifted_chain(&cells[..1], &proposals[..1], &choice);
    let prior = &chain.radii[1];
    let (solved, p) = (&cells[1], &proposals[1]);
    let words = step_candidates(prior.words(), &p.values);
    let run = |c: &ShiftedStepCandidatesV1| {
        evaluate_shifted_step(
            prior,
            &solved.packet,
            &p.dual,
            &p.declared,
            &choice,
            &p.shift_dual,
            c,
        )
    };
    let next = run(&words).unwrap();
    assert_eq!(next.words(), words.next);
    // Equal durations: the peak keeps the larger readout word, the first on
    // a tie.
    let kept = value_of(prior.peak().1) >= value_of(words.readout_root);
    let peak = if kept {
        prior.peak()
    } else {
        (solved.packet.duration, words.readout_root)
    };
    assert_eq!(next.peak(), peak);
    let lowered = |field: &dyn Fn(&mut ShiftedStepCandidatesV1)| {
        let mut c = words;
        field(&mut c);
        run(&c).unwrap_err()
    };
    for m in 0..MODES {
        let refused = lowered(&|c| c.charges[m] = below(c.charges[m]));
        assert!(matches!(refused, R::InsufficientCharge { step: 1, mode } if mode == m));
        let refused = lowered(&|c| c.functionals[m] = below(c.functionals[m]));
        assert!(matches!(refused, R::InsufficientFunctional { step: 1, mode } if mode == m));
        let refused = lowered(&|c| c.prices[m] = below(c.prices[m]));
        assert!(matches!(refused, R::InsufficientPrice { step: 1, mode } if mode == m));
        let refused = lowered(&|c| c.sizes[m] = below(c.sizes[m]));
        assert!(matches!(refused, R::InsufficientSize { step: 1, mode } if mode == m));
        let refused = lowered(&|c| c.mismatches[m] = below(c.mismatches[m]));
        assert!(matches!(refused, R::InsufficientMismatch { step: 1, mode } if mode == m));
    }
    type Field = fn(&mut ShiftedStepCandidatesV1) -> &mut RadiusWordsV1;
    type Refused = fn(&R) -> bool;
    let scalar: [(Field, Refused); 10] = [
        (
            |c| &mut c.charge_root,
            |r| matches!(r, R::InsufficientChargeRoot { step: 1 }),
        ),
        (
            |c| &mut c.shift_root,
            |r| matches!(r, R::InsufficientShiftRoot { step: 1 }),
        ),
        (
            |c| &mut c.charge_sum,
            |r| matches!(r, R::InsufficientChargeSum { step: 1 }),
        ),
        (
            |c| &mut c.combined_root,
            |r| matches!(r, R::InsufficientCombinedRoot { step: 1 }),
        ),
        (
            |c| &mut c.height_root,
            |r| matches!(r, R::InsufficientHeightRoot { step: 1 }),
        ),
        (
            |c| &mut c.profile_root,
            |r| matches!(r, R::InsufficientProfileRoot { step: 1 }),
        ),
        (
            |c| &mut c.kinematic_sum,
            |r| matches!(r, R::InsufficientKinematicSum { step: 1 }),
        ),
        (
            |c| &mut c.mismatch_root,
            |r| matches!(r, R::InsufficientMismatchRoot { step: 1 }),
        ),
        (
            |c| &mut c.next,
            |r| matches!(r, R::InsufficientNext { step: 1 }),
        ),
        (
            |c| &mut c.readout_root,
            |r| matches!(r, R::InsufficientReadoutRoot { step: 1 }),
        ),
    ];
    for (k, (field, refused)) in scalar.iter().enumerate() {
        let mut c = words;
        let w = field(&mut c);
        assert!(w.significand != 0, "word {k} is zero");
        *w = below(*w);
        let outcome = run(&c).unwrap_err();
        assert!(refused(&outcome), "word {k}: {outcome:?}");
    }
    // The constant of the shift row.
    let d = &p.values.duration;
    let l2: Q = words.functionals.iter().map(|w| value_of(*w).pow(2)).sum();
    let mut c = words;
    c.shift_root = upper_root(&(d * d * d * &l2 / q(3780)));
    assert!(matches!(run(&c), Err(R::InsufficientShiftRoot { step: 1 })));
    c.shift_root = upper_root(&(d * d * d * &l2 / q(945)));
    c.charge_sum = upper_of(&(value_of(c.charge_root) + value_of(c.shift_root)));
    let x = value_of(prior.words());
    c.combined_root = upper_root(&(&x * &x + value_of(c.charge_sum).pow(2)));
    c.next = upper_of(
        &(value_of(c.combined_root) + value_of(c.kinematic_sum) + value_of(c.mismatch_root)),
    );
    assert!(run(&c).is_ok());
    // A noncanonical word.
    let mut c = words;
    c.sizes[0] = RadiusWordsV1 {
        significand: 6,
        exponent: -3,
    };
    assert!(matches!(
        run(&c),
        Err(R::Drift(DriftRadiusRefusal::Radius(
            RadiusRefusal::Noncanonical
        )))
    ));
    eprintln!(
        "cell 1: S1 {:.3e}, T1 {:.3e}, Bl {:.3e}, Bp {:.3e}, Za {:.3e}, Y {:.3e}, R' {:.4e}",
        approximate(words.charge_root),
        approximate(words.shift_root),
        approximate(words.height_root),
        approximate(words.profile_root),
        approximate(words.mismatch_root),
        approximate(words.readout_root),
        approximate(words.next)
    );
}

/// Every other refusal of the shifted route once: the shared drift checks,
/// each kernel the step calls, the entry and the readout.
#[test]
fn shifted_route_refuses_each_failing_check() {
    large(controls);
}

fn controls() {
    use ShiftedStepRefusal as R;
    let choice = restoring_choice(&benchmark_operator());
    let cells = &WATER[..1];
    let proposals = proposals(cells, &choice);
    let prior = shifted_entry();
    let (solved, p) = (&cells[0], &proposals[0]);
    let words = step_candidates(prior.words(), &p.values);
    let step = |packet: &PiecewiseCellWordsV1,
                declared: &DeclaredLoadWordsV1,
                choice: &ShiftChoiceV1,
                shift_dual: &DualNodeWords| {
        evaluate_shifted_step(
            &prior, packet, &p.dual, declared, choice, shift_dual, &words,
        )
    };
    assert!(step(&solved.packet, &p.declared, &choice, &p.shift_dual).is_ok());
    let mut foreign = solved.packet.clone();
    foreign.parameters[2] = super::sharp::raised(foreign.parameters[2]);
    assert!(matches!(
        step(&foreign, &p.declared, &choice, &p.shift_dual),
        Err(R::Drift(DriftRadiusRefusal::Foreign { step: 0 }))
    ));
    let mut joined = solved.packet.clone();
    joined.source[1].height[0] = 1e-9_f64.to_bits();
    assert!(matches!(
        step(&joined, &p.declared, &choice, &p.shift_dual),
        Err(R::Drift(DriftRadiusRefusal::Join { step: 0 }))
    ));
    let mut late = solved.packet.clone();
    late.start = 1e-3_f64.to_bits();
    assert!(matches!(
        step(&late, &p.declared, &choice, &p.shift_dual),
        Err(R::Drift(DriftRadiusRefusal::Time { step: 0 }))
    ));
    let mut nan = p.declared.clone();
    nan.values[2][0].poloidal[5][1] = f64::NAN.to_bits();
    assert!(matches!(
        step(&solved.packet, &nan, &choice, &p.shift_dual),
        Err(R::Charge {
            step: 0,
            refusal: ChargeRefusal::Nonfinite
        })
    ));
    let mut bad = choice;
    if let ModeShiftV1::Restoring(w) = &mut bad.modes[1] {
        w[0][0] = f64::INFINITY.to_bits();
    }
    assert!(matches!(
        step(&solved.packet, &p.declared, &bad, &p.shift_dual),
        Err(R::Shift {
            step: 0,
            refusal: ChargeRefusal::Nonfinite
        })
    ));
    let mut dual = p.shift_dual.clone();
    dual.values[1][2].poloidal[3][0] = f64::NAN.to_bits();
    assert!(matches!(
        step(&solved.packet, &p.declared, &choice, &dual),
        Err(R::ShiftCharge {
            step: 0,
            refusal: ChargeRefusal::Nonfinite
        })
    ));
    // Price and size: a packet whose shift words leave the input capacity,
    // beta through a large height curvature, mu through a large trace
    // curvature with a constant height.
    let (packet, cell_dual) = synthetic(31);
    let huge = |scale: f64| ShiftChoiceV1 {
        modes: [ModeShiftV1::Restoring([[scale.to_bits(); 2]; T9_DOF]); MODES],
    };
    let mut raised = packet.clone();
    for m in 0..MODES {
        raised.stages[0][m].height = [(-64.0_f64).to_bits(); 2];
        raised.stages[1][m].height = [64.0_f64.to_bits(); 2];
    }
    let none = DeclaredLoadWordsV1::ZERO;
    let premise = DriftEntryPremise::assumed(raised.source, RadiusWordsV1::ZERO).unwrap();
    let raised_start = evaluate_shifted_entry(&premise, raised.parameters, ZERO).unwrap();
    assert!(matches!(
        evaluate_shifted_step(
            &raised_start,
            &raised,
            &cell_dual,
            &none,
            &huge(2f64.powi(60)),
            &cell_dual,
            &words
        ),
        Err(R::Price {
            step: 0,
            refusal: ChargeRefusal::InputCapacity
        })
    ));
    let mut level = packet.clone();
    for m in 0..MODES {
        let h = level.source[m].height;
        level.stages[0][m].height = h;
        level.stages[1][m].height = h;
    }
    let premise = DriftEntryPremise::assumed(level.source, RadiusWordsV1::ZERO).unwrap();
    let level_start = evaluate_shifted_entry(&premise, level.parameters, ZERO).unwrap();
    assert!(matches!(
        evaluate_shifted_step(
            &level_start,
            &level,
            &cell_dual,
            &none,
            &huge(2f64.powi(63)),
            &cell_dual,
            &words
        ),
        Err(R::Size {
            step: 0,
            refusal: ChargeRefusal::InputCapacity
        })
    ));
    // The entry and the readout.
    let premise = DriftEntryPremise::assumed(rest(), super::port::words(1e-6)).unwrap();
    let parameters = Parameters::new(BENCHMARK).unwrap().bits();
    assert!(matches!(
        evaluate_shifted_entry(&premise, parameters, super::port::words(5e-7)),
        Err(R::Drift(DriftRadiusRefusal::InsufficientEntry))
    ));
    assert!(matches!(
        evaluate_shifted_readout(&prior, ZERO),
        Err(R::Unstepped)
    ));
    let next = step(&solved.packet, &p.declared, &choice, &p.shift_dual).unwrap();
    let height = readout_word(&next);
    assert!(evaluate_shifted_readout(&next, height).is_ok());
    assert!(matches!(
        evaluate_shifted_readout(&next, below(height)),
        Err(R::InsufficientHeight)
    ));
}

/// The shifted chain through the four water cells of 1/8 s from an exact
/// start: every step admits the proposer's least words, the readout its
/// least word, and the shift's words are the kernel's own.
#[test]
fn shifted_chain_through_four_cells() {
    large(four);
}

fn four() {
    let choice = restoring_choice(&benchmark_operator());
    let started = Instant::now();
    let proposals = proposals(&WATER, &choice);
    let prepared = started.elapsed();
    let chain = shifted_chain(&WATER, &proposals, &choice);
    let last = chain.radii.last().unwrap();
    let read = evaluate_shifted_readout(last, readout_word(last)).unwrap();
    for (n, c) in chain.candidates.iter().enumerate() {
        eprintln!(
            "cell {n}: S1 {:.3e}, T1 {:.3e}, Bl {:.3e}, Bp {:.3e}, Za {:.3e}, Y {:.3e}, R {:.4e}",
            approximate(c.charge_root),
            approximate(c.shift_root),
            approximate(c.height_root),
            approximate(c.profile_root),
            approximate(c.mismatch_root),
            approximate(c.readout_root),
            approximate(c.next)
        );
    }
    eprintln!(
        "four cells: H {:.4e}, R_4 {:.4e}; proposer {prepared:.1?}, kernel {:.1?} per step",
        approximate(read.words()),
        approximate(last.words()),
        chain.elapsed / 4
    );
    assert_eq!(read.steps(), 4);
    assert!(approximate(read.words()) > approximate(last.words()));
}

/// The actual stepper from rest under the water forcing with cells of the
/// given durations, with the proposer's dual of every cell.
fn varied(durations: &[f64]) -> Vec<Solved> {
    use navier::free_surface::response::Budget;
    use navier::free_surface::response::piecewise_flow::{
        PiecewiseFlowLimits, PiecewiseOperator, PiecewiseRadauPlan,
    };
    let mut budget = Budget::new(1 << 60);
    let limits = PiecewiseFlowLimits::default();
    let charge_limits = PiecewiseChargeLimits::default();
    let operator =
        PiecewiseOperator::new(Parameters::new(BENCHMARK).unwrap(), limits, &mut budget).unwrap();
    let dual_plan = PiecewiseDualPlan::new(&operator, charge_limits, &mut budget).unwrap();
    let mut state = operator.rest(0.0).unwrap();
    let mut start = 0.0;
    let mut out = Vec::with_capacity(durations.len());
    for &duration in durations {
        let plan = PiecewiseRadauPlan::new(&operator, duration, limits, &mut budget).unwrap();
        let forcing = super::sharp_radius::forcing;
        let cell = operator
            .traction_cell(start, duration, forcing(start), forcing(start + duration))
            .unwrap();
        let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
        let packet = pending.receipt().capture();
        let dual = dual_plan
            .propose(pending.receipt(), charge_limits, &mut budget)
            .unwrap();
        pending.commit();
        out.push(Solved { packet, dual });
        start += duration;
    }
    out
}

/// A history of a cell of 1/16 s and one of 1/8 s: the readout reads the
/// step of largest `D Y`, not of largest `Y`, and keeps the first on a tie.
/// With `Y_0 = 3 Y_1 / 2` the second step has the smaller `Y` and the larger
/// `D Y` and is read; with `Y_0 = 2 Y_1` the products tie and the first is
/// read; the least readout word passes and one ulp below refuses.
#[test]
fn the_readout_reads_the_step_of_largest_duration_times_readout_word() {
    large(peaks);
}

fn peaks() {
    let choice = restoring_choice(&benchmark_operator());
    let cells = varied(&[DURATION / 2.0, DURATION]);
    let proposals = proposals(&cells, &choice);
    let first = step_candidates(ZERO, &proposals[0].values);
    let second = step_candidates(first.next, &proposals[1].values);
    let y1 = value_of(second.readout_root);
    for (factor, read_first) in [
        (Q::new(BigInt::from(3), BigInt::from(2)), false),
        (q(2), true),
    ] {
        let mut words = first;
        words.readout_root = upper_of(&(&factor * &y1));
        assert_eq!(value_of(words.readout_root), &factor * &y1);
        assert!(words.readout_root.significand != 0 && words.readout_root != first.readout_root);
        let run = |prior: &ShiftedRadius, n: usize, c: &ShiftedStepCandidatesV1| {
            let (solved, p) = (&cells[n], &proposals[n]);
            evaluate_shifted_step(
                prior,
                &solved.packet,
                &p.dual,
                &p.declared,
                &choice,
                &p.shift_dual,
                c,
            )
            .unwrap()
        };
        let one = run(&shifted_entry(), 0, &words);
        assert!(value_of(words.readout_root) >= value_of(first.readout_root));
        let two = run(&one, 1, &second);
        let expected = if read_first {
            (cells[0].packet.duration, words.readout_root)
        } else {
            (cells[1].packet.duration, second.readout_root)
        };
        assert_eq!(two.peak(), expected);
        let height = readout_word(&two);
        let (d, y) = expected;
        let exact = value_of(two.words()) + q(4) * word(d) * value_of(y) / q(81);
        assert_eq!(height, upper_of(&exact));
        assert!(evaluate_shifted_readout(&two, height).is_ok());
        assert!(matches!(
            evaluate_shifted_readout(&two, below(height)),
            Err(ShiftedStepRefusal::InsufficientHeight)
        ));
    }
}

// ---------------------------------------------------------------------
// Measurement.

/// The order `log2(a / b)` of a halving.
fn order(a: f64, b: f64) -> f64 {
    (a / b).log2()
}

/// The shifted route with no wind over the 8 s benchmark, end to end at
/// radius cells of 1/8, 1/16, 1/32, 1/64 and 1/128 s (or the steps per
/// 1/8 s in `SHIFT_REFINEMENTS`): per refinement the stepper's history, the
/// proposer's words, the exact chain and its readout over the reference's
/// largest joint root, its order in the cell duration, the breakdown of the
/// radius (charge `S1`, shift charge `T1`, kinematic `Bl` and its shift part
/// `Bp`, price and size in `Za`, readout term), and the kernel's time per
/// step against the proposer's.
#[test]
#[ignore = "five exact chains of 64 to 1024 steps, about twenty minutes; run in release"]
fn shifted_over_eight_seconds_without_wind() {
    large(measurement);
}

fn measurement() {
    let started = Instant::now();
    let choice = restoring_choice(&benchmark_operator());
    let per_list: Vec<usize> = std::env::var("SHIFT_REFINEMENTS")
        .map(|v| v.split(',').map(|x| x.parse().unwrap()).collect())
        .unwrap_or_else(|_| vec![1, 2, 4, 8, 16]);
    let mut previous: Option<(f64, f64)> = None;
    for per in per_list {
        let duration = DURATION / per as f64;
        let steps = 64 * per;
        let clock = Instant::now();
        let cells = water(duration, steps);
        let roots = parallel(&cells, |s| {
            let charge = evaluate_cell(&s.packet, &s.dual).unwrap();
            ratio_to_f64(&ratio(charge.endpoint_energy())).sqrt()
        });
        let largest = roots.iter().copied().fold(0.0, f64::max);
        let proposals = proposals(&cells, &choice);
        let prepared = clock.elapsed();
        let chain = shifted_chain(&cells, &proposals, &choice);
        let last = chain.radii.last().unwrap();
        let read = evaluate_shifted_readout(last, readout_word(last)).unwrap();
        let (h, r) = (approximate(read.words()), approximate(last.words()));
        let (d, y) = last.peak();
        let term = 4.0 / 81.0 * f(d) * approximate(y);
        let sum = |pick: fn(&ShiftedStepCandidatesV1) -> RadiusWordsV1| -> f64 {
            chain.candidates.iter().map(|c| approximate(pick(c))).sum()
        };
        let quadrature: f64 = chain
            .candidates
            .iter()
            .map(|c| approximate(c.charge_sum).powi(2))
            .sum::<f64>()
            .sqrt();
        let (mut price, mut size) = (0.0, 0.0);
        for (c, p) in chain.candidates.iter().zip(&proposals) {
            let dd = ratio_to_f64(&p.values.duration);
            let rho: f64 = c.prices.iter().map(|w| approximate(*w).powi(2)).sum();
            let rank: f64 = c
                .sizes
                .iter()
                .map(|w| (dd * dd * approximate(*w) / 36.0).powi(2))
                .sum();
            price += (rho / 2.0).sqrt();
            size += (rank / 2.0).sqrt();
        }
        let label = format!("1/{} s", 8 * per);
        let orders = previous.map_or(String::new(), |(ph, pr)| {
            format!("; order H {:.2}, R_N {:.2}", order(ph, h), order(pr, r))
        });
        eprintln!(
            "{label}: N {steps}: H {h:.4e} = {:.4e} largest, R_N {r:.4e} = {:.4e} largest, readout term {term:.3e}{orders}",
            h / largest,
            r / largest,
        );
        eprintln!(
            "{label}: sums S1 {:.3e} (quadrature of S {quadrature:.3e}), T1 {:.3e}, Bl {:.3e}, Bp {:.3e}, Za {:.3e} (price {price:.3e}, size {size:.3e}); largest joint root {largest:.4e}",
            sum(|c| c.charge_root),
            sum(|c| c.shift_root),
            sum(|c| c.height_root),
            sum(|c| c.profile_root),
            sum(|c| c.mismatch_root),
        );
        eprintln!(
            "{label}: kernel {:.1} ms per step, {:.1?} in all; preparation {prepared:.1?}; refinement {:.1?}",
            chain.elapsed.as_secs_f64() * 1e3 / steps as f64,
            chain.elapsed,
            clock.elapsed()
        );
        previous = Some((h, r));
    }
    eprintln!("total {:.1?}", started.elapsed());
}

/// The wall time of each kernel the shifted step calls, on sixteen water
/// cells of 1/32 s: the declared charge of the cell, the shift, the
/// shifted price, the size price, the shift packet's charge, and the whole
/// step.
#[test]
#[ignore = "timing; run in release"]
fn shifted_step_wall_time_by_kernel() {
    large(wall_time);
}

fn wall_time() {
    let choice = restoring_choice(&benchmark_operator());
    let cells = water(DURATION / 4.0, 16);
    let proposals = proposals(&cells, &choice);
    let mut times = [Duration::ZERO; 6];
    let mut radius = shifted_entry();
    for (solved, p) in cells.iter().zip(&proposals) {
        let packet = &solved.packet;
        let clock = Instant::now();
        evaluate_declared_charge(packet, &p.dual, &p.declared).unwrap();
        times[0] += clock.elapsed();
        let clock = Instant::now();
        let shift = evaluate_cell_shift(packet, &choice).unwrap();
        times[1] += clock.elapsed();
        let clock = Instant::now();
        evaluate_shifted_price(packet, &p.declared, shift.rate()).unwrap();
        times[2] += clock.elapsed();
        let clock = Instant::now();
        evaluate_declared_price(packet, shift.load()).unwrap();
        times[3] += clock.elapsed();
        let clock = Instant::now();
        evaluate_declared_charge(shift.packet(), &p.shift_dual, shift.load()).unwrap();
        times[4] += clock.elapsed();
        let words = step_candidates(radius.words(), &p.values);
        let clock = Instant::now();
        radius = evaluate_shifted_step(
            &radius,
            packet,
            &p.dual,
            &p.declared,
            &choice,
            &p.shift_dual,
            &words,
        )
        .unwrap();
        times[5] += clock.elapsed();
    }
    let names = [
        "declared charge",
        "shift",
        "shifted price",
        "size price",
        "shift charge",
        "step",
    ];
    for (name, time) in names.iter().zip(times) {
        eprintln!("{name}: {:.1} ms per cell", time.as_secs_f64() * 1e3 / 16.0);
    }
}
