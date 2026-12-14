//! The combined route (Lean `DeclaredSplit`): a drift-aware reference that
//! declares its drift load `Lambda_d` (the stepper) and its time defect
//! `Lambda_e` (the defect proposer, least squares on the declared charge
//! with the drift part fixed). The kernel reads the summed words `Lambda`
//! and the defect words: the charge on the sum, the price on the defect,
//! the remainder of the drift part `Lambda - Lambda_e` a premise, the
//! difference `c - c~` through its layer words, a premise.
//!
//! Premise words are the stepper's float proposals (`propose_premise`)
//! rounded outward: the layer functionals of `c - c~` times `5/4` (linear)
//! or `25/16` (quadratic), the slope majorant of the remainder times
//! `101/100`, then the next binary64 word up.
//!
//! Tests: the split route at zero drift words and the whole declared load as
//! defect is the route without a surrogate, word for word; the drift words
//! enter the mismatch row; a refusal control for every new check; the
//! combined chain over four sharp cells at 10 m/s; and the release run over
//! 8 s at 10 and 5 m/s and over the 10 m/s window of 2 s.
use super::declared::large;
use super::declared_step::{allowance_candidates, entry, quiet, step_candidates};
use super::defect::{
    Declared, PRIMAL, Systems, block, declared_history, nodes, parallel, powers, price_roots,
    proposed, systems,
};
use super::port::{BENCHMARK, approximate, upper};
use super::port_allowance::{Solved, ratio_to_f64, upper_root};
use super::sharp::f;
use super::sharp_allowance::{NODE, layer_words, level};
use super::sharp_radius::{DURATION, WATER, forcing, history};
use super::sharp_support::{MODEL_10, Model};
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::DriftLayer as KernelLayer;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use navier::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusWordsV1,
};
use navier::free_surface::response::piecewise_flow::drift::{
    CertificateCells, DepthNode, DriftDualPlan, DriftLayer, DriftPremiseProposal, DriftRadauPlan,
    DriftTerms,
};
use navier::free_surface::response::piecewise_flow::{PiecewiseFlowLimits, PiecewiseOperator};
use navier::free_surface::response::{Budget, MODES};
use std::time::{Duration, Instant};

/// One drift-aware cell: the packet and its declared dual, the declared
/// drift words `Lambda_d` and the premise proposal.
pub(super) struct DriftCell {
    pub(super) solved: Solved,
    pub(super) drift: DeclaredLoadWordsV1,
    pub(super) premise: DriftPremiseProposal,
}

/// The drift-aware stepper from rest under the water forcing at the
/// benchmark, `steps` cells of `duration`, wind stress `S = shear` from
/// `t = 0`, with the declared dual and the premise proposal of every cell.
pub(super) fn drift_water(shear: f64, duration: f64, steps: usize) -> Vec<DriftCell> {
    let mut budget = Budget::new(1 << 60);
    let limits = PiecewiseFlowLimits::default();
    let charge_limits = PiecewiseChargeLimits::default();
    let operator =
        PiecewiseOperator::new(Parameters::new(BENCHMARK).unwrap(), limits, &mut budget).unwrap();
    let plan = DriftRadauPlan::new(
        &operator,
        duration,
        DriftLayer::new(shear, 0.0).unwrap(),
        DriftTerms::KINETIC,
        CertificateCells::new(0.0, DURATION, 64).unwrap(),
        limits,
        &mut budget,
    )
    .unwrap();
    let dual_plan = DriftDualPlan::new(&operator, charge_limits, &mut budget).unwrap();
    let mut state = operator.rest(0.0).unwrap();
    let mut receipts = Vec::with_capacity(steps);
    let mut duals = Vec::with_capacity(steps);
    for index in 0..steps {
        let start = index as f64 * duration;
        let cell = operator
            .traction_cell(start, duration, forcing(start), forcing(start + duration))
            .unwrap();
        let pending = plan
            .prepare(&mut state, &cell, limits, &mut budget)
            .unwrap();
        duals.push(
            dual_plan
                .propose(pending.receipt(), charge_limits, &mut budget)
                .unwrap(),
        );
        receipts.push(pending.commit());
    }
    let split = DepthNode::new(NODE).unwrap();
    assert_eq!(split.level(), f(level(NODE)));
    let premises = parallel(&receipts, |receipt| receipt.propose_premise(split).unwrap());
    receipts
        .iter()
        .zip(duals)
        .zip(premises)
        .map(|((receipt, dual), premise)| {
            let words = receipt.capture();
            DriftCell {
                solved: Solved {
                    packet: words.packet,
                    dual,
                },
                drift: words.declared,
                premise,
            }
        })
        .collect()
}

/// `x` times `factor`, then the next binary64 word up (`+0` stays).
fn outward(x: f64, factor: f64) -> u64 {
    let y = x * factor;
    if y <= 0.0 { 0 } else { y.next_up().to_bits() }
}

/// The premise words of the difference of one cell: the proposal rounded
/// outward, split at `NODE`, no surface word (the surrogate keeps the true
/// surface speed); the surface word of the true profile from the analytic
/// words of the sharp cell `cell` of `model`.
pub(super) fn difference_words(
    premise: &DriftPremiseProposal,
    model: &Model,
    cell: &SharpCellWordsV1,
) -> [DeclaredLayer<'static>; 2] {
    std::array::from_fn(|i| {
        let w = premise.difference[i];
        let (linear, quadratic) = (1.25, 1.5625);
        DeclaredLayer {
            difference: KernelLayer::Assumed(DriftLayerWordsV1 {
                level: level(NODE),
                weight: outward(w[0], quadratic),
                carry: outward(w[1], quadratic),
                cross: outward(w[2], quadratic),
                speed: outward(w[3], quadratic),
                speed_far: outward(w[4], quadratic),
                shear: outward(w[5], quadratic),
                shear_far: outward(w[6], quadratic),
                mass: outward(w[7], linear),
                lift: outward(w[8], linear),
                surface: 0,
            }),
            surface: layer_words(model, i, cell, NODE).surface,
        }
    })
}

/// The drift words of one cell: the slope majorant rounded outward.
fn drift_words(premise: &DriftPremiseProposal) -> [RadiusWordsV1; 2] {
    premise
        .remainder
        .map(|x| super::port::words(f64::from_bits(outward(x, 1.01))))
}

/// The declared words of one cell in the kernel layout, as values.
fn values(words: &DeclaredLoadWordsV1, node: usize, m: usize) -> [[f64; 2]; PRIMAL] {
    let row = match SHARP_MODES.iter().position(|&k| k == m) {
        Some(position) => &words.values[node][position].poloidal,
        None => &words.crosswind[node].poloidal,
    };
    row.map(|v| v.map(f))
}

fn set(words: &mut DeclaredLoadWordsV1, node: usize, m: usize, i: usize, p: usize, bits: u64) {
    match SHARP_MODES.iter().position(|&k| k == m) {
        Some(position) => words.values[node][position].poloidal[i][p] = bits,
        None => words.crosswind[node].poloidal[i][p] = bits,
    }
}

/// The time powers of the declared words of mode `m`, phase `p`.
fn declared_powers(words: &DeclaredLoadWordsV1, m: usize, p: usize) -> [[f64; PRIMAL]; 3] {
    let node = [0, 1, 2].map(|n| values(words, n, m));
    let mut out = [[0.0; PRIMAL]; 3];
    for i in 0..PRIMAL {
        let t = powers(node.map(|v| v[i][p]));
        for k in 0..3 {
            out[k][i] = t[k];
        }
    }
    out
}

/// One cell's words on the combined route: the summed words `Lambda`, the
/// defect words `Lambda_e = Lambda - Lambda_d` (each rounded once), the dual
/// and the exact charge of the sum.
pub(super) struct SplitWords {
    pub(super) sum: DeclaredLoadWordsV1,
    pub(super) defect: DeclaredLoadWordsV1,
    pub(super) dual: DualNodeWords,
    pub(super) charge: DeclaredCellCharge,
    pub(super) price: DeclaredPrice,
}

/// The floating entry of ridge `r`, or of no defect (`None`): per mode the
/// declared charge of the sum and the price of the defect, and the words.
fn split_entry(
    systems: &Systems,
    cell: &DriftCell,
    plain: &[f64; MODES],
    r: Option<usize>,
) -> (
    [f64; MODES],
    [f64; MODES],
    DeclaredLoadWordsV1,
    DeclaredLoadWordsV1,
    DualNodeWords,
) {
    let Some(r) = r else {
        return (
            *plain,
            [0.0; MODES],
            cell.drift.clone(),
            DeclaredLoadWordsV1::ZERO,
            cell.solved.dual.clone(),
        );
    };
    let packet = &cell.solved.packet;
    let mut charge = *plain;
    let mut price = [0.0; MODES];
    let mut sum = DeclaredLoadWordsV1::ZERO;
    let mut defect = DeclaredLoadWordsV1::ZERO;
    let mut dual = cell.solved.dual.clone();
    for m in 0..MODES {
        let system = &systems.modes[m];
        let drift_nodes = [0, 1, 2].map(|n| values(&cell.drift, n, m));
        for (p, _) in drift_nodes[0][0].iter().enumerate() {
            let b = block(&systems.depth, system, packet, m, p);
            let toward = declared_powers(&cell.drift, m, p);
            let base = super::defect::Solution {
                declared: toward,
                dual: proposed(&cell.solved.dual, m, p).dual,
            };
            let x = b.ridge_toward(system, &systems.factors[m][r], systems.ridges[r], &toward);
            charge[m] += b.charge(system, &x) - b.charge(system, &base);
            let own: [[f64; PRIMAL]; 3] =
                std::array::from_fn(|t| std::array::from_fn(|i| x.declared[t][i] - toward[t][i]));
            price[m] += b.price_of(system, &own);
            for (i, _) in drift_nodes[0].iter().enumerate() {
                let total = nodes(std::array::from_fn(|t| x.declared[t][i]));
                for (node, value) in total.into_iter().enumerate() {
                    let sum_bits = value.to_bits();
                    set(&mut sum, node, m, i, p, sum_bits);
                    let part = f64::from_bits(sum_bits) - drift_nodes[node][i][p];
                    set(&mut defect, node, m, i, p, part.to_bits());
                }
            }
            for j in 0..DUAL_DOF {
                let value = nodes(std::array::from_fn(|t| x.dual[t][j]));
                for (node, v) in value.into_iter().enumerate() {
                    dual.values[node][m].poloidal[j][p] = v.to_bits();
                }
            }
        }
    }
    (charge, price, sum, defect, dual)
}

/// The fixed offsets of one cell for the greedy recursion: per mode the
/// float allowance of the difference plus the drift words, the traction
/// root and the kinematic term.
struct Offsets {
    mismatch: [f64; MODES],
    traction: f64,
    kinematic: f64,
}

fn offsets(cell: &DriftCell, layer: &[DeclaredLayer<'_>; 2], kinematic: f64) -> Offsets {
    let packet = &cell.solved.packet;
    let rho = drift_words(&cell.premise);
    let candidates = allowance_candidates(packet, layer, rho, RadiusWordsV1::ZERO);
    let mut mismatch = [0.0; MODES];
    let mut traction = 0.0;
    for (i, &m) in SHARP_MODES.iter().enumerate() {
        mismatch[m] = approximate(candidates.modes[i].mismatch);
        traction += approximate(candidates.modes[i].traction).powi(2) / 2.0;
    }
    Offsets {
        mismatch,
        traction: traction.sqrt(),
        kinematic,
    }
}

fn recursion(prior: f64, charge: f64, price: &[f64; MODES], o: &Offsets) -> f64 {
    let lifted = (charge / 2.0).sqrt() + o.traction;
    let mismatch: f64 = (0..MODES)
        .map(|m| (o.mismatch[m] + price[m].sqrt()).powi(2) / 2.0)
        .sum();
    (prior * prior + lifted * lifted).sqrt() + (o.kinematic / 2.0).sqrt() + mismatch.sqrt()
}

/// The combined words of every cell: per cell the ridge of the least squares
/// toward the drift words (or no defect) that the greedy floating recursion
/// with the cell's offsets takes, with the exact charge and price.
pub(super) fn split_history(
    cells: &[DriftCell],
    layers: &(dyn Fn(usize) -> [DeclaredLayer<'static>; 2] + Sync),
) -> Vec<SplitWords> {
    let systems = systems(&cells[0].solved.packet);
    let indexed: Vec<(usize, &DriftCell)> = cells.iter().enumerate().collect();
    let menus = parallel(&indexed, |&(n, cell)| {
        let charge =
            evaluate_declared_charge(&cell.solved.packet, &cell.solved.dual, &cell.drift).unwrap();
        let plain = charge.modes().each_ref().map(|m| ratio_to_f64(&ratio(m)));
        let dk = f(cell.solved.packet.duration) * ratio_to_f64(&ratio(charge.kinematic()));
        let o = offsets(cell, &layers(n), dk);
        let entries: Vec<([f64; MODES], [f64; MODES])> = (0..systems.ridges.len())
            .map(|r| {
                let (c, p, ..) = split_entry(&systems, cell, &plain, Some(r));
                (c, p)
            })
            .collect();
        (plain, entries, o)
    });
    let mut prior = 0.0;
    let mut choices = Vec::with_capacity(cells.len());
    for (plain, entries, o) in &menus {
        let mut best = (None, recursion(prior, plain.iter().sum(), &[0.0; MODES], o));
        for (r, (charge, price)) in entries.iter().enumerate() {
            let value = recursion(prior, charge.iter().sum(), price, o);
            if value < best.1 {
                best = (Some(r), value);
            }
        }
        prior = best.1;
        choices.push(best.0);
    }
    parallel(&indexed, |&(n, cell)| {
        let plain = &menus[n].0;
        let (_, _, sum, defect, dual) = split_entry(&systems, cell, plain, choices[n]);
        let charge = evaluate_declared_charge(&cell.solved.packet, &dual, &sum).unwrap();
        let price = evaluate_declared_price(&cell.solved.packet, &defect).unwrap();
        SplitWords {
            sum,
            defect,
            dual,
            charge,
            price,
        }
    })
}

/// One combined chain: the radius and its readout, the growth word, the
/// summed roots `S`, `Za`, `Ta`, `B` of the steps, the summed quadrature
/// roots of the three mismatch parts `a`, `rho_d`, `rho_e` (crosswind price
/// with them), and the kernel's wall time over the remainder, allowance and
/// step calls.
pub(super) struct SplitChain {
    pub(super) radius: RadiusWordsV1,
    pub(super) height: f64,
    pub(super) growth: f64,
    pub(super) sums: [f64; 4],
    pub(super) parts: [f64; 3],
    pub(super) elapsed: Duration,
}

/// The combined chain over `cells` from the exact start.
pub(super) fn split_chain(
    history: &SharpHistoryAssessment,
    cells: &[DriftCell],
    words: &[SplitWords],
    layers: &(dyn Fn(usize) -> [DeclaredLayer<'static>; 2] + Sync),
) -> SplitChain {
    let mut radius = entry(history);
    let mut sums = [0.0; 4];
    let mut parts = [0.0; 3];
    let mut elapsed = Duration::ZERO;
    for (n, (cell, w)) in cells.iter().zip(words).enumerate() {
        let position = radius.cell();
        let packet = &cell.solved.packet;
        let layer = layers(n);
        let drift = drift_words(&cell.premise);
        let roots = price_roots(&w.price);
        let defect = [roots[SHARP_MODES[0]], roots[SHARP_MODES[1]]];
        let sum_price = evaluate_declared_price(packet, &w.sum).unwrap();
        let crosswind = upper_root(&ratio(&sum_price.modes()[CROSSWIND]));
        let total = [0, 1].map(|i| {
            let value = super::port::exact(drift[i]) + super::port::exact(defect[i]);
            upper(&value, ratio_to_f64(&value))
        });
        let candidates = allowance_candidates(packet, &layer, total, crosswind);
        let started = Instant::now();
        let remainder =
            ProjectionRemainderPremise::split(position, packet, &w.sum, &w.defect, drift, defect)
                .unwrap();
        let allowance = evaluate_declared_allowance(
            history,
            position,
            packet,
            &w.sum,
            &layer,
            &remainder,
            &candidates,
        )
        .unwrap();
        elapsed += started.elapsed();
        let step = step_candidates(radius.words(), packet, &w.charge, &allowance);
        sums[0] += approximate(step.charge_root);
        sums[1] += approximate(step.mismatch_root);
        sums[2] += approximate(step.traction_root);
        sums[3] += approximate(step.kinematic_root);
        let quadrature = |v: [f64; 2], c: f64| ((v[0] * v[0] + v[1] * v[1] + c * c) / 2.0).sqrt();
        let a = candidates
            .modes
            .map(|mode| approximate(mode.difference.allowance));
        parts[0] += quadrature(a, 0.0);
        parts[1] += quadrature(drift.map(approximate), 0.0);
        parts[2] += quadrature(defect.map(approximate), approximate(crosswind));
        let started = Instant::now();
        radius =
            evaluate_declared_step(&radius, packet, &w.dual, &w.sum, &allowance, &step).unwrap();
        elapsed += started.elapsed();
    }
    assert_eq!(radius.cell(), history.cells());
    let target = word(history.growth()) * super::port::exact(radius.words());
    let read = evaluate_declared_readout(&radius, upper(&target, ratio_to_f64(&target))).unwrap();
    SplitChain {
        radius: radius.words(),
        height: approximate(read.words()),
        growth: f(history.growth()),
        sums,
        parts,
        elapsed,
    }
}

/// The landed cells of 1/8 s with the defect proposer's words.
fn landed_declared() -> Vec<Declared> {
    declared_history(&WATER)
}

/// At zero drift words, the declared words as the defect and no surrogate,
/// the split route checks what the route without a surrogate checks: the
/// same traction and mismatch words, the defect words held as declared.
#[test]
fn split_without_drift_is_the_route_without_a_surrogate() {
    large(|| {
        let history = history();
        let declared = landed_declared();
        let packet = &WATER[0].packet;
        let d = &declared[0];
        let roots = price_roots(&d.price);
        let rho = [roots[0], roots[2]];
        let layer = quiet();
        let candidates = allowance_candidates(packet, &layer, rho, roots[1]);
        let checked =
            ProjectionRemainderPremise::checked_without_surrogate(0, packet, &d.declared, rho)
                .unwrap();
        let split = ProjectionRemainderPremise::split(
            0,
            packet,
            &d.declared,
            &d.declared,
            [RadiusWordsV1::ZERO; 2],
            rho,
        )
        .unwrap();
        assert_eq!(split.route(), RemainderRoute::Split);
        assert!(split.defect() == &d.declared && checked.defect() == &d.declared);
        assert_eq!(split.drift(), [RadiusWordsV1::ZERO; 2]);
        let run = |remainder: &ProjectionRemainderPremise| {
            evaluate_declared_allowance(
                &history,
                0,
                packet,
                &d.declared,
                &layer,
                remainder,
                &candidates,
            )
            .unwrap()
        };
        let (a, b) = (run(&checked), run(&split));
        assert_eq!(a.mismatch(), b.mismatch());
        assert_eq!(a.traction(), b.traction());
        assert_eq!(a.crosswind(), b.crosswind());
        assert_eq!(b.route(), RemainderRoute::Split);
    });
}

/// The drift words enter the mismatch row: `Z >= a + rho_d + rho_e` admits
/// the least word above the sum and refuses the least word above `a +
/// rho_e`; every new check refuses with its own variant.
#[test]
fn split_route_refuses_each_failing_check() {
    large(|| {
        let history = history();
        let declared = landed_declared();
        let packet = &WATER[0].packet;
        let d = &declared[0];
        let roots = price_roots(&d.price);
        let rho = [roots[0], roots[2]];
        let drift = [super::port::words(3e-5), super::port::words(2e-5)];
        let layer = quiet();
        let split =
            ProjectionRemainderPremise::split(0, packet, &d.declared, &d.declared, drift, rho)
                .unwrap();
        let total = [0, 1].map(|i| {
            let v = super::port::exact(drift[i]) + super::port::exact(rho[i]);
            upper(&v, ratio_to_f64(&v))
        });
        let good = allowance_candidates(packet, &layer, total, roots[1]);
        let allowance =
            evaluate_declared_allowance(&history, 0, packet, &d.declared, &layer, &split, &good)
                .unwrap();
        assert_eq!(allowance.route(), RemainderRoute::Split);
        let short = allowance_candidates(packet, &layer, rho, roots[1]);
        assert!(matches!(
            evaluate_declared_allowance(&history, 0, packet, &d.declared, &layer, &split, &short),
            Err(DeclaredAllowanceRefusal::Mismatch { mode: 0 })
        ));
        // A defect word below the root of its price.
        let mut low = rho;
        low[1] = super::port::words(f64::from_bits(
            (approximate(rho[1]) * (1.0 - 1e-9)).to_bits(),
        ));
        assert!(matches!(
            ProjectionRemainderPremise::split(0, packet, &d.declared, &d.declared, drift, low),
            Err(DeclaredAllowanceRefusal::RemainderPrice { mode: 2 })
        ));
        // A noncanonical drift word.
        let mut odd = drift;
        odd[0].significand >>= 1;
        odd[0].exponent += 1;
        assert!(matches!(
            ProjectionRemainderPremise::split(0, packet, &d.declared, &d.declared, odd, rho),
            Err(DeclaredAllowanceRefusal::Allowance(
                DriftAllowanceRefusal::Radius(RadiusRefusal::Noncanonical)
            ))
        ));
        // Another step, other declared words, another packet's parameters.
        assert!(matches!(
            evaluate_declared_allowance(&history, 1, packet, &d.declared, &layer, &split, &good),
            Err(DeclaredAllowanceRefusal::Remainder)
        ));
        assert!(matches!(
            evaluate_declared_allowance(
                &history,
                0,
                packet,
                &DeclaredLoadWordsV1::ZERO,
                &layer,
                &split,
                &good
            ),
            Err(DeclaredAllowanceRefusal::Declaration)
        ));
        let mut longer = packet.clone();
        longer.duration = (f(packet.duration) * 2.0).to_bits();
        let other = ProjectionRemainderPremise::split(
            0,
            &longer,
            &d.declared,
            &d.declared,
            drift,
            [upper_root(&q(1)); 2],
        )
        .unwrap();
        assert!(matches!(
            evaluate_declared_allowance(&history, 0, packet, &d.declared, &layer, &other, &good),
            Err(DeclaredAllowanceRefusal::RemainderPacket)
        ));
    });
}

/// The combined route over the four sharp cells of 1/8 s at 10 m/s, one
/// drift-aware stepper cell each: every step admits its split remainder,
/// difference words and rows; the radius is below the declared-defect
/// radius of the drift-free reference against the true profile.
#[test]
fn split_chains_through_four_sharp_cells() {
    large(|| {
        use super::defect::defect_chain;
        let history = history();
        let cells = drift_water(MODEL_10_SHEAR, DURATION, 4);
        let layers = |n: usize| {
            let words = *history.cell(n).unwrap().words();
            difference_words(&cells[n].premise, &MODEL_10, &words)
        };
        let words = split_history(&cells, &layers);
        let chain = split_chain(&history, &cells, &words, &layers);
        let landed = defect_chain(&history, &WATER, &landed_declared(), &|position| {
            let cell = *history.cell(position).unwrap().words();
            std::array::from_fn(|i| {
                let full = layer_words(&MODEL_10, i, &cell, NODE);
                DeclaredLayer {
                    difference: KernelLayer::Assumed(full),
                    surface: full.surface,
                }
            })
        });
        let (r, base) = (approximate(chain.radius), approximate(landed.radius));
        eprintln!(
            "four sharp cells at 10 m/s: combined R_4 {r:.4e}, drift-free declared defect {base:.4e}; parts a {:.3e}, rho_d {:.3e}, rho_e {:.3e}",
            chain.parts[0], chain.parts[1], chain.parts[2]
        );
        assert!(r < base);
    });
}

/// `S = 1.47 U^2` at 10 m/s, the wind of `MODEL_10`.
const MODEL_10_SHEAR: f64 = super::sharp_support::WIND_10;
/// At 5 m/s, the wind of `MODEL_5`.
const MODEL_5_SHEAR: f64 = 36.75;

/// The combined route end to end over 8 s inside the 64 sharp cells of 1/8
/// s at 10 and 5 m/s, at radius cells of 1/32, 1/128 and 1/256 s (or the
/// steps per sharp cell in `SPLIT_REFINEMENTS`), and over the 10 m/s window
/// of 2 s (16 sharp cells, its own history). Printed per chain: `G`, `R_N`
/// and `G R_N` against the reference's largest joint root, the summed roots
/// `S`, `Za`, `Ta`, `B`, the mismatch parts, the kernel's wall time per step
/// and the preparation time.
#[test]
#[ignore = "combined chains of 256 to 2048 steps at two winds per refinement; run in release"]
fn split_over_eight_seconds_at_ten_and_five_meters_per_second() {
    large(eight_seconds);
}

fn eight_seconds() {
    use super::sharp_history::{CELLS, MODEL_5, joint_sum, reserve, words_above};
    use super::sharp_support::{Searched, search};
    let started = Instant::now();
    let models = [&*MODEL_10, &*MODEL_5];
    let shears = [MODEL_10_SHEAR, MODEL_5_SHEAR];
    let searched: [Vec<Searched>; 2] = models.map(|m| (0..CELLS).map(|c| search(m, c)).collect());
    let assessed: [[SharpCellAssessment; CELLS]; 2] =
        std::array::from_fn(|w| std::array::from_fn(|c| searched[w][c].assessment));
    let histories: [SharpHistoryAssessment; 2] = std::array::from_fn(|w| {
        let candidates = words_above(&joint_sum(&assessed[w]));
        evaluate_sharp_history(&models[w].basis, &assessed[w], reserve(), &candidates).unwrap()
    });
    let window: [SharpCellAssessment; 16] = std::array::from_fn(|c| assessed[0][c]);
    let short = evaluate_sharp_history(
        &models[0].basis,
        &window,
        reserve(),
        &words_above(&joint_sum(&window)),
    )
    .unwrap();
    eprintln!("sharp histories: {:.1?}", started.elapsed());
    let per_list: Vec<usize> = std::env::var("SPLIT_REFINEMENTS")
        .map(|v| v.split(',').map(|x| x.parse().unwrap()).collect())
        .unwrap_or_else(|_| vec![4, 16, 32]);
    for per in per_list {
        let duration = DURATION / per as f64;
        let steps = CELLS * per;
        let label = format!("1/{} s", 8 * per);
        let label = label.as_str();
        let results: Vec<(String, SplitChain, f64, Duration)> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..2)
                .map(|w| {
                    let (history, short, model, shear) =
                        (&histories[w], &short, models[w], shears[w]);
                    std::thread::Builder::new()
                        .stack_size(64 << 20)
                        .spawn_scoped(s, move || {
                            let clock = Instant::now();
                            let cells = drift_water(shear, duration, steps);
                            let roots = parallel(&cells, |c| {
                                let charge = evaluate_cell(&c.solved.packet, &c.solved.dual).unwrap();
                                ratio_to_f64(&ratio(charge.endpoint_energy())).sqrt()
                            });
                            let largest = roots.iter().copied().fold(0.0, f64::max);
                            let layers = |n: usize| {
                                let words = *history.cell(n / per).unwrap().words();
                                difference_words(&cells[n].premise, model, &words)
                            };
                            let words = split_history(&cells, &layers);
                            let prepared = clock.elapsed();
                            let mut out = vec![(
                                ["10 m/s", "5 m/s"][w].to_string(),
                                split_chain(history, &cells, &words, &layers),
                                largest,
                                prepared,
                            )];
                            if w == 0 {
                                let n = 16 * per;
                                let window_largest = roots[..n].iter().copied().fold(0.0, f64::max);
                                out.push((
                                    "10 m/s over 2 s".to_string(),
                                    split_chain(short, &cells[..n], &words[..n], &layers),
                                    window_largest,
                                    prepared,
                                ));
                            }
                            let premise = cells.iter().fold([0.0_f64; 4], |acc, c| {
                                [
                                    acc[0] + c.premise.remainder[0],
                                    acc[1] + c.premise.integrated[0],
                                    acc[2] + c.premise.remainder[1],
                                    acc[3] + c.premise.integrated[1],
                                ]
                            });
                            eprintln!(
                                "{label}, {}: summed remainder majorants / largest root: mode 0 {:.4e} (before Cauchy Schwarz {:.4e}), mode 2 {:.4e} ({:.4e})",
                                ["10 m/s", "5 m/s"][w],
                                premise[0] / largest,
                                premise[1] / largest,
                                premise[2] / largest,
                                premise[3] / largest
                            );
                            out
                        })
                        .unwrap()
                })
                .collect();
            handles
                .into_iter()
                .flat_map(|h| h.join().unwrap())
                .collect()
        });
        for (name, chain, largest, prepared) in &results {
            let r = approximate(chain.radius);
            let steps = if name.contains("2 s") {
                16 * per
            } else {
                steps
            };
            eprintln!(
                "{label}, {name}: G {:.6}, R_N {r:.4e} = {:.4e} largest, G R_N {:.4e} = {:.4e} largest; sums S {:.3e}, Za {:.3e} (a {:.3e}, rho_d {:.3e}, rho_e {:.3e}), Ta {:.3e}, B {:.3e}; kernel {:.1} ms per step; preparation {prepared:.1?}",
                chain.growth,
                r / largest,
                chain.height,
                chain.height / largest,
                chain.sums[0],
                chain.sums[1],
                chain.parts[0],
                chain.parts[1],
                chain.parts[2],
                chain.sums[2],
                chain.sums[3],
                chain.elapsed.as_secs_f64() * 1e3 / steps as f64,
            );
        }
    }
    eprintln!("total {:.1?}", started.elapsed());
}
