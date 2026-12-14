//! Drift radius rows of the sharp lane on the actual stepper. The reference
//! is the forced-then-free water history of `piecewise_flow.rs`, stepped from
//! rest at radius cells of 1/8 s or finer inside the sharp history's cells of
//! 1/8 s. The benchmark covers four cells at 10 m/s, one step each, under
//! an assumed allowance of zero and of a nonzero word; the same cells in four
//! steps each; a refusal control for every variant; a differential test of
//! the step rows against exact rationals; the 64-cell baseline at 10 and
//! 5 m/s and its refinement down to 1/256 s (both ignored; run in release).
//!
//! Type-level facts are compile-fail doc tests on `DriftRadius`: no
//! conversion to or from `DimensionalRadius`, no public constructor. A step
//! takes no history argument: it reads its sharp cell from the history its
//! radius carries, so a cell of another history cannot be supplied.
use super::port::{approximate, upper, words};
use super::port_allowance::{Solved, below, ratio_to_f64, upper_root};
use super::sharp::{f, lowered, raised};
use super::sharp_history::{CELLS, MODEL_5, joint_sum, reserve, words_above};
use super::sharp_support::*;
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use navier::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusWordsV1,
};
use navier::free_surface::response::piecewise_flow::{
    PiecewiseFlowLimits, PiecewiseOperator, PiecewiseRadauPlan,
};
use navier::free_surface::response::{Budget, MODES, Traction};
use std::sync::LazyLock;
use std::time::{Duration, Instant};

/// The sharp history's cell duration, in s.
pub(super) const DURATION: f64 = 0.125;

fn radius_value(words: RadiusWordsV1) -> Q {
    super::port::exact(words)
}

/// The forcing of the cached water history: a triangle over the first second
/// on every mode, normal and tangential.
pub(super) fn forcing(time: f64) -> [Traction; MODES] {
    let triangle = if time <= 0.5 {
        2.0 * time
    } else if time <= 1.0 {
        2.0 * (1.0 - time)
    } else {
        0.0
    };
    let mut loads = [Traction::ZERO; MODES];
    for (m, load) in loads.iter_mut().enumerate() {
        let mode = (m + 1) as f64;
        load.normal = [10.0 * triangle / mode, -3.0 * triangle / mode];
        load.shear = [
            [0.002 * triangle * mode, -0.001 * triangle],
            [-0.0015 * triangle, 0.0007 * triangle * mode],
        ];
    }
    loads
}

/// The actual T9 stepper from rest under `forcing` at the benchmark, `steps`
/// cells of `duration`, with the proposer's dual of every cell. The forcing
/// has its kinks at cell ends for every duration `1/8 / 2^k`.
pub(super) fn water(duration: f64, steps: usize) -> Vec<Solved> {
    let mut budget = Budget::new(1 << 60);
    let limits = PiecewiseFlowLimits::default();
    let charge_limits = PiecewiseChargeLimits::default();
    let operator =
        PiecewiseOperator::new(Parameters::new(BENCHMARK).unwrap(), limits, &mut budget).unwrap();
    let plan = PiecewiseRadauPlan::new(&operator, duration, limits, &mut budget).unwrap();
    let dual_plan = PiecewiseDualPlan::new(&operator, charge_limits, &mut budget).unwrap();
    let mut state = operator.rest(0.0).unwrap();
    let mut out = Vec::with_capacity(steps);
    for index in 0..steps {
        let start = index as f64 * duration;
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
    }
    out
}

/// Exact charges of one cell, read outside the kernel by the proposer.
pub(super) struct Charges {
    pub(super) momentum: Q,
    pub(super) kinematic: Q,
    pub(super) energy: Q,
    pub(super) duration: Q,
    /// The charge kernel's largest intermediate, in bits.
    pub(super) bits: u32,
}

fn charges_of(packet: &PiecewiseCellWordsV1, dual: &DualNodeWords) -> Charges {
    let charge = evaluate_cell(packet, dual).unwrap();
    Charges {
        momentum: super::ratio(charge.momentum()),
        kinematic: super::ratio(charge.kinematic()),
        energy: super::ratio(charge.endpoint_energy()),
        duration: word(packet.duration),
        bits: charge.statistics().maximum_intermediate_bits,
    }
}

pub(super) fn charges(solved: &Solved) -> Charges {
    charges_of(&solved.packet, &solved.dual)
}

/// `R^2 + I / 2` and `D K / 2`.
fn targets(prior: RadiusWordsV1, charges: &Charges) -> [Q; 2] {
    let x = radius_value(prior);
    [
        &x * &x + &charges.momentum / q(2),
        &charges.duration * &charges.kinematic / q(2),
    ]
}

/// The least binary64 words that pass the three step rows.
pub(super) fn propose(
    prior: RadiusWordsV1,
    charges: &Charges,
    allowance: RadiusWordsV1,
) -> DriftStepCandidatesV1 {
    let [combined, kinematic] = targets(prior, charges);
    let combined_root = upper_root(&combined);
    let kinematic_root = upper_root(&kinematic);
    let sum = radius_value(combined_root) + radius_value(kinematic_root) + radius_value(allowance);
    let guess = approximate(combined_root) + approximate(kinematic_root) + approximate(allowance);
    DriftStepCandidatesV1 {
        combined_root,
        kinematic_root,
        next: upper(&sum, guess),
    }
}

/// The least binary64 word above `G R_N`, `G` the radius's own history's.
pub(super) fn height(radius: &DriftRadius) -> RadiusWordsV1 {
    let target = value(radius.history().growth()) * radius_value(radius.words());
    upper(&target, ratio_to_f64(&target))
}

fn rest() -> [PiecewiseModeWords; MODES] {
    [PiecewiseModeWords {
        poloidal: [[0; 2]; 54],
        transverse: [[0; 2]; 54],
        height: [0; 2],
    }; MODES]
}

/// The radius at an exact start from rest.
pub(super) fn exact_start<'b>(history: &SharpHistoryAssessment<'b>) -> DriftRadius<'b> {
    let premise = DriftEntryPremise::assumed(rest(), RadiusWordsV1::ZERO).unwrap();
    evaluate_drift_entry(history, &premise, RadiusWordsV1::ZERO).unwrap()
}

/// The allowance premise of the step from `prior` with `packet`, naming the
/// sharp cell the radius is in and the packet's start word.
fn premise(
    prior: &DriftRadius,
    packet: &PiecewiseCellWordsV1,
    words: RadiusWordsV1,
) -> DriftAllowancePremise {
    DriftAllowancePremise::assumed(prior.cell(), packet.start, words).unwrap()
}

/// The assumed route of a step's allowance.
pub(super) fn assumed(premise: DriftAllowancePremise) -> DriftStepAllowance<'static> {
    DriftStepAllowance::Assumed(premise)
}

/// Every radius `R_0, ..., R_N` of the chain over `cells` from the exact
/// start, under the assumed allowance words.
pub(super) fn chain<'b>(
    history: &SharpHistoryAssessment<'b>,
    cells: &[Solved],
    charges: &[Charges],
    allowances: &[RadiusWordsV1],
) -> Vec<DriftRadius<'b>> {
    let mut radii = vec![exact_start(history)];
    for (n, solved) in cells.iter().enumerate() {
        let prior = &radii[n];
        let allowed = premise(prior, &solved.packet, allowances[n]);
        let candidates = propose(prior.words(), &charges[n], allowances[n]);
        let next = evaluate_drift_step(
            prior,
            &solved.packet,
            &solved.dual,
            assumed(allowed),
            &candidates,
        )
        .unwrap();
        radii.push(next);
    }
    radii
}

/// The radius `R_N` and the readout `H >= G R_N` of the chain over the
/// stepper's sixteen cells of 1/32 s in the four sharp cells of `history`,
/// under zero allowances: the radius rows on any route.
pub(super) fn carried(history: &SharpHistoryAssessment) -> [RadiusWordsV1; 2] {
    let radii = chain(history, &FINE, &FINE_CHARGES, &[RadiusWordsV1::ZERO; 16]);
    let last = &radii[16];
    let read = evaluate_drift_readout(last, height(last)).unwrap();
    [last.words(), read.words()]
}

/// A thousandth of the reference's joint root at the end of every cell.
fn thousandths(charges: &[Charges]) -> Vec<RadiusWordsV1> {
    charges
        .iter()
        .map(|c| upper_root(&(&c.energy / q(1_000_000))))
        .collect()
}

/// The first four sharp drift cells at 10 m/s, the stepper's first four cells and
/// their charges.
pub(super) static FOUR: LazyLock<[SharpCellAssessment<'static>; 4]> =
    LazyLock::new(|| std::array::from_fn(|c| search(&MODEL_10, c).assessment));
pub(super) static WATER: LazyLock<Vec<Solved>> = LazyLock::new(|| water(DURATION, 4));
pub(super) static CHARGES: LazyLock<Vec<Charges>> =
    LazyLock::new(|| WATER.iter().map(charges).collect());

/// Radius steps per sharp cell of the refined chain.
pub(super) const STEPS: usize = 4;

/// The stepper's first sixteen cells of 1/32 s, four in each of the four
/// sharp cells, and their charges.
pub(super) static FINE: LazyLock<Vec<Solved>> =
    LazyLock::new(|| water(DURATION / STEPS as f64, 4 * STEPS));
pub(super) static FINE_CHARGES: LazyLock<Vec<Charges>> =
    LazyLock::new(|| FINE.iter().map(charges).collect());

pub(super) fn history() -> SharpHistoryAssessment<'static> {
    let cells = &*FOUR;
    let candidates = words_above(&joint_sum(cells));
    evaluate_sharp_history(&MODEL_10.basis, cells, reserve(), &candidates).unwrap()
}

pub(super) fn root(x: &Q) -> f64 {
    ratio_to_f64(x).sqrt()
}

#[test]
fn drift_radius_chains_four_stepper_cells_from_an_exact_start() {
    let history = history();
    let (cells, charges) = (&WATER[..], &CHARGES[..]);
    let plain = chain(&history, cells, charges, &[RadiusWordsV1::ZERO; 4]);
    let allowances = thousandths(charges);
    let drifted = chain(&history, cells, charges, &allowances);
    for n in 0..4 {
        let c = &charges[n];
        assert!(c.momentum > q(0) && c.kinematic > q(0));
        // One step per sharp cell: every step ends on a boundary.
        assert_eq!(plain[n + 1].stepped(), n + 1);
        assert_eq!(plain[n + 1].cell(), n + 1);
        // Growth free: the radii never decrease, and the allowance only
        // raises them.
        let (r, s) = (
            radius_value(plain[n].words()),
            radius_value(plain[n + 1].words()),
        );
        assert!(r <= s && s <= radius_value(drifted[n + 1].words()));
        eprintln!(
            "cell {n}: sqrt(I/2) {:.4e}, sqrt(D K/2) {:.4e}, R {:.4e}, drifted {:.4e}, reference root {:.4e}",
            root(&(&c.momentum / q(2))),
            root(&(&c.duration * &c.kinematic / q(2))),
            approximate(plain[n + 1].words()),
            approximate(drifted[n + 1].words()),
            root(&c.energy),
        );
    }
    // The last allowance adds itself, all of them at most their sum, up to
    // the rounding of the four next words.
    let r = radius_value(plain[4].words());
    let s = radius_value(drifted[4].words());
    let total: Q = allowances.iter().map(|w| radius_value(*w)).sum();
    let ulps = Q::new(BigInt::from(1), BigInt::from(1_u64 << 48));
    assert!(s >= &r * (q(1) - &ulps) + radius_value(allowances[3]));
    assert!(s <= (&r + &total) * (q(1) + &ulps));
    for radius in [&plain[4], &drifted[4]] {
        let top = height(radius);
        let read = evaluate_drift_readout(radius, top).unwrap();
        assert_eq!(read.words(), top);
        assert_eq!(read.history().growth(), history.growth());
    }
}

/// Controls on the four-cell chain: every variant once, at its boundary
/// where it has one.
#[test]
fn drift_radius_refuses_each_failing_check() {
    use DriftRadiusRefusal as R;
    let history = history();
    let (cells, charges) = (&WATER[..], &CHARGES[..]);
    // Entry: `R_0 >= e` flips at `e`; an exact start admits only zero.
    let e = words(1e-3);
    let premise = DriftEntryPremise::assumed(rest(), e).unwrap();
    assert_eq!(
        evaluate_drift_entry(&history, &premise, e).unwrap().words(),
        e
    );
    assert!(matches!(
        evaluate_drift_entry(&history, &premise, below(e)),
        Err(R::InsufficientEntry)
    ));
    let start = DriftEntryPremise::assumed(rest(), RadiusWordsV1::ZERO).unwrap();
    assert!(matches!(
        evaluate_drift_entry(&history, &start, e),
        Err(R::Radius(RadiusRefusal::NonzeroForZero))
    ));
    let noncanonical = RadiusWordsV1 {
        significand: 1,
        exponent: 0,
    };
    assert!(matches!(
        DriftEntryPremise::assumed(rest(), noncanonical),
        Err(R::Radius(RadiusRefusal::Noncanonical))
    ));
    assert!(matches!(
        DriftAllowancePremise::assumed(0, 0, noncanonical),
        Err(R::Radius(RadiusRefusal::Noncanonical))
    ));

    // Step controls at step 1, in sharp cell 1.
    let radii = chain(&history, cells, charges, &[RadiusWordsV1::ZERO; 4]);
    let prior = &radii[1];
    let none = |cell: usize, start: u64| {
        DriftAllowancePremise::assumed(cell, start, RadiusWordsV1::ZERO).unwrap()
    };
    let own = propose(prior.words(), &charges[1], RadiusWordsV1::ZERO);
    let step = |packet: &PiecewiseCellWordsV1,
                dual: &DualNodeWords,
                allowance: DriftAllowancePremise,
                candidates: DriftStepCandidatesV1| {
        evaluate_drift_step(prior, packet, dual, assumed(allowance), &candidates)
    };
    let (packet, dual) = (&cells[1].packet, &cells[1].dual);
    let mine = none(1, packet.start);
    assert_eq!(
        step(packet, dual, mine, own).unwrap().words(),
        radii[2].words()
    );
    // Wrong order: cell 2's packet at step 1 does not join.
    assert!(matches!(
        step(&cells[2].packet, &cells[2].dual, mine, own),
        Err(R::Join { step: 1 })
    ));
    // Broken join: one source word one unit off.
    let mut broken = packet.clone();
    broken.source[2].poloidal[7][1] += 1;
    assert!(matches!(
        step(&broken, dual, mine, own),
        Err(R::Join { step: 1 })
    ));
    // Foreign medium: one parameter word one ulp off.
    let mut foreign = packet.clone();
    foreign.parameters[2] = raised(foreign.parameters[2]);
    assert!(matches!(
        step(&foreign, dual, mine, own),
        Err(R::Foreign { step: 1 })
    ));
    // Time: the start word one ulp late (a gap) or early (an overlap).
    for changed in [raised(packet.start), lowered(packet.start)] {
        let mut moved = packet.clone();
        moved.start = changed;
        assert!(matches!(
            step(&moved, dual, none(1, changed), own),
            Err(R::Time { step: 1 })
        ));
    }
    // The duration one ulp long crosses the end of the sharp cell; one ulp
    // short stays inside it, and the next packet then starts one ulp late.
    let mut long = packet.clone();
    long.duration = raised(packet.duration);
    assert!(matches!(
        step(&long, dual, mine, own),
        Err(R::Crossing { step: 1 })
    ));
    let mut short = packet.clone();
    short.duration = lowered(packet.duration);
    let cut = &charges_of(&short, dual);
    let inside = step(
        &short,
        dual,
        mine,
        propose(prior.words(), cut, RadiusWordsV1::ZERO),
    )
    .unwrap();
    assert_eq!((inside.stepped(), inside.cell()), (2, 1));
    let next = &cells[2].packet;
    let late = propose(inside.words(), &charges[2], RadiusWordsV1::ZERO);
    assert!(matches!(
        evaluate_drift_step(
            &inside,
            next,
            &cells[2].dual,
            assumed(none(1, next.start)),
            &late
        ),
        Err(R::Time { step: 2 })
    ));
    assert!(matches!(
        evaluate_drift_readout(&inside, height(&inside)),
        Err(R::Incomplete { cell: 1 })
    ));
    let mut backward = packet.clone();
    backward.duration = (-DURATION).to_bits();
    assert!(matches!(
        step(&backward, dual, mine, own),
        Err(R::Radius(RadiusRefusal::NonpositiveDuration))
    ));
    // The allowance premise of another sharp cell, or of another start.
    assert!(matches!(
        step(packet, dual, none(2, packet.start), own),
        Err(R::Allowance { step: 1 })
    ));
    assert!(matches!(
        step(packet, dual, none(1, cells[2].packet.start), own),
        Err(R::Allowance { step: 1 })
    ));
    // A dual the charge kernel refuses.
    let mut bad = dual.clone();
    bad.values[1][0].poloidal[3][0] = f64::NAN.to_bits();
    assert!(matches!(
        step(packet, &bad, mine, own),
        Err(R::Charge {
            step: 1,
            refusal: ChargeRefusal::Nonfinite
        })
    ));
    // Each row one binary64 ulp below its least passing word.
    let mut low = own;
    low.combined_root = below(low.combined_root);
    assert!(matches!(
        step(packet, dual, mine, low),
        Err(R::InsufficientCombinedRoot { step: 1 })
    ));
    let mut low = own;
    low.kinematic_root = below(low.kinematic_root);
    assert!(matches!(
        step(packet, dual, mine, low),
        Err(R::InsufficientKinematicRoot { step: 1 })
    ));
    let mut low = own;
    low.next = below(low.next);
    assert!(matches!(
        step(packet, dual, mine, low),
        Err(R::InsufficientNext { step: 1 })
    ));
    // The next row adds the allowance.
    let allowance = words(1e-3);
    let fed_premise = DriftAllowancePremise::assumed(1, packet.start, allowance).unwrap();
    assert!(matches!(
        step(packet, dual, fed_premise, own),
        Err(R::InsufficientNext { step: 1 })
    ));
    let fed = propose(prior.words(), &charges[1], allowance);
    step(packet, dual, fed_premise, fed).unwrap();
    let mut odd = own;
    odd.kinematic_root = noncanonical;
    assert!(matches!(
        step(packet, dual, mine, odd),
        Err(R::Radius(RadiusRefusal::Noncanonical))
    ));
    // Past the horizon.
    assert!(matches!(
        evaluate_drift_step(
            &radii[4],
            packet,
            dual,
            assumed(none(4, packet.start)),
            &own
        ),
        Err(R::Complete)
    ));

    // Readout: before the last cell, one ulp low, and at the growth word of
    // the radius's own history.
    assert!(matches!(
        evaluate_drift_readout(&radii[3], height(&radii[3])),
        Err(R::Incomplete { cell: 3 })
    ));
    let last = &radii[4];
    let top = height(last);
    evaluate_drift_readout(last, top).unwrap();
    assert!(matches!(
        evaluate_drift_readout(last, below(top)),
        Err(R::InsufficientHeight)
    ));
    // A second history over the same cells with twice the growth word: its
    // radius steps to the same words, and is read at its own growth.
    let mut wider = words_above(&joint_sum(&*FOUR));
    wider.growth = (2.0 * f(wider.growth)).to_bits();
    let other = evaluate_sharp_history(&MODEL_10.basis, &FOUR, reserve(), &wider).unwrap();
    let theirs = chain(&other, cells, charges, &[RadiusWordsV1::ZERO; 4]);
    assert_eq!(theirs[4].words(), last.words());
    assert!(matches!(
        evaluate_drift_readout(&theirs[4], top),
        Err(R::InsufficientHeight)
    ));
    evaluate_drift_readout(&theirs[4], height(&theirs[4])).unwrap();
}

/// The four sharp cells in four radius steps each, under the same history
/// and growth word: the sharp cell advances exactly at its end, the readout
/// waits for the horizon, and the radius is below the one-step radius.
/// Controls inside a sharp cell: a step across its end, a start one ulp off,
/// and the allowance premise of another step.
#[test]
fn drift_radius_steps_inside_its_sharp_cells() {
    use DriftRadiusRefusal as R;
    let history = history();
    let (cells, charges) = (&FINE[..], &FINE_CHARGES[..]);
    let zero = [RadiusWordsV1::ZERO; 4 * STEPS];
    let radii = chain(&history, cells, charges, &zero);
    for n in 0..4 * STEPS {
        assert_eq!(value(cells[n].packet.start), q(n as i64) / q(32));
        assert_eq!(radii[n + 1].stepped(), n + 1);
        assert_eq!(radii[n + 1].cell(), (n + 1) / STEPS);
        assert!(radius_value(radii[n].words()) <= radius_value(radii[n + 1].words()));
    }
    let last = &radii[4 * STEPS];
    let read = evaluate_drift_readout(last, height(last)).unwrap();
    assert_eq!(read.history().growth(), history.growth());
    for n in [1, STEPS, 4 * STEPS - 1] {
        assert!(matches!(
            evaluate_drift_readout(&radii[n], height(&radii[n])),
            Err(R::Incomplete { cell }) if cell == n / STEPS
        ));
    }
    let coarse = chain(&history, &WATER, &CHARGES, &[RadiusWordsV1::ZERO; 4]);
    let (fine, one) = (approximate(last.words()), approximate(coarse[4].words()));
    eprintln!("four sharp cells: R_N {one:.4e} in one step each, {fine:.4e} in four");
    assert!(fine < one / 8.0, "{fine} against {one}");

    // Step 2 starts at 1/16, inside sharp cell 0; step 3 ends on its end.
    let none = |cell: usize, start: u64| {
        DriftAllowancePremise::assumed(cell, start, RadiusWordsV1::ZERO).unwrap()
    };
    let at = |n: usize, packet: &PiecewiseCellWordsV1, allowance: DriftAllowancePremise| {
        let candidates = propose(radii[n].words(), &charges[n], RadiusWordsV1::ZERO);
        evaluate_drift_step(
            &radii[n],
            packet,
            &cells[n].dual,
            assumed(allowance),
            &candidates,
        )
    };
    let (two, three) = (&cells[2].packet, &cells[3].packet);
    assert_eq!(
        at(2, two, none(0, two.start)).unwrap().words(),
        radii[3].words()
    );
    // A step of 1/8 s from 1/16 s ends at 3/16 s, past the sharp end at 1/8.
    let mut across = two.clone();
    across.duration = DURATION.to_bits();
    assert!(matches!(
        at(2, &across, none(0, two.start)),
        Err(R::Crossing { step: 2 })
    ));
    let mut over = three.clone();
    over.duration = raised(three.duration);
    assert!(matches!(
        at(3, &over, none(0, three.start)),
        Err(R::Crossing { step: 3 })
    ));
    for changed in [raised(two.start), lowered(two.start)] {
        let mut moved = two.clone();
        moved.start = changed;
        assert!(matches!(
            at(2, &moved, none(0, changed)),
            Err(R::Time { step: 2 })
        ));
    }
    // The premises of step 1 (its start) and of sharp cell 1 (this start).
    for other in [none(0, cells[1].packet.start), none(1, two.start)] {
        assert!(matches!(at(2, two, other), Err(R::Allowance { step: 2 })));
    }
}

/// The capacity row at its boundary: from an exact start at rest, a step of
/// `1/8 / DRIFT_STEPS_PER_CELL` s is admitted and one a binary64 ulp shorter
/// is refused.
#[test]
fn drift_radius_refuses_a_step_below_its_share_of_the_sharp_cell() {
    let history = history();
    let start = exact_start(&history);
    let share = DURATION / DRIFT_STEPS_PER_CELL as f64;
    let step = |duration: f64| {
        let packet = super::empty(BENCHMARK, duration);
        let allowance = premise(&start, &packet, RadiusWordsV1::ZERO);
        let candidates = DriftStepCandidatesV1 {
            combined_root: RadiusWordsV1::ZERO,
            kinematic_root: RadiusWordsV1::ZERO,
            next: RadiusWordsV1::ZERO,
        };
        evaluate_drift_step(
            &start,
            &packet,
            &DualNodeWords::ZERO,
            assumed(allowance),
            &candidates,
        )
    };
    let inside = step(share).unwrap();
    assert_eq!((inside.stepped(), inside.cell()), (1, 0));
    assert!(matches!(
        step(share.next_down()),
        Err(DriftRadiusRefusal::Capacity { step: 0 })
    ));
}

/// The first cell of the history under the water packet and under the rest
/// packet, whose charges vanish so every target can be zero.
static FIRST: LazyLock<[(Solved, Charges); 2]> = LazyLock::new(|| {
    let rest = Solved {
        packet: super::empty(BENCHMARK, DURATION),
        dual: DualNodeWords::ZERO,
    };
    let water = Solved {
        packet: WATER[0].packet.clone(),
        dual: WATER[0].dual.clone(),
    };
    [rest, water].map(|solved| {
        let c = charges(&solved);
        (solved, c)
    })
});

/// The binary64 word `delta` steps from `word`, at least zero. Above zero
/// the steps are `2^-900` apart: subnormal words are out of radius range.
fn stepped(word: RadiusWordsV1, delta: i64) -> RadiusWordsV1 {
    if word.significand == 0 {
        return words(2f64.powi(-900) * delta.max(0) as f64);
    }
    let bits = approximate(word).to_bits() as i64;
    words(f64::from_bits((bits + delta).max(0) as u64))
}

#[derive(Debug, PartialEq, Eq)]
enum Outcome {
    Accepted,
    NonzeroForZero,
    Combined,
    Kinematic,
    Next,
}

/// The step rows on exact rationals, in the kernel's order.
fn oracle(
    prior: RadiusWordsV1,
    charges: &Charges,
    allowance: RadiusWordsV1,
    c: &DriftStepCandidatesV1,
) -> Outcome {
    let [combined, kinematic] = targets(prior, charges);
    let covers = |word: RadiusWordsV1, target: &Q, short: Outcome| {
        let v = radius_value(word);
        if *target == q(0) && word.significand != 0 {
            Some(Outcome::NonzeroForZero)
        } else if &v * &v < *target {
            Some(short)
        } else {
            None
        }
    };
    if let Some(out) = covers(c.combined_root, &combined, Outcome::Combined) {
        return out;
    }
    if let Some(out) = covers(c.kinematic_root, &kinematic, Outcome::Kinematic) {
        return out;
    }
    let sum =
        radius_value(c.combined_root) + radius_value(c.kinematic_root) + radius_value(allowance);
    if sum == q(0) && c.next.significand != 0 {
        Outcome::NonzeroForZero
    } else if radius_value(c.next) < sum {
        Outcome::Next
    } else {
        Outcome::Accepted
    }
}

fn outcome(result: &Result<DriftRadius, DriftRadiusRefusal>) -> Outcome {
    match result {
        Ok(_) => Outcome::Accepted,
        Err(DriftRadiusRefusal::Radius(RadiusRefusal::NonzeroForZero)) => Outcome::NonzeroForZero,
        Err(DriftRadiusRefusal::InsufficientCombinedRoot { step: 0 }) => Outcome::Combined,
        Err(DriftRadiusRefusal::InsufficientKinematicRoot { step: 0 }) => Outcome::Kinematic,
        Err(DriftRadiusRefusal::InsufficientNext { step: 0 }) => Outcome::Next,
        Err(other) => panic!("unexpected refusal {other:?}"),
    }
}

/// A word `scale 2^power (1 + fraction)`, or zero.
fn scaled(scale: f64, choice: Option<(i32, f64)>) -> RadiusWordsV1 {
    match choice {
        None => RadiusWordsV1::ZERO,
        Some((power, fraction)) => words(scale * 2f64.powi(power) * (1.0 + fraction)),
    }
}

/// One differential case: the packet, the prior and allowance as octaves
/// around the charge root (`None` is zero), and per row the binary64 step
/// from its least passing word and whether the word is zero instead.
type Case = (
    usize,
    Option<(i32, f64)>,
    Option<(i32, f64)>,
    [i64; 3],
    [bool; 3],
);

/// Runs one case through the kernel and the rational oracle; returns the
/// kernel's outcome once both agree.
fn differential(history: &SharpHistoryAssessment, case: Case) -> Result<Outcome, String> {
    let (which, prior, allowance, offsets, zeroed) = case;
    let (solved, charges) = &FIRST[which];
    let scale = if charges.momentum == q(0) {
        1e-3
    } else {
        root(&(&charges.momentum / q(2)))
    };
    let prior = scaled(scale, prior);
    let allowance = scaled(scale, allowance);
    let least = propose(prior, charges, allowance);
    let pick = |word: RadiusWordsV1, i: usize| {
        if zeroed[i] {
            RadiusWordsV1::ZERO
        } else {
            stepped(word, offsets[i])
        }
    };
    let mut candidates = DriftStepCandidatesV1 {
        combined_root: pick(least.combined_root, 0),
        kinematic_root: pick(least.kinematic_root, 1),
        next: least.next,
    };
    let sum = radius_value(candidates.combined_root)
        + radius_value(candidates.kinematic_root)
        + radius_value(allowance);
    candidates.next = pick(upper(&sum, ratio_to_f64(&sum)), 2);
    let entry = DriftEntryPremise::assumed(rest(), prior).unwrap();
    let entered = evaluate_drift_entry(history, &entry, prior).unwrap();
    let allowed = premise(&entered, &solved.packet, allowance);
    let actual = evaluate_drift_step(
        &entered,
        &solved.packet,
        &solved.dual,
        assumed(allowed),
        &candidates,
    );
    let expected = oracle(prior, charges, allowance, &candidates);
    let got = outcome(&actual);
    if got != expected {
        return Err(format!("{case:?}: kernel {got:?}, oracle {expected:?}"));
    }
    if let Ok(next) = actual
        && (next.words() != candidates.next || next.stepped() != 1)
    {
        return Err(format!("{case:?}: accepted other words"));
    }
    Ok(got)
}

/// Exact thresholds of the step rows: one directed case per outcome, then
/// 16 random cases with priors and allowances across 24 octaves and
/// candidates within two ulps of their least passing words, or zero. An
/// unoptimized charge call takes about 1.3 MiB of stack and the runner more,
/// so the cases run on a thread of 8 MiB.
#[test]
fn step_rows_match_the_rational_oracle() {
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(rational_oracle_cases)
        .unwrap()
        .join()
        .unwrap();
}

fn rational_oracle_cases() {
    use proptest::test_runner::{Config, TestCaseError, TestRunner};
    let history = history();
    let (rest, water, half) = (0, 1, Some((0, 0.5)));
    let none = [false; 3];
    let directed: [(Case, Outcome); 7] = [
        ((water, half, half, [0, 0, 0], none), Outcome::Accepted),
        ((water, half, half, [-1, 0, 0], none), Outcome::Combined),
        ((water, half, half, [0, -1, 0], none), Outcome::Kinematic),
        ((water, half, half, [0, 0, -1], none), Outcome::Next),
        ((rest, None, None, [1, 0, 0], none), Outcome::NonzeroForZero),
        ((rest, None, None, [0, 1, 0], none), Outcome::NonzeroForZero),
        ((rest, None, None, [0, 0, 1], none), Outcome::NonzeroForZero),
    ];
    for (case, expected) in directed {
        assert_eq!(differential(&history, case).unwrap(), expected, "{case:?}");
    }
    let octaves = || proptest::option::weighted(0.8, (-12..12_i32, 0.0..1.0_f64));
    let cases = (
        0..2_usize,
        octaves(),
        octaves(),
        proptest::array::uniform3(-2..=2_i64),
        proptest::array::uniform3(proptest::bool::weighted(0.1)),
    );
    let config = Config {
        failure_persistence: None,
        ..Config::with_cases(16)
    };
    TestRunner::new(config)
        .run(&cases, |case| {
            differential(&history, case)
                .map(|_| ())
                .map_err(TestCaseError::fail)
        })
        .unwrap();
}

/// The joint height root of the reference at the end of a cell,
/// `sqrt(sum_{m,p} R_m eta^2 / 2)`, in floats.
pub(super) fn height_root(packet: &PiecewiseCellWordsV1) -> f64 {
    let [_, rho, _, g, gamma, k0] = BENCHMARK;
    let mut sum = 0.0;
    for (m, wave) in WAVES.iter().enumerate() {
        let count = f64::from(wave[0] * wave[0] + wave[1] * wave[1]);
        let restoring = rho * g + gamma * k0 * k0 * count;
        for eta in packet.stages[1][m].height {
            sum += restoring * f(eta) * f(eta) / 2.0;
        }
    }
    sum.sqrt()
}

/// The baseline the design could not compute: the per-cell roots of the
/// residual and kinematic charges of the stepper's reference, and `R_N` and
/// `G R_N` relative to the reference's joint root and height root at the
/// horizon, under an allowance of zero and of a thousandth of the reference
/// root per cell. The radius rows do not read the wind: both histories step
/// to the same words, and only `G` differs. At cells of 1/8 s the residual
/// charge dominates, `R_N` about 19 joint roots.
#[test]
#[ignore = "64 cells per wind; run in release"]
fn drift_radius_baseline_over_eight_seconds_at_ten_and_five_meters_per_second() {
    let cells = water(DURATION, CELLS);
    let charges: Vec<Charges> = cells.iter().map(charges).collect();
    let mut sums = [0.0; 2];
    for (n, c) in charges.iter().enumerate() {
        let residual = root(&(&c.momentum / q(2)));
        let kinematic = root(&(&c.duration * &c.kinematic / q(2)));
        sums[0] += residual;
        sums[1] += kinematic;
        eprintln!(
            "cell {n}: sqrt(I/2) {residual:.4e}, sqrt(D K/2) {kinematic:.4e}, reference root {:.4e}",
            root(&c.energy)
        );
    }
    let joint = root(&charges[CELLS - 1].energy);
    let heights = height_root(&cells[CELLS - 1].packet);
    eprintln!(
        "sums: sqrt(I/2) {:.4e}, sqrt(D K/2) {:.4e}; horizon reference: joint root {joint:.4e}, height root {heights:.4e}",
        sums[0], sums[1]
    );
    let allowances = [vec![RadiusWordsV1::ZERO; CELLS], thousandths(&charges)];
    let mut finals = Vec::new();
    for (label, model) in [("10 m/s", &*MODEL_10), ("5 m/s", &*MODEL_5)] {
        let searched: Vec<Searched> = (0..CELLS).map(|c| search(model, c)).collect();
        let assessed: [SharpCellAssessment; CELLS] =
            std::array::from_fn(|c| searched[c].assessment);
        let candidates = words_above(&joint_sum(&assessed));
        let history =
            evaluate_sharp_history(&model.basis, &assessed, reserve(), &candidates).unwrap();
        for (kind, allowed) in ["zero", "thousandth"].iter().zip(&allowances) {
            let radii = chain(&history, &cells, &charges, allowed);
            let last = &radii[CELLS];
            let top = height(last);
            let read = evaluate_drift_readout(last, top).unwrap();
            let r = approximate(last.words());
            let h = approximate(read.words());
            eprintln!(
                "{label}, allowance {kind}: G {:.6}, R_N {r:.4e} = {:.4e} joint root, G R_N {h:.4e} = {:.4e} joint root = {:.4e} height root",
                f(history.growth()),
                r / joint,
                h / joint,
                h / heights,
            );
            assert!(radius_value(read.words()) >= radius_value(last.words()));
            finals.push(last.words());
        }
    }
    assert_eq!(finals[0..2], finals[2..4]);
    assert!(finals[0] != finals[1]);
    let ratio = approximate(finals[0]) / joint;
    assert!((19.0..19.5).contains(&ratio), "R_N / joint root {ratio}");
}

/// Radius steps per sharp cell of the refinement: radius cells of 1/8 to
/// 1/256 s.
const REFINEMENTS: [usize; 6] = [1, 2, 4, 8, 16, 32];

/// The charges of every cell on up to eight threads, with the summed wall
/// time of the calls.
pub(super) fn charged(cells: &[Solved]) -> (Vec<Charges>, Duration) {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
    std::thread::scope(|s| {
        let handles: Vec<_> = cells
            .chunks(cells.len().div_ceil(threads))
            .map(|part| {
                std::thread::Builder::new()
                    .stack_size(8 << 20)
                    .spawn_scoped(s, move || {
                        let mut spent = Duration::ZERO;
                        let out: Vec<Charges> = part
                            .iter()
                            .map(|solved| {
                                let started = Instant::now();
                                let c = charges(solved);
                                spent += started.elapsed();
                                c
                            })
                            .collect();
                        (out, spent)
                    })
                    .unwrap()
            })
            .collect();
        let mut all = Vec::with_capacity(cells.len());
        let mut spent = Duration::ZERO;
        for handle in handles {
            let (out, part) = handle.join().unwrap();
            all.extend(out);
            spent += part;
        }
        (all, spent)
    })
}

/// One wind's chain at one refinement, with zero allowance.
struct Chained {
    radius: RadiusWordsV1,
    height: f64,
    growth: f64,
    /// Wall time of the kernel steps alone.
    elapsed: Duration,
    /// The radius rows' largest intermediate, in bits.
    bits: u32,
}

fn chained(history: &SharpHistoryAssessment, cells: &[Solved], charges: &[Charges]) -> Chained {
    let mut radius = exact_start(history);
    let mut elapsed = Duration::ZERO;
    let mut bits = 0;
    for (n, solved) in cells.iter().enumerate() {
        let allowed = premise(&radius, &solved.packet, RadiusWordsV1::ZERO);
        let candidates = propose(radius.words(), &charges[n], RadiusWordsV1::ZERO);
        let started = Instant::now();
        radius = evaluate_drift_step(
            &radius,
            &solved.packet,
            &solved.dual,
            assumed(allowed),
            &candidates,
        )
        .unwrap();
        elapsed += started.elapsed();
        bits = bits.max(radius.statistics().maximum_intermediate_bits);
    }
    assert_eq!(radius.cell(), history.cells());
    let read = evaluate_drift_readout(&radius, height(&radius)).unwrap();
    Chained {
        radius: radius.words(),
        height: approximate(read.words()),
        growth: f(history.growth()),
        elapsed,
        bits: bits.max(read.statistics().maximum_intermediate_bits),
    }
}

/// `log2(a / b)`: the order in the cell duration between two refinements a
/// factor two apart.
fn order(a: f64, b: f64) -> f64 {
    (a / b).log2()
}

/// The refinement the rows were built for: radius cells of 1/8 to 1/256 s
/// inside the 64 sharp cells of 1/8 s at 10 and 5 m/s, under one history
/// and growth word per wind, with zero allowance. Per refinement the stepper
/// is rerun at the radius cell, so each row bounds the error against its own
/// reference. Printed per refinement: the sums of `sqrt(I/2)` and
/// `sqrt(D K/2)` and the quadrature `sqrt(sum I/2)`; `R_N`, and `G R_N` per
/// wind, relative to the reference's joint and height roots at 8 s and to
/// its largest joint root at a cell end; wall times per step, the proposer's
/// charges on eight threads and the two winds' chains on one each; and the
/// largest intermediates. Then the observed orders. The radius rows do not
/// read the wind, so both winds step to the same words.
#[test]
#[ignore = "4032 radius steps per wind, about eight minutes; run in release"]
fn drift_radius_refined_inside_the_sharp_cells_over_eight_seconds() {
    let started = Instant::now();
    let searched: [Vec<Searched>; 2] =
        [&*MODEL_10, &*MODEL_5].map(|model| (0..CELLS).map(|c| search(model, c)).collect());
    let assessed: [[SharpCellAssessment; CELLS]; 2] =
        std::array::from_fn(|w| std::array::from_fn(|c| searched[w][c].assessment));
    let models = [&*MODEL_10, &*MODEL_5];
    let histories: [SharpHistoryAssessment; 2] = std::array::from_fn(|w| {
        let candidates = words_above(&joint_sum(&assessed[w]));
        evaluate_sharp_history(&models[w].basis, &assessed[w], reserve(), &candidates).unwrap()
    });
    eprintln!("sharp histories: {:?}", started.elapsed());
    let mut table: Vec<[f64; 4]> = Vec::new();
    for per in REFINEMENTS {
        let duration = DURATION / per as f64;
        let steps = CELLS * per;
        let clock = Instant::now();
        let cells = water(duration, steps);
        let stepper = clock.elapsed();
        let (charges, charging) = charged(&cells);
        let mut sums = [0.0; 2];
        let mut quadrature = q(0);
        let mut largest: f64 = 0.0;
        let mut charge_bits = 0;
        for c in &charges {
            sums[0] += root(&(&c.momentum / q(2)));
            sums[1] += root(&(&c.duration * &c.kinematic / q(2)));
            quadrature += &c.momentum / q(2);
            largest = largest.max(root(&c.energy));
            charge_bits = charge_bits.max(c.bits);
        }
        let quadrature = root(&quadrature);
        let joint = root(&charges[steps - 1].energy);
        let heights = height_root(&cells[steps - 1].packet);
        let [ten, five] = std::thread::scope(|s| {
            histories
                .each_ref()
                .map(|history| {
                    std::thread::Builder::new()
                        .stack_size(8 << 20)
                        .spawn_scoped(s, || chained(history, &cells, &charges))
                        .unwrap()
                })
                .map(|handle| handle.join().unwrap())
        });
        assert_eq!(ten.radius, five.radius);
        let r = approximate(ten.radius);
        let label = format!("1/{} s", 8 * per);
        eprintln!(
            "{label}: N {steps}; sum sqrt(I/2) {:.4e}, sqrt(sum I/2) {quadrature:.4e}, sum sqrt(D K/2) {:.4e}",
            sums[0], sums[1]
        );
        eprintln!(
            "{label}: reference at 8 s joint {joint:.4e}, height {heights:.4e}; largest joint {largest:.4e}"
        );
        eprintln!(
            "{label}: R_N {r:.4e} = {:.4e} joint = {:.4e} height = {:.4e} largest",
            r / joint,
            r / heights,
            r / largest
        );
        for (wind, read) in [("10 m/s", &ten), ("5 m/s", &five)] {
            eprintln!(
                "{label}, {wind}: G {:.6}, G R_N {:.4e} = {:.4e} joint = {:.4e} height = {:.4e} largest; kernel {:.1} ms per step, {:.2?} in all",
                read.growth,
                read.height,
                read.height / joint,
                read.height / heights,
                read.height / largest,
                read.elapsed.as_secs_f64() * 1e3 / steps as f64,
                read.elapsed,
            );
        }
        eprintln!(
            "{label}: proposer charge {:.1} ms per call, stepper {:.1} ms per cell; bits: radius rows {}, charge {charge_bits}",
            charging.as_secs_f64() * 1e3 / steps as f64,
            stepper.as_secs_f64() * 1e3 / steps as f64,
            ten.bits.max(five.bits),
        );
        if per == 1 {
            let ratio = r / joint;
            assert!((19.0..19.5).contains(&ratio), "R_N / joint root {ratio}");
        }
        table.push([sums[0], quadrature, sums[1], r]);
    }
    for k in 1..table.len() {
        let (a, b) = (&table[k - 1], &table[k]);
        eprintln!(
            "order 1/{} to 1/{} s: sum sqrt(I/2) {:.3}, sqrt(sum I/2) {:.3}, sum sqrt(D K/2) {:.3}, R_N {:.3}",
            8 * REFINEMENTS[k - 1],
            8 * REFINEMENTS[k],
            order(a[0], b[0]),
            order(a[1], b[1]),
            order(a[2], b[2]),
            order(a[3], b[3]),
        );
        assert!(b[3] < a[3]);
    }
    eprintln!("total {:?}", started.elapsed());
}
