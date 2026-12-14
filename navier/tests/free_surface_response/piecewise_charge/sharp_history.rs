//! Four sharp drift cells with refusal and boundary controls, and
//! a synthetic history whose per-cell maximum
//! changes mode, and the full 64-cell histories at 10 and 5 m/s (ignored;
//! run in release).
use super::sharp::{f, lowered, mutated, raised, ratio};
use super::sharp_support::*;
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use std::time::Instant;

/// Cells of 1/8 s over 8 s.
pub(super) const CELLS: usize = 64;

/// 5 m/s: `S = 1.47 U^2`.
pub(super) static MODEL_5: std::sync::LazyLock<Model> = std::sync::LazyLock::new(|| model(36.75));

/// The report's slab image reserve `1e-40`, rounded up.
pub(super) fn reserve() -> u64 {
    super::definite::above(&Q::new(BigInt::from(1), BigInt::from(10).pow(40)))
}

/// `reserve + sum_c K_{c,m} D_c` per mode: diagnostics, not certified.
fn mode_sums(cells: &[SharpCellAssessment]) -> [Q; 2] {
    std::array::from_fn(|position| {
        let mut sum = value(reserve());
        for cell in cells {
            let w = cell.words();
            sum += value(w.modes[position].rate) * (value(w.end) - value(w.start));
        }
        sum
    })
}

/// `reserve + sum_c max_m K_{c,m} D_c`, the certified joint sum.
pub(super) fn joint_sum(cells: &[SharpCellAssessment]) -> Q {
    let mut sum = value(reserve());
    for cell in cells {
        let w = cell.words();
        let rate = value(w.modes[0].rate).max(value(w.modes[1].rate));
        sum += rate * (value(w.end) - value(w.start));
    }
    sum
}

/// The least exponent and growth words above `sum`.
pub(super) fn words_above(sum: &Q) -> SharpHistoryCandidatesV1 {
    let exponent = super::definite::above(sum);
    let x = value(exponent);
    SharpHistoryCandidatesV1 {
        exponent,
        growth: super::definite::above(&(q(1) + &x + &x * &x)),
    }
}

/// `exp(x)` upper by 30 Taylor terms plus a geometric remainder, `0 <= x < 1`.
fn exp_upper(x: &Q) -> Q {
    let mut sum = q(1);
    let mut term = q(1);
    for j in 1..30 {
        term = term * x / q(j);
        sum += &term;
    }
    let next = &term * x / q(30);
    sum + &next / (q(1) - x / q(31))
}

#[test]
fn four_cell_history_accepts_and_refuses_each_failing_check() {
    let model = &*MODEL_10;
    let started = Instant::now();
    let cells: Vec<Searched> = (0..4).map(|c| search(model, c)).collect();
    let assessed: [SharpCellAssessment; 4] = std::array::from_fn(|c| cells[c].assessment);
    let candidates = words_above(&joint_sum(&assessed));
    let reserve = reserve();
    let history = evaluate_sharp_history(&model.basis, &assessed, reserve, &candidates).unwrap();
    assert_eq!(history.cells(), 4);
    assert_eq!(f(history.horizon()), 0.5);
    let [low_mode, high_mode] = mode_sums(&assessed).map(|x| ratio(&x));
    eprintln!(
        "four cells: exponent {:e}, growth {}, per mode {low_mode:e} {high_mode:e}, {:?}",
        f(history.exponent()),
        f(history.growth()),
        started.elapsed()
    );
    // History refusals.
    let basis = &model.basis;
    let swapped = [assessed[0], assessed[2], assessed[1], assessed[3]];
    assert!(matches!(
        evaluate_sharp_history(basis, &swapped, reserve, &candidates),
        Err(SharpRefusal::Order {
            position: 1,
            index: 2
        })
    ));
    let missing = [assessed[0], assessed[1], assessed[3]];
    assert!(matches!(
        evaluate_sharp_history(basis, &missing, reserve, &candidates),
        Err(SharpRefusal::Order {
            position: 2,
            index: 3
        })
    ));
    let empty: [SharpCellAssessment; 0] = [];
    assert!(matches!(
        evaluate_sharp_history(basis, &empty, reserve, &candidates),
        Err(SharpRefusal::Empty)
    ));
    let check = |reserve: u64, words: SharpHistoryCandidatesV1| {
        evaluate_sharp_history(basis, &assessed, reserve, &words)
    };
    let mut low = candidates;
    low.exponent = lowered(low.exponent);
    assert!(matches!(check(reserve, low), Err(SharpRefusal::Exponent)));
    let mut short = candidates;
    short.growth = lowered(short.growth);
    assert!(matches!(check(reserve, short), Err(SharpRefusal::Growth)));
    let wide = SharpHistoryCandidatesV1 {
        exponent: 1.5_f64.to_bits(),
        growth: 8.0_f64.to_bits(),
    };
    assert!(matches!(
        check(reserve, wide),
        Err(SharpRefusal::GrowthRange)
    ));
    // Boundaries of the growth row: X = 1 with G = 3 accepts; G one ulp low,
    // or X one ulp above one, refuses.
    let unit = SharpHistoryCandidatesV1 {
        exponent: 1.0_f64.to_bits(),
        growth: 3.0_f64.to_bits(),
    };
    let edge = check(reserve, unit).unwrap();
    assert_eq!(f(edge.exponent()), 1.0);
    let mut under = unit;
    under.growth = lowered(under.growth);
    assert!(matches!(check(reserve, under), Err(SharpRefusal::Growth)));
    let mut over = unit;
    over.exponent = raised(over.exponent);
    over.growth = 4.0_f64.to_bits();
    assert!(matches!(
        check(reserve, over),
        Err(SharpRefusal::GrowthRange)
    ));
    // Capacity: 256 fractional and 64 integer bits are admitted, one more
    // of either refuses.
    check(2f64.powi(-256).to_bits(), candidates).unwrap();
    assert!(matches!(
        check(2f64.powi(-257).to_bits(), candidates),
        Err(SharpRefusal::HistoryCapacity)
    ));
    let mut huge = candidates;
    huge.exponent = 2f64.powi(64).to_bits();
    assert!(matches!(
        check(reserve, huge),
        Err(SharpRefusal::HistoryCapacity)
    ));
    // A cell checked under other basis words, and a cell that leaves a gap.
    // `eps` is read by the split row only, so the cell still passes.
    let mut other = *basis;
    other.split.spent = raised(other.split.spent);
    let p = &cells[1].proposal;
    let foreign = evaluate_sharp_cell(
        &other,
        &p.words,
        &p.matrix,
        &p.factor,
        SharpRateForm::Curvature,
    )
    .unwrap();
    let mixed = [assessed[0], foreign, assessed[2], assessed[3]];
    assert!(matches!(
        evaluate_sharp_history(basis, &mixed, reserve, &candidates),
        Err(SharpRefusal::Foreign { position: 1 })
    ));
    let late = mutated(p, |w| w.start = raised(w.start));
    let (late, _) = run(model, &late);
    let gapped = [assessed[0], late.unwrap(), assessed[2], assessed[3]];
    assert!(matches!(
        evaluate_sharp_history(basis, &gapped, reserve, &candidates),
        Err(SharpRefusal::Gap { position: 1 })
    ));
    let negative = (-1e-40_f64).to_bits();
    assert!(matches!(
        check(negative, candidates),
        Err(SharpRefusal::Reserve)
    ));
}

/// The maximum is taken per cell: with the `(1, 0)` rate raised above the
/// `(1, 2)` rate on the first two cells (a larger rate word still passes the
/// rate row), the joint sum exceeds both per-mode sums, and the larger
/// per-mode sum is refused as the exponent.
#[test]
fn history_takes_the_maximal_rate_per_cell() {
    let model = &*MODEL_10;
    let cells: Vec<Searched> = (0..4).map(|c| search(model, c)).collect();
    let assessed: [SharpCellAssessment; 4] = std::array::from_fn(|c| {
        let p = &cells[c].proposal;
        if c < 2 {
            let lifted = mutated(p, |w| {
                w.modes[0].rate = (4.0 * f(w.modes[1].rate)).to_bits();
            });
            let (out, _) = run(model, &lifted);
            out.unwrap()
        } else {
            cells[c].assessment
        }
    });
    for (c, cell) in assessed.iter().enumerate() {
        let w = cell.words();
        assert_eq!(f(w.modes[0].rate) > f(w.modes[1].rate), c < 2);
    }
    let joint = joint_sum(&assessed);
    let [first, second] = mode_sums(&assessed);
    let larger = first.clone().max(second.clone());
    assert!(joint > larger);
    let reserve = reserve();
    let basis = &model.basis;
    let per_mode = words_above(&larger);
    assert!(value(per_mode.exponent) < joint);
    assert!(matches!(
        evaluate_sharp_history(basis, &assessed, reserve, &per_mode),
        Err(SharpRefusal::Exponent)
    ));
    let candidates = words_above(&joint);
    let history = evaluate_sharp_history(basis, &assessed, reserve, &candidates).unwrap();
    eprintln!(
        "switched maximum: joint {:e}, per mode {:e} {:e}",
        f(history.exponent()),
        ratio(&first),
        ratio(&second)
    );
}

/// What a full history certifies, with its per-mode diagnostics.
struct Full {
    /// The certified exponent word.
    exponent: f64,
    /// The exact joint and per-mode sums.
    joint: Q,
    modes: [Q; 2],
    /// Cells on which the `(1, 2)` rate is the larger.
    dominated: usize,
}

/// The full certificate over 8 s at one wind.
fn full_history(model: &Model, label: &str) -> Full {
    let started = Instant::now();
    let mut searched = Vec::with_capacity(CELLS);
    let mut refused = 0;
    let mut slowest = std::time::Duration::ZERO;
    for c in 0..CELLS {
        let s = search(model, c);
        refused += s.refused;
        slowest = slowest.max(s.elapsed);
        searched.push(s);
    }
    let cells: [SharpCellAssessment; CELLS] = std::array::from_fn(|c| searched[c].assessment);
    let joint = joint_sum(&cells);
    let candidates = words_above(&joint);
    let history = evaluate_sharp_history(&model.basis, &cells, reserve(), &candidates).unwrap();
    assert_eq!(f(history.horizon()), 8.0);
    let exponent = f(history.exponent());
    let growth = f(history.growth());
    let sums = mode_sums(&cells);
    let dominated = cells
        .iter()
        .filter(|c| f(c.words().modes[1].rate) >= f(c.words().modes[0].rate))
        .count();
    let bits = cells
        .iter()
        .map(|c| c.statistics().maximum_intermediate_bits)
        .max()
        .unwrap();
    let factor = exp_upper(&value(history.exponent()));
    eprintln!(
        "{label}: joint exponent {exponent:.6e}, exp upper {:.6}, growth word {growth:.6}, margin to 1.05 {:.6}",
        ratio(&factor),
        1.05 - growth
    );
    for position in 0..2 {
        eprintln!(
            "{label} mode {:?} (diagnostic): exponent {:.6e}",
            navier::free_surface::response::WAVES[SHARP_MODES[position]],
            ratio(&sums[position]),
        );
    }
    eprintln!(
        "{label}: (1, 2) rate the larger on {dominated} of 64 cells, {refused} refused grid words, slowest accepting call {slowest:?}, max bits {bits}, total {:?}",
        started.elapsed()
    );
    assert!(growth <= 1.05);
    Full {
        exponent,
        joint,
        modes: sums,
        dominated,
    }
}

#[test]
#[ignore = "64 cells per wind; run in release"]
fn full_history_at_ten_and_five_meters_per_second() {
    let ten = full_history(&MODEL_10, "10 m/s");
    // The foreman's floating projections of the Lean rows (paired norm,
    // element constant 1/6, Lean surface constant). The (1, 2) rate is the
    // larger on every cell, so the joint sum is its sum.
    let modes = ten.modes.each_ref().map(ratio);
    assert!((modes[0] - 0.03545).abs() < 2e-4 && (modes[1] - 0.03685).abs() < 2e-4);
    assert_eq!(ten.dominated, CELLS);
    assert_eq!(ten.joint, ten.modes[1]);
    let five = full_history(&MODEL_5, "5 m/s");
    assert!(five.exponent < ten.exponent);
    assert!(five.modes[0] < ten.modes[0] && five.modes[1] < ten.modes[1]);
    assert!(five.joint >= five.modes[0] && five.joint >= five.modes[1]);
}
