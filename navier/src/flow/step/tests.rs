use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::{array::uniform4, prelude::*};

use super::*;

/// The growth of a mode of rate `(re + i im) / dt` over one step.
fn growth(re: f64, im: f64) -> f64 {
    // 1 + z (1 + z / 2 (1 + z / 3)), the stability polynomial of any
    // three-stage scheme of order three.
    let (mut a, mut b) = (1.0, 0.0);
    for k in [3.0, 2.0, 1.0] {
        (a, b) = (1.0 + (re * a - im * b) / k, (re * b + im * a) / k);
    }
    a.hypot(b)
}

/// The largest growth on the half ellipse that the step limit assumes. Its
/// boundary is enough: there the modulus of a polynomial is largest.
fn worst() -> f64 {
    const POINTS: u32 = 20_000;
    let reach = IMAGINARY_REACH_SQUARED.sqrt();
    (0..=POINTS)
        .flat_map(|i| {
            let along = f64::from(i) / f64::from(POINTS);
            let (sin, cos) = (std::f64::consts::FRAC_PI_2 * along).sin_cos();
            let arc = growth(-REAL_REACH * cos, reach * sin);
            // The straight side: undamped waves.
            [arc, growth(0.0, reach * along)]
        })
        .fold(0.0, f64::max)
}

#[test]
fn stability_region_holds_the_half_ellipse_and_little_more() {
    assert_eq!(REAL_REACH, 2.5127_f64.next_down());
    assert_eq!(IMAGINARY_REACH_SQUARED, 3.0);
    let above = worst() - 1.0;
    assert!(above <= 4.0 * f64::EPSILON, "{above:e}");
    // Both ends of it are as far out as they can be.
    assert!(growth(-1.0001 * REAL_REACH, 0.0) > 1.0);
    assert!(growth(0.0, 1.0001 * IMAGINARY_REACH_SQUARED.sqrt()) > 1.0);
}

/// The gain in energy, over one step, of a wave that a uniform stream carries across
/// `[a, b, c]` radians per step at the three stages.
fn gain([a, b, c]: [f64; 3]) -> f64 {
    // `z + shift i z`, a stage without damping.
    let stage = |(re, im): (f64, f64), shift: f64| (re - shift * im, im + shift * re);
    let (re, im) = stage((1.0, 0.0), a);
    let (re, im) = stage((re, im), b);
    let (re, im) = stage((0.75 + 0.25 * re, 0.25 * im), c);
    (1.0 / 3.0 + 2.0 / 3.0 * re).hypot(2.0 / 3.0 * im).powi(2) - 1.0
}

#[test]
fn the_shift_that_a_step_admits_adds_little_to_a_wave() {
    let steps = || (-50..=50).map(|i| f64::from(i) / 50.0);
    let reach = 0.7 * IMAGINARY_REACH_SQUARED.sqrt();
    let [end, middle] = SHIFTS;
    let from_rest = steps()
        .flat_map(|i| steps().map(move |j| gain([0.0, i * end, j * middle])))
        .fold(0.0, f64::max);
    assert!((0.20..0.21).contains(&from_rest), "{from_rest}");
    let even = steps()
        .flat_map(|w| steps().map(move |i| gain([0.0, i * end, i * middle].map(|d| w * reach + d))))
        .fold(0.0, f64::max);
    assert!((0.09..0.091).contains(&even), "{even}");
    // A steady stream adds nothing.
    assert!(steps().all(|w| gain([w / 0.7 * reach; 3]) < 1e-15));
}

#[test]
fn the_first_stage_overwrites_stale_scratch() {
    let mut row = [f64::NAN, f64::INFINITY];
    Stage::First.update(0.5, &mut row, &[2.0, 3.0, 4.0], &[-2.0, 8.0]);
    assert_eq!(row, [1.0, 7.0]);
}

#[test]
fn rk3_rounds_the_kick_before_adding_it_to_the_base() {
    // The unrounded product is 1 - eps². A fused update would leave -eps².
    let eps = f64::EPSILON;
    let mut row = [f64::NAN, f64::NAN];
    Stage::First.update(1.0 - eps, &mut row, &[-1.0, -0.0], &[1.0 + eps, -0.0]);
    assert_eq!(row.map(f64::to_bits), [0, (-0.0_f64).to_bits()]);
}

#[test]
fn rk3_shares_round_ties_to_even_and_two_thirds_down() {
    let mut row = [f64::from_bits(2), f64::from_bits(6)];
    Stage::Second.update(1.0, &mut row, &[0.0; 2], &[0.0; 2]);
    assert_eq!(row.map(f64::to_bits), [0, 2]);

    let mut row = [1.0_f64, -1.0];
    Stage::Third.update(1.0, &mut row, &[0.0; 2], &[0.0; 2]);
    assert_eq!(row[0].to_bits(), 0x3fe5_5555_5555_5555);
    assert_eq!(row[1], -row[0]);
}

fn exact(x: f64) -> BigRational {
    BigRational::from_float(x).expect("a finite lane uses finite operands")
}

fn abs(x: BigRational) -> BigRational {
    let neg = -&x;
    x.max(neg)
}

// Absolute rounding bounds in BinaryAdvance.lean, including subnormal results.
fn cost(x: &BigRational) -> BigRational {
    let x = abs(x.clone());
    let half_min = BigRational::new(1.into(), BigInt::from(1) << 1075);
    let relative = &x / (BigInt::from(1) << 53);
    x.min(half_min.max(relative))
}

fn add_cost(x: f64, y: f64) -> BigRational {
    let (x, y) = (exact(x), exact(y));
    cost(&(&x + &y)).min(abs(x)).min(abs(y))
}

// Compare the stored inputs with one real Shu-Osher update. Only the last
// addition can still overflow after the increment has been formed.
fn stage_estimate(
    stage: Stage,
    base: f64,
    current: f64,
    dt: f64,
    rate: f64,
) -> Option<(BigRational, BigRational)> {
    let blend = match stage {
        Stage::First => None,
        Stage::Second => Some((BigRational::new(1.into(), 4.into()), 0.25)),
        Stage::Third => Some((BigRational::new(2.into(), 3.into()), 2.0 / 3.0)),
    };
    let kick = dt * rate;
    let increment = blend
        .as_ref()
        .map_or(kick, |(_, s)| s * ((current - base) + kick));
    let step = BigRational::from_float(increment)?;
    let limit = (BigInt::from(1) << 1024) - (BigInt::from(1) << 970);
    if abs(exact(base) + step) >= BigRational::from_integer(limit) {
        return None;
    }

    let product = exact(dt) * exact(rate);
    Some(if let Some((share, stored)) = blend {
        let delta = current - base;
        let change = delta + kick;
        let drift = exact(current) - exact(base);
        let inner = add_cost(delta, kick) + cost(&drift) + cost(&product);
        let bound = add_cost(base, increment)
            + cost(&(exact(stored) * exact(change)))
            + (&share - exact(stored)) * abs(exact(change))
            + &share * inner;
        (exact(base) + share * (drift + product), bound)
    } else {
        let bound = add_cost(base, kick) + cost(&product);
        (exact(base) + product, bound)
    })
}

mod projection;
mod stencil;

#[test]
fn rk3_first_stage_overflows_at_the_even_midpoint() {
    let half = 2.0_f64.powi(970);
    let rates = [half.next_down(), half, -half.next_down(), -half];
    let base = [f64::MAX, f64::MAX, f64::MIN, f64::MIN];
    let mut row = [f64::NAN; 4];
    Stage::First.update(1.0, &mut row, &base, &rates);
    assert_eq!(row, [f64::MAX, f64::INFINITY, f64::MIN, f64::NEG_INFINITY]);
}

proptest! {
    #[test]
    fn rk3_slab_boundaries_preserve_each_scalar_word(
        cells in prop::collection::vec(uniform4((0..=f64::MAX.to_bits(), any::<bool>())), 0..40),
        cut in 0_usize..41,
        dt in 0..=f64::MAX.to_bits(),
    ) {
        let column = |k: usize| cells.iter().map(|row| {
            let (bits, negative) = row[k];
            f64::from_bits(bits | (u64::from(negative) << 63))
        }).collect::<Vec<_>>();
        let dt = f64::from_bits(dt);
        let cut = cut.min(cells.len());
        let mut whole = vec![f64::NAN; cells.len()];
        let mut split = vec![f64::INFINITY; cells.len()];
        let base = column(0);
        for (j, stage) in Stage::ORDER.into_iter().enumerate() {
            let rate = column(j + 1);
            stage.update(dt, &mut whole, &base, &rate);
            let (left, right) = split.split_at_mut(cut);
            stage.update(dt, right, &base[cut..], &rate[cut..]);
            // A worker receives the entire committed suffix but only its own rates.
            stage.update(dt, left, &base, &rate[..cut]);
            for (&x, &y) in whole.iter().zip(&split) {
                if x.is_nan() {
                    prop_assert!(y.is_nan());
                } else {
                    prop_assert_eq!(x.to_bits(), y.to_bits());
                }
            }
        }
    }

    #[test]
    fn rk3_finite_lanes_respect_the_stage_rounding_bound(
        words in uniform4((0..=f64::MAX.to_bits(), any::<bool>())),
    ) {
        let [base, current, dt, rate] =
            words.map(|(bits, sign)| f64::from_bits(bits | (u64::from(sign) << 63)));
        for stage in Stage::ORDER {
            let mut row = [current];
            stage.update(dt, &mut row, &[base], &[rate]);
            let estimate = stage_estimate(stage, base, current, dt, rate);
            prop_assert_eq!(row[0].is_finite(), estimate.is_some());
            let Some((target, allowance)) = estimate else { continue };
            prop_assert!(abs(exact(row[0]) - target) <= allowance);
        }
    }

    /// A span of 12 makes each stage increment integral even at the last share.
    #[test]
    fn rk3_ledger_leaves_exactly_the_quadratic_time_defect(
        inputs in proptest::collection::vec(any::<[i8; 4]>(), 0..32)
    ) {
        let column = |k: usize| inputs.iter().map(|r| f64::from(r[k])).collect::<Vec<_>>();
        let mut base = column(0);
        // A worker's committed slice can extend past the end of its own row.
        base.push(f64::NAN);
        let rates = [column(1), column(2), column(3)];
        let mut row = vec![f64::NAN; inputs.len()];
        let mut charge = vec![0.0; inputs.len()];
        for (j, stage) in Stage::ORDER.into_iter().enumerate() {
            let sampled = if j == 0 { &base } else { &row };
            for (i, power) in charge.iter_mut().enumerate() {
                *power += f64::from(stage.weight()) * sampled[i] * rates[j][i];
            }
            stage.update(12.0, &mut row, &base, &rates[j]);
        }
        for (i, input) in inputs.iter().enumerate() {
            let [x, a, b, c] = input.map(f64::from);
            prop_assert_eq!(row[i] - x, 2.0 * (a + b + 4.0 * c));
            let power = 12.0 * charge[i] / f64::from(Stage::DIVISOR);
            let defect = 2.0 * (3.0 * (a - b).powi(2) +
                2.0 * (2.0*c - a - b) * (4.0*c + a + b));
            prop_assert_eq!(0.5 * (row[i].powi(2) - x.powi(2)) - power, defect);
        }
    }

    /// Whole numbers of up to 95 bits add up without error in an `i128`.
    #[test]
    fn a_sum_keeps_what_is_left_when_the_rest_cancels(
        terms in uniform4((-(1_i64 << 53)..1 << 53, 0_u32..42)),
        small in -1000_i64..1000,
        turn in 0_usize..7,
    ) {
        let [a, b, c, d] = terms.map(|(digits, power)| i128::from(digits) << power);
        let mut all = [a, b, c, -a, -b, d, i128::from(small)];
        all.rotate_left(turn);
        let exact = all.iter().sum::<i128>() as f64;
        let found = ledger_sum(all.map(|term| term as f64));
        prop_assert_eq!(found.to_bits(), exact.to_bits());
        prop_assert_eq!(ledger_sum([a, -d, -a, d].map(|term| term as f64)), 0.0);
    }
}

#[test]
fn a_sum_shows_a_term_that_is_not_finite() {
    for bad in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        assert!(!ledger_sum([1.0, bad, 1.0]).is_finite());
        assert!(!ledger_sum([bad, -bad, 1.0]).is_finite());
    }
    assert!(!ledger_sum([f64::MAX, f64::MAX]).is_finite());
    assert_eq!(ledger_sum([f64::MAX, f64::MAX, -f64::MAX]), f64::MAX);
}
