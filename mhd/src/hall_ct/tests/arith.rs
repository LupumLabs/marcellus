use num_bigint::{BigInt, BigUint};

use super::*;
use crate::{
    binary64::{nearest, units},
    hall_ct::{
        HallCtStage,
        arith::{ScaledPairErr, ScaledVal},
        operator::ResistiveScale,
    },
};

/// Exponent of one unit in the reference integers.
const UNIT: i32 = -8_000;

fn exact(v: ScaledVal) -> BigInt {
    // `units` counts multiples of 2^-1074.
    units(v.m) << usize::try_from(v.e - UNIT).unwrap()
}

fn exact_sum(values: &[ScaledVal]) -> BigInt {
    values.iter().map(|&v| exact(v)).sum()
}

/// Check that the sum rounds like the exact integer and that its error bound holds.
fn check_sum(values: &[ScaledVal]) -> f64 {
    let sum = ScaledPairErr::sum_exact_vals(values, ScaledVal::ZERO);
    let reference = exact_sum(values);
    let gap = &reference - exact(sum.hi) - exact(sum.lo);
    assert!(gap.magnitude() <= exact(sum.err).magnitude(), "{values:?}");
    // The sign of `lo` is the sign of everything below `hi`.
    assert_eq!(
        (&reference - exact(sum.hi)).sign(),
        exact(sum.lo).sign(),
        "{values:?}"
    );
    let rounded = sum.to_f64_checked(HallCtStage::Solver).unwrap();
    let one = BigUint::from(1_u8);
    let expected = nearest(reference, &one, i64::from(UNIT) - 1074);
    assert_eq!(rounded, expected, "{values:?}");
    rounded
}

#[test]
fn exact_sum_keeps_the_sign_of_a_tail_that_decides_a_midpoint() {
    let v = ScaledVal::normalize;
    let next = 1.0_f64.next_up();
    // Cancellation leaves a midpoint above 1. Terms in the next band cannot decide it alone.
    let tie = [v(1.0, 1000), v(-1.0, 1000), v(1.0, 0), v(1.0, -53)];
    for (tail, expected) in [
        ([v(-1.0, -900), v(1.0, -1000)], 1.0),
        ([v(1.0, -900), v(-1.0, -1000)], next),
    ] {
        assert_eq!(check_sum(&[tie.as_slice(), &tail].concat()), expected);
    }
    // The first band lies just below a midpoint, where an odd word is nearest. The next band
    // lifts the sum onto the midpoint or past it.
    let odd = [v(next, 0), v(1.0, -53), v(-next, -1981), v(1.0, -1981)];
    for lift in [-2033, -1993] {
        let sum = check_sum(&[odd.as_slice(), &[v(1.0, lift)]].concat());
        assert_eq!(sum, next.next_up());
    }
    // The deciding bit lies in the first band but more than 1992 bits below the sum.
    for sign in [-1.0, 1.0] {
        let low = [
            v(sign * next, -1990),
            v(-sign, -1990),
            v(1.0, -1991),
            v(-1.0, -1991),
        ];
        let head = [v(1.0, 2), v(-1.5, 1), v(1.0, -53)];
        let expected = if sign > 0.0 { next } else { 1.0 };
        assert_eq!(check_sum(&[head.as_slice(), &low].concat()), expected);
    }
}

#[test]
fn terms_below_the_band_decide_a_subnormal_midpoint() {
    let v = ScaledVal::normalize;
    // 2^-1075 is halfway between zero and the smallest subnormal.
    for (low, expected) in [(-1.5, 0.0), (-0.75, f64::from_bits(1))] {
        for sign in [1.0, -1.0] {
            let low = v(sign * low, -3_068);
            let sum = check_sum(&[v(sign, -1_075), v(sign, -3_067), low, low]);
            assert_eq!(sum, sign * expected);
        }
    }
}

// A uniform vertical field has no curl, so its size must not change the step.
#[test]
fn step_does_not_depend_on_a_uniform_external_field() {
    let m = bm([1, 2, 2], [1.0; 3], 0.0, 0.0);
    let y0 = f64::from_bits(0xbd65_cc8b_a813_f96d);
    let dt = f64::from_bits(0x3ff7_7d7c_3661_fc0c);
    for (ez, b0) in [(1.0, p2(-1000)), (p2(1023), 0.0), (p2(1023), p2(-1000))] {
        let e = [[0.0, y0, ez], [0.0, y0, ez], [0.0, 1.0, ez], [0.0, 1.0, ez]];
        let limits = lim(8, p2(-53), 1e-9);
        let (state, _) = run(&m, vec![[b0, 0.0, 0.0]; 4], dt, Some(&e), limits).unwrap();
        assert_eq!(state.flux()[0][0].to_bits(), 0x3ff7_7d7c_3662_0c0c);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(500))]
    #[test]
    fn exact_sum_rounds_like_an_integer_sum(
        cancelled in prop::collection::vec((1.0..2.0_f64, -4_000..1_000_i32), 0..4),
        head in prop::sample::select(vec![1.0, -1.0, 1.0_f64.next_up(), 1.5, -2.0_f64.next_down()]),
        head_e in prop::sample::select(vec![0, -1_075, -1_070, -1_040, -1_022]),
        half in prop::sample::select(vec![0.0, 1.0, -1.0]),
        tail in prop::collection::vec((1.0..2.0_f64, any::<bool>(), -6_000..-54_i32), 0..4),
        near in prop::collection::vec((any::<bool>(), -2_060..-1_980_i32), 0..4),
        lone in prop::collection::vec((any::<bool>(), -2_000..-1_988_i32), 0..5),
        seed in any::<prop::sample::Index>(),
    ) {
        let v = ScaledVal::normalize;
        let mut values = vec![v(head, head_e), v(half, head_e - 53)];
        for (m, e) in cancelled {
            values.extend([v(m, e), v(-m, e)]);
        }
        let sign = |negative| if negative { -1.0 } else { 1.0 };
        values.extend(tail.into_iter().map(|(m, neg, e)| v(sign(neg) * m, head_e + e)));
        values.extend(lone.into_iter().map(|(neg, e)| v(sign(neg), head_e + e)));
        // Leave single bits on both sides of the band edge.
        for (neg, e) in near {
            let e = head_e + e;
            values.extend([v(sign(neg) * 1.0_f64.next_up(), e), v(-sign(neg), e)]);
        }
        let start = seed.index(values.len());
        values.rotate_left(start);
        check_sum(&values);
    }

    // More lengths than cache entries, so entries are reused and replaced.
    #[test]
    fn cached_resistive_quotients_match_fresh_ones(
        eta in prop::sample::select(vec![0.01, 0.5, 3.0]),
        dt in prop::sample::select(vec![0.05, 0.25, 0.7]),
        terms in prop::collection::vec((-1.0..1.0_f64, 1..10_u64, -2..2_i32), 1..40),
    ) {
        let m = bm([2, 2, 2], [0.3, 0.7, 1.1], 0.0, eta);
        let mut shared = ResistiveScale::new(&m, dt);
        for (value, odd, shift) in terms {
            let term = [(ScaledPairErr::from_f64(value), u128::from(2 * odd + 1), shift, 0, None)];
            prop_assert_eq!(
                shared.combine_terms(&term),
                ResistiveScale::new(&m, dt).combine_terms(&term)
            );
        }
    }

    #[test]
    fn fast_u256_sum_matches_banded_sum_and_bigint_at_span_boundaries(
        terms in prop::collection::vec((1.0..2.0_f64, any::<bool>(), -193..=0_i32), 1..20),
        base_e in prop::sample::select(vec![-2000, -1074, 0, 500]),
    ) {
        use crate::hall_ct::arith::run_banded_sum;

        let vals: Vec<ScaledVal> = terms
            .into_iter()
            .map(|(m, neg, de)| ScaledVal::normalize(if neg { -m } else { m }, base_e + de))
            .collect();
        let fast = ScaledPairErr::sum_exact_vals(&vals, ScaledVal::ZERO);
        let peak_e = vals.iter().map(|v| v.e).max().unwrap();
        let banded = run_banded_sum(peak_e, ScaledVal::ZERO, &mut || Ok(()), |band| {
            for &v in &vals {
                band.add_scaled(v);
            }
        })
        .unwrap();
        prop_assert_eq!(fast.hi.m.to_bits(), banded.hi.m.to_bits());
        prop_assert_eq!(fast.hi.e, banded.hi.e);
        prop_assert_eq!(fast.lo.m.to_bits(), banded.lo.m.to_bits());
        prop_assert_eq!(fast.lo.e, banded.lo.e);
        prop_assert_eq!(fast.err.m.to_bits(), banded.err.m.to_bits());
        prop_assert_eq!(fast.err.e, banded.err.e);
        check_sum(&vals);
    }

    #[test]
    fn stack_exact_sum_div_and_exact_terms_match_bigint(
        words in prop::collection::vec((1.0..2.0_f64, any::<bool>(), -1074..=500_i32), 0..16),
        divisor in 1_u64..1000,
    ) {
        use crate::hall_ct::arith::StackExactSum;

        let mut acc = StackExactSum::new();
        let mut exact_u = BigInt::ZERO;
        for (m, neg, exp) in words {
            let val = (if neg { -m } else { m }) * 2.0_f64.powi(exp);
            if val.is_finite() {
                acc.add(val);
                exact_u += units(val);
            }
        }
        let got = acc.div_u64_to_f64(divisor, HallCtStage::Operator).unwrap();
        let expected = nearest(exact_u.clone(), &BigUint::from(divisor), -1074);
        // `wide_to_f64_range` canonicalizes nearest-even underflow to +0.0, whereas `binary64::nearest`
        // preserves the sign of underflowing negative sums.
        if expected == 0.0 {
            prop_assert_eq!(got.to_bits(), 0.0_f64.to_bits());
        } else {
            prop_assert_eq!(got.to_bits(), expected.to_bits());
        }

        let (terms, n) = acc.exact_terms();
        let reconstructed: BigInt = terms[..n]
            .iter()
            .map(|&sv| units(sv.m) << usize::try_from(sv.e + 1074).unwrap())
            .sum();
        prop_assert_eq!(reconstructed, exact_u << 1074);
    }
}

#[test]
fn fast_u256_boundaries_and_negative_underflow_match_reference() {
    use crate::hall_ct::arith::{StackExactSum, run_banded_sum};

    let v = ScaledVal::normalize;
    // Negative underflow: (-2^-1074) / 2 rounds to canonical +0.0 in StackExactSum::div_u64_to_f64.
    let mut neg_under = StackExactSum::new();
    neg_under.add(1.5 * 2.0_f64.powi(-1022));
    neg_under.add(-(1.5_f64.next_up()) * 2.0_f64.powi(-1022));
    assert_eq!(
        neg_under
            .div_u64_to_f64(2, HallCtStage::Operator)
            .unwrap()
            .to_bits(),
        0.0_f64.to_bits()
    );

    // Carry that extends the active upper limb bound: 8192.0 sits at bit 63 of limb 16,
    // so 8192.0 + 8192.0 carries into limb 17.
    let mut carry_hi = StackExactSum::new();
    carry_hi.add(8192.0);
    carry_hi.add(8192.0);
    assert_eq!(
        carry_hi
            .div_u64_to_f64(2, HallCtStage::Operator)
            .unwrap()
            .to_bits(),
        8192.0_f64.to_bits()
    );

    // Deterministic cases covering count = 64 vs 65, exact spans 192 vs 193, and cross-limb carries.
    let all_ones = f64::from_bits(0x3fff_ffff_ffff_ffff); // 2 - 2^-52 (53 one-bits)
    let span_192 = vec![
        v(all_ones, 0),
        v(all_ones, -64),
        v(all_ones, -128),
        v(all_ones, -192),
    ];
    let span_193 = vec![
        v(all_ones, 0),
        v(all_ones, -64),
        v(all_ones, -128),
        v(all_ones, -193),
    ];
    let count_64: Vec<ScaledVal> = (0..64)
        .map(|i| v(if i % 3 == 0 { -all_ones } else { all_ones }, -(i * 3)))
        .collect();
    let mut count_65 = count_64.clone();
    count_65.push(v(all_ones, -192));

    for case in [span_192, span_193, count_64, count_65] {
        let fast = ScaledPairErr::sum_exact_vals(&case, ScaledVal::ZERO);
        let peak_e = case.iter().map(|x| x.e).max().unwrap();
        let banded = run_banded_sum(peak_e, ScaledVal::ZERO, &mut || Ok(()), |band| {
            for &x in &case {
                band.add_scaled(x);
            }
        })
        .unwrap();
        assert_eq!(fast.hi.m.to_bits(), banded.hi.m.to_bits());
        assert_eq!(fast.hi.e, banded.hi.e);
        assert_eq!(fast.lo.m.to_bits(), banded.lo.m.to_bits());
        assert_eq!(fast.lo.e, banded.lo.e);
        assert_eq!(fast.err.m.to_bits(), banded.err.m.to_bits());
        assert_eq!(fast.err.e, banded.err.e);
        check_sum(&case);
    }
}
