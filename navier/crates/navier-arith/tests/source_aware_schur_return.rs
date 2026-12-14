//!/450 regressions for the operands of `Meaning.SchurReturn`.

use navier_arith::hom_poly::{HomStatus, check_u512_product_lt_shifted};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use proptest::prelude::*;

type Word = [u64; 4];

const fn word(value: u64) -> Word {
    [value, 0, 0, 0]
}

fn energy(moment: Word, shift: u32, response: Word, margin: Word) -> HomStatus {
    check_u512_product_lt_shifted(moment, moment, shift, response, margin, 0, false)
}

fn remainder(dual: Word, response: Word, allowance: Word, grid: Word) -> HomStatus {
    check_u512_product_lt_shifted(dual, response, 0, allowance, grid, 0, true)
}

#[test]
fn cyclic_source_clears_a_defect_that_the_global_tail_bound_misses() {
    // Common exact grid for the strong, mixed and finite caps T8.
    const GRID: u64 = 3_000_000_000_000;
    let scaled = |num: u64, den: u64| {
        assert_eq!(GRID % den, 0);
        (GRID / den) * num
    };
    let moment = scaled(348_189_443, 1_500_000_000);
    let source = scaled(243_353_489, 500_000_000);
    let dual = scaled(87_318_199, 500_000_000);
    let response = scaled(118, 125);
    let finite = scaled(54_072, 100_000_000_000);
    let allowance = scaled(33, 200) - finite;

    assert_eq!(moment * 18, scaled(21_317_721, 250_000_000) * 49);
    assert_eq!(
        energy(word(moment), 3, word(response), word(response - source)),
        HomStatus::Ok
    );
    assert_eq!(
        remainder(word(dual), word(response), word(allowance), word(GRID)),
        HomStatus::Ok
    );
    // Compare against the same target using (100/49) * source, without rounding.
    assert_eq!(
        remainder(
            word(dual),
            word(100 * source),
            word(allowance),
            word(49 * GRID)
        ),
        HomStatus::BracketFailed
    );
}

#[test]
fn energy_allows_equality_but_the_return_requires_strict_slack() {
    let b = word(4);
    assert_eq!(energy(word(1), 3, b, word(2)), HomStatus::Ok);
    assert_eq!(energy(word(1), 3, b, word(1)), HomStatus::BracketFailed);
    assert_eq!(
        remainder(word(3), b, word(1), word(12)),
        HomStatus::BracketFailed
    );
    assert_eq!(remainder(word(3), b, word(1), word(13)), HomStatus::Ok);
    assert_eq!(
        remainder(word(0), b, word(1), word(0)),
        HomStatus::BracketFailed
    );
}

fn integer(limbs: Word) -> BigUint {
    BigUint::from_bytes_le(&limbs.map(u64::to_le_bytes).concat())
}

proptest! {
    #[test]
    fn full_width_products_match_unbounded_arithmetic(
        a in any::<Word>(), b in any::<Word>(), s in any::<Word>(),
        dual in any::<Word>(), gap in any::<Word>(), grid in any::<Word>(),
        shift in prop_oneof![0_u32..=4, 5_u32..=512],
    ) {
        prop_assert_eq!(
            energy(a, shift, b, s) == HomStatus::Ok,
            (integer(a).pow(2) << shift) <= integer(b) * integer(s)
        );
        prop_assert_eq!(
            remainder(dual, b, gap, grid) == HomStatus::Ok,
            integer(dual) * integer(b) < integer(gap) * integer(grid)
        );
    }
}

// H = I + βK for a skew tridiagonal chain. Its symmetric part is I at every length.
fn port_moments(length: usize, beta: i32, count: usize) -> Vec<BigInt> {
    let mut state = vec![BigInt::ZERO; length];
    state[0] = 1.into();
    let mut moments = Vec::with_capacity(count);
    for _ in 0..count {
        moments.push(&state[0] * 4);
        let mut next = state.clone();
        for i in 1..length {
            next[i - 1] += beta * &state[i];
            next[i] -= beta * &state[i - 1];
        }
        state = next;
    }
    moments
}

fn stationary_return(length: usize, beta: i32) -> BigRational {
    // Eliminate from the far end. The port is 2e₁.
    let mut green = BigRational::ZERO;
    for _ in 0..length {
        green = (green * BigInt::from(beta).pow(2) + BigInt::from(1)).recip();
    }
    green * BigInt::from(4)
}

#[test]
fn forty_matching_passive_moments_hide_a_large_stationary_error() {
    let short = port_moments(20, 1000, 41);
    let long = port_moments(21, 1000, 41);
    assert_eq!(short[..40], long[..40]);
    assert_ne!(short[40], long[40]);
    let error = stationary_return(21, 1000) - stationary_return(20, 1000);
    assert!(error > BigRational::new(9.into(), 25.into()));
}

#[test]
fn shear_radius_charges_amplification_and_distinguishes_full_width() {
    // Gain and tolerance share a grid of ten. The centered radius is 1/(2n).
    let check =
        |n, gain| check_u512_product_lt_shifted(word(gain), word(1), 0, word(n), word(1), 1, false);
    assert_eq!(check(4, 10), HomStatus::BracketFailed);
    assert_eq!(check(5, 10), HomStatus::Ok);
    assert_eq!(check(5, 20), HomStatus::BracketFailed);
    assert_eq!(check(10, 20), HomStatus::Ok);
}

#[test]
fn outward_reciprocals_fit_the_discrete_shear_enclosure() {
    // For n <= 100, n³ Q² < 2^100. Start with the entire positive
    // continuation range [0, 1/d_{L+1}] and round both ends outwards.
    const Q: u128 = 1 << 40;
    for n in 1_u128..=100 {
        let cutoff = 12 * n + 32;
        let a = |site: u128| 2 * (n * n + site * site);
        let b = n.pow(3);
        let mut lo = 0;
        let mut hi = (b * Q).div_ceil(a(cutoff + 1));
        for site in (1..=cutoff).rev() {
            let den = |endpoint| a(site) * Q + b * endpoint;
            (lo, hi) = (b * Q * Q / den(hi), (b * Q * Q).div_ceil(den(lo)));
        }
        assert!(lo <= hi);
        assert!(n * Q <= Q + n * lo, "lower, n={n}");
        assert!(n * (Q + n * hi) <= (n * n + 1) * Q, "upper, n={n}");
    }
}
