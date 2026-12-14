use super::*;
use crate::{
    certs::hall::primitive::{Band, ReciprocalProfile, push_whole},
    hall_ct::{CancelToken, HallCtGridLimits, HallCtSpec},
};
use num_bigint::BigUint;
use proptest::prelude::*;

proptest! {
    #[test]
    fn all_positive_binary64_ranges_match_unbounded_division(
        bits in 1_u64..=f64::MAX.to_bits(), scale in 1_u64..=u64::MAX
    ) {
        let x = number(f64::from_bits(bits)).unwrap();
        let top = BigUint::from(scale) << (-x.exponent).max(0) as usize;
        let bottom = BigUint::from(x.coefficient as u128) << x.exponent.max(0) as usize;
        let top = top << 32_usize;
        let lo = &top / &bottom;
        let hi = (&top + &bottom - 1_u32) / &bottom;
        let proposal = live_range(x, scale);
        if hi > BigUint::from(u128::from(u64::MAX) * rounding::Q) {
            prop_assert_eq!(proposal, None);
        } else {
            let b = proposal.unwrap();
            prop_assert_eq!(BigUint::from(b.lower), lo);
            prop_assert_eq!(BigUint::from(b.upper), hi);
        }
    }
}

#[test]
fn cancellation_during_a_chain_keeps_the_charge_and_preempts_the_next_error() {
    // On this odd chain site zero is visited after 1024 valid coefficients.
    const N: usize = 2049;
    let mut spec = HallCtSpec {
        extents: [N, 1, 1],
        spacing: [1.0; 3],
        hall_coefficient: vec![1.0; N],
        resistivity: 0.0,
    };
    spec.hall_coefficient[0] = 0.0;
    let model = spec.build(HallCtGridLimits { max_sites: N }).unwrap();
    let profile = ReciprocalProfile::new(1, &[Band { lower: 1, upper: 1 }]).unwrap();
    let sampling = profile.on_grid(N, 1, 0).unwrap();
    let cancel = CancelToken::new();
    let mut budget = HallCtBudget::with_cancellation(N as u64, cancel.clone());
    let result = compare_layers(&model, sampling, 0, &mut budget, |b| {
        b.check_cancellation()?;
        // Signal just after a successful poll, without relying on thread timing.
        cancel.cancel();
        Ok(())
    });
    assert!(matches!(
        result,
        Err(MaterialError::Solver(HallCtError::Cancelled))
    ));
    assert_eq!(budget.spent(), N as u64);
    assert_eq!(budget.remaining(), 0);
}

// Unwrapped tick integration and signed Euclidean division, independent
// of both the periodic primitive and the unsigned prefix representation.
fn oracle(
    line: &[u16],
    bins: &[Band],
    periods: usize,
    phase: usize,
    scale: u64,
    start: usize,
) -> Drift {
    let n = line.len();
    let len = 2 * periods * bins.len();
    let mut node = start;
    let mut lo = 0_i128;
    let mut hi = 0_i128;
    let mut peak = 0;
    let mut whole = Drift::default();
    let q = 1_i128 << 32;
    loop {
        let left = node * periods * bins.len() + phase;
        let mut low = 0;
        let mut high = 0;
        for tick in left..left + len {
            let bin = bins[tick / n % bins.len()];
            low += u128::from(bin.lower);
            high += u128::from(bin.upper);
        }
        let k = u128::from(line[(node + 1) % n]);
        let s = u128::from(scale);
        let d = len as u128;
        lo += ((s << 32) / k) as i128 - (high << 32).div_ceil(d) as i128;
        hi += (s << 32).div_ceil(k) as i128 - ((low << 32) / d) as i128;
        let lower = lo.div_euclid(q);
        let upper = -(-hi).div_euclid(q);
        peak = peak.max(lower.unsigned_abs()).max(upper.unsigned_abs());
        whole = push_whole(
            whole,
            Band {
                lower: (s / k) as u64,
                upper: s.div_ceil(k) as u64,
            },
            Band {
                lower: (low / d) as u64,
                upper: high.div_ceil(d) as u64,
            },
        );
        assert!(whole.lower <= lower && upper <= whole.upper && peak <= whole.peak);
        node += 2;
        if node % n == start {
            return Drift { lower, upper, peak };
        }
    }
}

proptest! {
    #[test]
    fn both_chains_match_unwrapped_signed_prefixes(
        line in prop::collection::vec(1_u16..=u16::MAX, 3..36),
        heights in prop::collection::vec((1..=u64::MAX, 1..=u64::MAX), 1..7),
        scale in 1..=u64::MAX, periods in 1_usize..17, origin in any::<usize>()
    ) {
        let n = line.len();
        let bins: Vec<_> = heights.into_iter()
            .map(|(a, b)| Band { lower: a.min(b), upper: a.max(b) }).collect();
        let phase = origin % (n * bins.len());
        let profile = ReciprocalProfile::new(scale, &bins).unwrap();
        let sampling = profile.on_grid(n, periods as u32, phase as u64).unwrap();
        let model = HallCtSpec {
            extents: [n, 1, 1],
            spacing: [1.0; 3],
            hall_coefficient: line.iter().copied().map(f64::from).collect(),
            resistivity: 0.0,
        }.build(HallCtGridLimits { max_sites: n }).unwrap();
        let mut b = HallCtBudget::new(n as u64);
        let report = check_material(&model, true, sampling, u128::MAX, &mut b).unwrap();
        let expected = |start| oracle(&line, &bins, periods, phase, scale, start);
        let chains = if n.is_multiple_of(2) {
            MaterialChains::Even { even: expected(0), odd: expected(1) }
        } else {
            MaterialChains::Odd(expected(0))
        };
        prop_assert_eq!(report.chains, chains);
        prop_assert_eq!(b.remaining(), 0);
    }
}

#[test]
fn forged_ratio_cannot_skip_a_denominator_or_saturate_a_cast() {
    let x = number(1.6).unwrap();
    let check = |n, d| kernel::ratio::check(x, 8, n, n, d);
    let n = 8_u128 << x.exponent.unsigned_abs();
    let d = x.coefficient as u128;
    assert!(check(n, d));
    for (num, den) in [
        (n - 1, d),
        (n + 1, d),
        (n, d + 1),
        (5 * d, d),
        (n, 0),
        (u128::MAX, d),
        (n, 1 << 97),
    ] {
        assert!(!check(num, den));
    }
    let cap = 1_u128 << 96;
    let threshold = cap as f64;
    for k in [
        threshold.next_down(),
        threshold,
        threshold.next_up(),
        f64::MAX,
    ] {
        let x = number(k).unwrap();
        assert_eq!(kernel::ratio::check(x, 1, 0, 1, cap), k >= threshold);
        // The scaled numerator is 2^96 − 2^32. The predecessor is 2^96 − 2^43.
        let lower = u128::from(k < threshold);
        assert_eq!(
            live_range(x, u64::MAX),
            Some(Range {
                lower,
                upper: lower + 1
            })
        );
    }
}

#[test]
fn fractional_conversion_preserves_a_last_bit_at_the_width_limit() {
    let d = 1_u128 << 96;
    // The direct product of either numerator with 2^32 would overflow.
    let unit = 1_u128 << 64;
    assert_eq!(refine(u128::MAX - 1, u128::MAX, d), (unit - 1, unit));
    let end = u128::from(u64::MAX) << 32;
    assert_eq!(refine(end - 1, end, 1 << 32), (end - 1, end));
}

#[test]
fn equal_rounded_thirds_do_not_prove_equality_or_cancel_band_uncertainty() {
    const N: usize = 4097;
    let limits = HallCtGridLimits { max_sites: N };
    let model = HallCtSpec::uniform([N, 1, 1], [1.0; 3], 3.0, 0.0, limits)
        .unwrap()
        .build(limits)
        .unwrap();
    let one = Band { lower: 1, upper: 1 };
    let two = Band { lower: 2, upper: 2 };
    let p = ReciprocalProfile::new(4, &[one, one, two]).unwrap();
    let sampling = p.on_grid(N, N as u32, 1).unwrap();
    let mut budget = HallCtBudget::new(3 * N as u64);
    // Both values really are 4/3. Equality of their two outward endpoints
    // alone cannot justify subtracting either endpoint from itself.
    assert!(matches!(
        check_material(&model, true, sampling, 0, &mut budget),
        Err(MaterialError::Prefix { peak: 1, .. })
    ));
    let close = check_material(&model, true, sampling, 1, &mut budget).unwrap();
    assert_eq!(
        close.chains,
        MaterialChains::Odd(Drift {
            lower: -1,
            upper: 1,
            peak: 1
        })
    );
    let wide = ReciprocalProfile::new(4, &[Band { lower: 1, upper: 2 }]).unwrap();
    let reference = wide.on_grid(N, N as u32, 0).unwrap();
    let uncertain = check_material(&model, true, reference, u128::MAX, &mut budget).unwrap();
    assert_eq!(
        uncertain.chains,
        MaterialChains::Odd(Drift {
            lower: -2732,
            upper: 1366,
            peak: 2732
        })
    );
}
