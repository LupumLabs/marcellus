//! What the wide word accepts that the 128-bit word refused.

use super::*;

/// `u^32 + (a u − 1)^2`, positive on `[0, 1]` with a near zero at `1 / a`.
fn dip(a: i128) -> Vec<i128> {
    let mut p = vec![0; UNIT_SIGN_COEFFICIENTS];
    p[0] = 1;
    p[1] = -2 * a;
    p[2] = a * a;
    p[32] = 1;
    p
}

/// The producer's leaves for `p` at the caps, their count and their greatest depth.
fn covered(p: &[i128]) -> (Vec<DyadicLeaf>, usize, u32) {
    let leaves = leaves_for(p);
    let deepest = leaves.iter().map(|l| l.depth).max().unwrap_or(0);
    let count = leaves.len();
    (leaves, count, deepest)
}

#[test]
fn the_dip_is_accepted() {
    // At 128 bits every certificate of u^32 + (3u − 1)^2 was refused: an accepted cover at
    // degree 32 had depth at most 3. Lean: `verify_dip_accepted`.
    let p = dip(3);
    let (leaves, count, deepest) = covered(&p);
    let cert = certificate(1, 0, 0, &[1], &p, &leaves);
    let proof = verify_unit_sign(UnitSignClaim::Positive, &p, &cert).unwrap();
    assert_eq!(proof.claim(), UnitSignClaim::Positive);
    assert!(core::ptr::eq(proof.polynomial(), &p[..]));
    assert!(matches!(
        oracle::verify_unit_sign(UnitSignClaim::Positive, &p, &cert),
        Err(UnitSignRefusal::WidthCap { .. })
    ));
    assert_eq!((count, deepest), (DIP_LEAVES, DIP_DEPTH));
}

/// Leaves and greatest depth of the producer's cover of `u^32 + (3u − 1)^2`.
const DIP_LEAVES: usize = 25;
const DIP_DEPTH: u32 = 24;

#[test]
fn the_deep_dip_is_accepted() {
    // u^32 + (13u − 1)^2 needs depth 60, with controls of 1,836 bits. Lean:
    // `verify_deep_dip_accepted`.
    let p = dip(13);
    let (leaves, count, deepest) = covered(&p);
    let cert = certificate(1, 0, 0, &[1], &p, &leaves);
    assert_eq!(
        verify_unit_sign(UnitSignClaim::Positive, &p, &cert).map(|proof| proof.claim()),
        Ok(UnitSignClaim::Positive)
    );
    assert_eq!((count, deepest), (DEEP_DIP_LEAVES, DEEP_DIP_DEPTH));
}

/// Leaves and greatest depth of the producer's cover of `u^32 + (13u − 1)^2`.
const DEEP_DIP_LEAVES: usize = 61;
const DEEP_DIP_DEPTH: u32 = 60;

#[test]
fn the_point_refuter_needs_thirty_five_limbs() {
    // A7. Σ p_i num^i den^(32 − i) with every p_i = i128::MIN at num = den = u64::MAX is
    // −33 · 2^127 · (2^64 − 1)^32, of 2,181 bits: past the 2,176 bits of 34 limbs, within the
    // bound 2^2181 of `horner_caps`.
    let p = [i128::MIN; UNIT_SIGN_COEFFICIENTS];
    let top = point(u64::MAX, u64::MAX);
    let exact: BigInt = BigInt::from(i128::MIN) * BigInt::from(33) * BigInt::from(u64::MAX).pow(32);
    assert_eq!(exact.bits(), 2181);
    let refutation = refute_unit_sign(UnitSignClaim::Positive, &p, top).unwrap();
    assert_eq!(refutation.point(), top);
    assert!(matches!(
        oracle::refute_unit_sign(UnitSignClaim::Positive, &p, top),
        Err(UnitRefutationRefusal::WidthCap)
    ));
}

/// The stack the entry points are documented to fit.
const STACK_BYTES: usize = 512 * 1024;

#[test]
fn entry_points_fit_the_documented_stack() {
    // Inputs at the caps: degree 32, coefficients at the `i128` ends, leaves down to depth 60,
    // 64-bit points, 256 terms. The stack depth depends on the call path, not on the leaf
    // count, so a short cover reaching depth 60 suffices.
    let run = || {
        let p = [i128::MAX; UNIT_SIGN_COEFFICIENTS];
        let mut leaves = vec![leaf(60, 0)];
        leaves.extend((1..=60).rev().map(|depth| leaf(depth, 1)));
        let cert = certificate(1, 0, 0, &[1], &p, &leaves);
        assert!(verify_unit_sign(UnitSignClaim::Positive, &p, &cert).is_ok());
        let low = [i128::MIN; UNIT_SIGN_COEFFICIENTS];
        let top = point(u64::MAX, u64::MAX);
        assert!(refute_unit_sign(UnitSignClaim::Positive, &low, top).is_ok());
        let mut divisor = vec![-1, 2];
        for _ in 0..15 {
            divisor = mul(&divisor, &[1, 1]);
        }
        let square = mul(&divisor, &divisor);
        let half = u64::MAX / 2;
        let evidence = UnitSignBracket {
            scale: 1,
            divisor: &divisor,
            cofactor: &divisor,
            low: point(half - 1, u64::MAX),
            high: point(half + 1, u64::MAX),
        };
        assert!(refute_unit_sign_bracket(UnitBracketClaim::Positive, &square, &evidence).is_ok());
        let term = UnitSquareTerm::new(UnitMultiplier::Both, i128::MAX, &[i128::MAX; 16]).unwrap();
        let terms = [term; UNIT_SIGN_MAX_TERMS];
        let weighted = UnitWeightedCertificate {
            scale: 1,
            left_order: 0,
            right_order: 0,
            root: &[1],
            offset: i128::MAX,
            terms: &terms,
        };
        assert_eq!(
            verify_weighted_unit_sign(UnitSignClaim::Positive, &[1], &weighted),
            Err(UnitWeightedRefusal::Identity { coefficient: 0 })
        );
        assert_eq!(leaves_for(&p), [LEAF]);
    };
    std::thread::Builder::new()
        .stack_size(STACK_BYTES)
        .spawn(run)
        .expect("the thread starts")
        .join()
        .expect("every entry point returns within the stack");
}
