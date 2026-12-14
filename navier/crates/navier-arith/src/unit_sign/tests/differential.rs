//! The wide word against the 128-bit oracle: wherever the oracle accepts, the kernel accepts
//! with the same token; wherever the oracle refuses other than by `WidthCap`, the kernel refuses
//! identically; and the kernel never refuses by `WidthCap`.

use super::*;

const CLAIMS: [UnitSignClaim; 3] = [
    UnitSignClaim::Nonnegative,
    UnitSignClaim::Positive,
    UnitSignClaim::FirstContact,
];

fn same_leaf(claim: UnitSignClaim, p: &[i128], cert: &UnitSignCertificate) {
    let wide = verify_unit_sign(claim, p, cert);
    assert!(
        !matches!(wide, Err(UnitSignRefusal::WidthCap { .. })),
        "width refusal {wide:?}"
    );
    match oracle::verify_unit_sign(claim, p, cert) {
        Ok(()) => {
            let proof = wide.expect("the oracle accepts");
            assert_eq!(proof.claim(), claim);
            assert!(core::ptr::eq(proof.polynomial(), p));
        }
        Err(UnitSignRefusal::WidthCap { .. }) => {}
        Err(refusal) => assert_eq!(wide.map(|_| ()), Err(refusal)),
    }
}

fn same_point(claim: UnitSignClaim, p: &[i128], x: UnitPoint) {
    let wide = refute_unit_sign(claim, p, x);
    assert_ne!(wide.map(|_| ()), Err(UnitRefutationRefusal::WidthCap));
    match oracle::refute_unit_sign(claim, p, x) {
        Ok(()) => {
            let refutation = wide.expect("the oracle refutes");
            assert_eq!(
                (refutation.claim(), refutation.point()),
                (claim, x),
                "token"
            );
            assert!(core::ptr::eq(refutation.polynomial(), p));
        }
        Err(UnitRefutationRefusal::WidthCap) => {}
        Err(refusal) => assert_eq!(wide.map(|_| ()), Err(refusal)),
    }
}

fn same_bracket(claim: UnitBracketClaim, p: &[i128], evidence: &UnitSignBracket) {
    let wide = refute_unit_sign_bracket(claim, p, evidence);
    assert!(
        !matches!(wide, Err(UnitBracketRefusal::WidthCap { .. })),
        "width refusal {wide:?}"
    );
    match oracle::refute_unit_sign_bracket(claim, p, evidence) {
        Ok(()) => {
            let refutation = wide.expect("the oracle refutes");
            assert_eq!(refutation.claim(), claim.claim());
            assert_eq!(
                (refutation.low(), refutation.high()),
                (evidence.low, evidence.high)
            );
            assert!(core::ptr::eq(refutation.polynomial(), p));
        }
        Err(UnitBracketRefusal::WidthCap { .. }) => {}
        Err(refusal) => assert_eq!(wide.map(|_| ()), Err(refusal)),
    }
}

fn same_weighted(claim: UnitSignClaim, p: &[i128], cert: &UnitWeightedCertificate) {
    let wide = verify_weighted_unit_sign(claim, p, cert);
    assert!(
        !matches!(wide, Err(UnitWeightedRefusal::WidthCap { .. })),
        "width refusal {wide:?}"
    );
    match oracle::verify_weighted_unit_sign(claim, p, cert) {
        Ok(()) => {
            let proof = wide.expect("the oracle accepts");
            assert_eq!(proof.claim(), claim);
            assert!(core::ptr::eq(proof.polynomial(), p));
        }
        Err(UnitWeightedRefusal::WidthCap { .. }) => {}
        Err(refusal) => assert_eq!(wide.map(|_| ()), Err(refusal)),
    }
}

/// Every claim, every leaf certificate of the corpus.
fn all_leaf(p: &[i128], cert: &UnitSignCertificate) {
    for claim in CLAIMS {
        same_leaf(claim, p, cert);
    }
}

fn term(multiplier: UnitMultiplier, weight: i128, square: &[i128]) -> UnitSquareTerm {
    UnitSquareTerm::new(multiplier, weight, square).expect("the square fits")
}

fn bigs(p: &[i128]) -> Vec<BigInt> {
    p.iter().map(|c| BigInt::from(*c)).collect()
}

fn big_mul(a: &[BigInt], b: &[BigInt]) -> Vec<BigInt> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![BigInt::from(0); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    out
}

fn big_add(a: &[BigInt], b: &[BigInt]) -> Vec<BigInt> {
    let mut out = vec![BigInt::from(0); a.len().max(b.len())];
    for (i, x) in a.iter().enumerate() {
        out[i] += x;
    }
    for (i, x) in b.iter().enumerate() {
        out[i] += x;
    }
    out
}

/// `u^α (1 − u)^β s² h` in exact integers.
fn big_certified(alpha: usize, beta: usize, root: &[BigInt], factor: &[BigInt]) -> Vec<BigInt> {
    let mut out = big_mul(&big_mul(root, root), factor);
    for _ in 0..beta {
        out = big_mul(&out, &bigs(&[1, -1]));
    }
    for _ in 0..alpha {
        out = big_mul(&out, &bigs(&[0, 1]));
    }
    out
}

/// The coefficients as `i128`, when they all fit.
fn narrow(p: &[BigInt]) -> Option<Vec<i128>> {
    p.iter().map(|c| i128::try_from(c).ok()).collect()
}

fn weighted<'a>(
    scale: i128,
    right_order: usize,
    root: &'a [i128],
    offset: i128,
    terms: &'a [UnitSquareTerm],
) -> UnitWeightedCertificate<'a> {
    UnitWeightedCertificate {
        scale,
        left_order: 0,
        right_order,
        root,
        offset,
        terms,
    }
}

#[test]
fn landed_corpus_agrees_with_the_oracle() {
    let one = [LEAF];
    let big = 1i128 << 64;
    let wide_factor = [1i128 << 120, 1i128 << 120];
    let halves: Vec<_> = (0..256).map(|i| leaf(8, i)).collect();
    // The control polynomials and the leaf edge cases.
    all_leaf(&[0, 6, -6], &certificate(1, 1, 1, &[1], &[6], &one));
    all_leaf(&[3, -12, 12], &certificate(1, 0, 0, &[-1, 2], &[3], &one));
    all_leaf(
        &[3, -12, 12],
        &certificate(1, 0, 0, &[1], &[3, -12, 12], &[leaf(2, 0)]),
    );
    all_leaf(
        &[8, 0, -25, 18, -1],
        &certificate(1, 0, 2, &[1], &[8, 16, -1], &one),
    );
    all_leaf(
        &[8, 0, -25, 18, -1],
        &certificate(8, 0, 2, &[1], &[8, 16, -1], &one),
    );
    all_leaf(
        &[2, 0, -3, 1],
        &certificate(1, 0, 1, &[1], &[2, 2, -1], &one),
    );
    all_leaf(
        &[7, 0, -21, 14],
        &certificate(1, 0, 2, &[1], &[7, 14], &one),
    );
    all_leaf(&[], &certificate(1, 0, 1, &[1], &[1], &one));
    all_leaf(&[1, -3, 2], &certificate(1, 0, 0, &[1], &[1, -3, 2], &one));
    all_leaf(
        &[35, -96, 64],
        &certificate(1, 0, 0, &[1], &[35, -96, 64], &[leaf(1, 0), leaf(1, 1)]),
    );
    for k in 1..=8u32 {
        let factor = add(&scale(&[1, -6, 9], 4i128.pow(k)), &[1]);
        let leaves = leaves_for(&factor);
        all_leaf(&factor, &certificate(1, 0, 0, &[1], &factor, &leaves));
    }
    // The former width pins: the oracle refuses by `WidthCap`, the kernel by a check.
    all_leaf(&[i128::MAX], &certificate(2, 0, 0, &[1], &[1], &one));
    all_leaf(&[0], &certificate(1, 0, 0, &[big], &[1], &one));
    all_leaf(
        &wide_factor,
        &certificate(1, 0, 0, &[1], &wide_factor, &halves),
    );
    all_leaf(
        &wide_factor,
        &certificate(1, 0, 0, &[1], &wide_factor, &[leaf(8, 1)]),
    );
    for claim in CLAIMS {
        for x in [
            point(1, 4),
            point(0, 1),
            point(1, 1),
            point(u64::MAX, u64::MAX),
        ] {
            for p in [
                &[0, -1, 3, -2][..],
                &[1, 0, -3, 2],
                &[0, 0, 1],
                &[],
                &[1, 0],
            ] {
                same_point(claim, p, x);
            }
        }
    }
    let f = [-1, 0, 2];
    let p = mul(&f, &f);
    let near = u64::MAX - 1;
    let mut octic = vec![0; 9];
    octic[0] = -1;
    octic[8] = 2;
    let fine = 1u64 << 20;
    let brackets = [
        (
            p.clone(),
            [f.to_vec(), f.to_vec()],
            1,
            point(0, 1),
            point(1, 1),
        ),
        (
            p.clone(),
            [f.to_vec(), f.to_vec()],
            1,
            point(near, u64::MAX),
            point(u64::MAX, u64::MAX),
        ),
        (
            vec![i128::MAX],
            [f.to_vec(), f.to_vec()],
            2,
            point(0, 1),
            point(1, 1),
        ),
        (vec![0], [vec![big], vec![big]], 1, point(0, 1), point(1, 1)),
        (
            octic.clone(),
            [octic.clone(), vec![1]],
            1,
            point(0, fine),
            point(1, 1),
        ),
        (
            octic.clone(),
            [octic.clone(), vec![1]],
            1,
            point(0, 1),
            point(fine, fine),
        ),
        (
            vec![35, -96, 64],
            [vec![-5, 8], vec![-7, 8]],
            1,
            point(1, 2),
            point(3, 4),
        ),
    ];
    for (p, [divisor, cofactor], scale, low, high) in &brackets {
        let evidence = UnitSignBracket {
            scale: *scale,
            divisor,
            cofactor,
            low: *low,
            high: *high,
        };
        for claim in [UnitBracketClaim::Positive, UnitBracketClaim::FirstContact] {
            same_bracket(claim, p, &evidence);
        }
    }
    let h = 1i128 << 64;
    let wrap = [term(UnitMultiplier::One, h - 1, &[h + 1])];
    let near8 = [term(UnitMultiplier::One, 1 << 16, &[-1, 3])];
    let sum = [
        term(UnitMultiplier::One, i128::MAX, &[1]),
        term(UnitMultiplier::One, 1, &[1]),
    ];
    for claim in CLAIMS {
        let beta = usize::from(claim == UnitSignClaim::FirstContact);
        let near8_poly = add(&scale(&[1, -6, 9], 1 << 16), &[1]);
        same_weighted(claim, &near8_poly, &weighted(1, beta, &[1], 1, &near8));
        same_weighted(claim, &[-1], &weighted(1, beta, &[1], h, &wrap));
        same_weighted(claim, &[i128::MAX], &weighted(2, beta, &[1], 0, &[]));
        same_weighted(claim, &[0], &weighted(1, beta, &[1], 0, &sum));
        same_weighted(claim, &[0], &weighted(1, beta, &[big], 1, &[]));
        same_weighted(claim, &[], &weighted(5, beta, &[], 0, &[]));
        same_weighted(
            claim,
            &[1],
            &weighted(i128::MAX, beta, &[1], i128::MAX, &[]),
        );
    }
}

/// Coefficients from small to the `i128` limits, so that some replays leave 128 bits.
fn coefficient() -> impl Strategy<Value = i128> {
    prop_oneof![
        4 => -9i128..=9,
        1 => any::<i128>(),
        1 => (90u32..127, any::<bool>())
            .prop_map(|(e, negative)| if negative { -(1i128 << e) } else { 1i128 << e }),
        1 => Just(i128::MAX),
        1 => Just(i128::MIN),
    ]
}

fn poly(max_len: usize) -> impl Strategy<Value = Vec<i128>> {
    prop::collection::vec(coefficient(), 0..=max_len)
}

fn depth_leaves() -> impl Strategy<Value = Vec<DyadicLeaf>> {
    prop_oneof![
        Just(vec![LEAF]),
        (0u32..=12).prop_map(|d| (0..(1u64 << d)).map(|i| leaf(d, i)).collect()),
        (50u32..=61, any::<u64>()).prop_map(|(d, i)| vec![leaf(d, i % (1 << d.min(63)))]),
    ]
}

fn unit_point() -> impl Strategy<Value = UnitPoint> {
    prop_oneof![
        (1u64..=20)
            .prop_flat_map(|den| (0..=den, Just(den)))
            .prop_map(|(n, d)| point(n, d)),
        (any::<u64>(), any::<u64>()).prop_map(|(a, b)| point(a.min(b), a.max(b))),
        Just(point(u64::MAX, u64::MAX)),
        Just(point(u64::MAX - 1, u64::MAX)),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn leaf_verdicts_agree(
        p in poly(6),
        root in poly(3),
        factor in poly(8),
        scale in prop_oneof![1u64..=4, Just(u64::MAX), Just(0u64)],
        orders in (0usize..=3, 0usize..=3),
        leaves in depth_leaves(),
        honest in any::<bool>(),
    ) {
        // Half the cases replay the product itself, when it fits `i128`, so that acceptance
        // and late refusals occur.
        let exact = big_certified(orders.0, orders.1, &bigs(&root), &bigs(&factor));
        let product = match narrow(&exact) {
            Some(product) if honest => product,
            _ => p,
        };
        let cert = certificate(scale, orders.0, orders.1, &root, &factor, &leaves);
        all_leaf(&product, &cert);
    }

    #[test]
    fn positive_covers_agree(factor in positive_factor(), k in 1u64..=5) {
        // k p = 1² · (k p) with the producer's cover of p, which also covers k p. The wide
        // multiple 2^100 p may overflow the oracle's leaf words; the kernel must accept it.
        let leaves = leaves_for(&factor);
        let scaled = scale(&factor, i128::from(k));
        let wide: Vec<_> = factor.iter().map(|c| c << 100).collect();
        let narrow_cert = certificate(k, 0, 0, &[1], &scaled, &leaves);
        let wide_cert = certificate(1, 0, 0, &[1], &wide, &leaves);
        for (p, cert) in [(&factor, &narrow_cert), (&wide, &wide_cert)] {
            all_leaf(p, cert);
            for claim in [UnitSignClaim::Positive, UnitSignClaim::Nonnegative] {
                prop_assert_eq!(
                    verify_unit_sign(claim, p, cert).map(|proof| proof.claim()),
                    Ok(claim)
                );
            }
        }
    }

    #[test]
    fn point_verdicts_agree(p in poly(33), x in unit_point()) {
        for claim in CLAIMS {
            same_point(claim, &p, x);
        }
    }

    #[test]
    fn bracket_verdicts_agree(
        divisor in poly(17),
        cofactor in poly(4),
        scale in prop_oneof![1u64..=3, Just(0u64)],
        low in unit_point(),
        high in unit_point(),
        honest in any::<bool>(),
        noise in poly(2),
    ) {
        let p = match narrow(&big_mul(&bigs(&divisor), &bigs(&cofactor))) {
            Some(product) if honest => product,
            _ => noise,
        };
        let evidence = UnitSignBracket { scale, divisor: &divisor, cofactor: &cofactor, low, high };
        for claim in [UnitBracketClaim::Positive, UnitBracketClaim::FirstContact] {
            same_bracket(claim, &p, &evidence);
        }
    }

    #[test]
    fn weighted_verdicts_agree(
        root in poly(2),
        offset in coefficient(),
        terms in prop::collection::vec(
            (0usize..4, coefficient(), poly(5)),
            0..=3,
        ),
        scale in coefficient(),
        orders in (0usize..=2, 0usize..=2),
        noise in poly(3),
        honest in any::<bool>(),
    ) {
        let multipliers = [
            UnitMultiplier::One,
            UnitMultiplier::Left,
            UnitMultiplier::Right,
            UnitMultiplier::Both,
        ];
        let terms: Vec<_> =
            terms.iter().map(|(m, w, f)| term(multipliers[*m], *w, f)).collect();
        let cert = UnitWeightedCertificate {
            scale,
            left_order: orders.0,
            right_order: orders.1,
            root: &root,
            offset,
            terms: &terms,
        };
        // The honest polynomial is `u^α (1 − u)^β S² R` for `K = 1`, when it fits `i128`.
        let multiplier = |m: UnitMultiplier| match m {
            UnitMultiplier::One => bigs(&[1]),
            UnitMultiplier::Left => bigs(&[0, 1]),
            UnitMultiplier::Right => bigs(&[1, -1]),
            UnitMultiplier::Both => bigs(&[0, 1, -1]),
        };
        let core = terms.iter().fold(bigs(&[offset]), |acc, t| {
            let square = big_mul(&bigs(&t.square), &bigs(&t.square));
            let weighted: Vec<_> =
                big_mul(&multiplier(t.multiplier), &square).iter().map(|c| c * t.weight).collect();
            big_add(&acc, &weighted)
        });
        let p = match narrow(&big_certified(orders.0, orders.1, &bigs(&root), &core)) {
            Some(product) if honest => product,
            _ => noise,
        };
        for claim in CLAIMS {
            same_weighted(claim, &p, &cert);
        }
    }
}
