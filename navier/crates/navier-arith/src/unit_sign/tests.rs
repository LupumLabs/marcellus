use super::*;
use core::cmp::Ordering;
use num_bigint::BigInt;
use proptest::prelude::*;
use std::vec;
use std::vec::Vec;

const LEAF: DyadicLeaf = DyadicLeaf { depth: 0, index: 0 };

fn leaf(depth: u32, index: u64) -> DyadicLeaf {
    DyadicLeaf { depth, index }
}

fn mul(a: &[i128], b: &[i128]) -> Vec<i128> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0; a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    out
}

fn scale(a: &[i128], k: i128) -> Vec<i128> {
    a.iter().map(|x| x * k).collect()
}

fn add(a: &[i128], b: &[i128]) -> Vec<i128> {
    let mut out = vec![0; a.len().max(b.len())];
    for (i, x) in a.iter().enumerate() {
        out[i] += x;
    }
    for (i, x) in b.iter().enumerate() {
        out[i] += x;
    }
    out
}

/// `u^α (1 − u)^β s² h`.
fn certified(alpha: usize, beta: usize, root: &[i128], factor: &[i128]) -> Vec<i128> {
    let mut out = mul(&mul(root, root), factor);
    for _ in 0..beta {
        out = mul(&out, &[1, -1]);
    }
    for _ in 0..alpha {
        out = mul(&out, &[0, 1]);
    }
    out
}

fn proposal(factor: &[i128], max_depth: u32) -> Result<Vec<DyadicLeaf>, LeafProposalFailure> {
    let mut out = vec![LEAF; UNIT_SIGN_MAX_LEAVES];
    let count = propose_leaves(factor, max_depth, &mut out)?;
    out.truncate(count);
    Ok(out)
}

fn leaves_for(factor: &[i128]) -> Vec<DyadicLeaf> {
    proposal(factor, UNIT_SIGN_MAX_DEPTH).expect("the producer covers a positive factor")
}

fn certificate<'a>(
    scale: u64,
    left_order: usize,
    right_order: usize,
    root: &'a [i128],
    factor: &'a [i128],
    leaves: &'a [DyadicLeaf],
) -> UnitSignCertificate<'a> {
    UnitSignCertificate {
        scale,
        left_order,
        right_order,
        root,
        factor,
        leaves,
    }
}

fn point(numerator: u64, denominator: u64) -> UnitPoint {
    UnitPoint {
        numerator,
        denominator,
    }
}

/// Sign of `p(num / den)` from `Σ p_i num^i den^(n − i)` in exact integers.
fn sign_at(p: &[i128], numerator: u64, denominator: u64) -> Ordering {
    let n = p.len().saturating_sub(1);
    let mut value = BigInt::from(0);
    for (i, c) in p.iter().enumerate() {
        value += BigInt::from(*c)
            * BigInt::from(numerator).pow(i as u32)
            * BigInt::from(denominator).pow((n - i) as u32);
    }
    value.cmp(&BigInt::from(0))
}

fn holds_at(claim: UnitSignClaim, p: &[i128], numerator: u64, denominator: u64) -> bool {
    let sign = sign_at(p, numerator, denominator);
    match claim {
        UnitSignClaim::Nonnegative => sign != Ordering::Less,
        UnitSignClaim::Positive => sign == Ordering::Greater,
        UnitSignClaim::FirstContact => {
            if numerator < denominator {
                sign == Ordering::Greater
            } else {
                sign == Ordering::Equal
            }
        }
    }
}

fn holds_on_grid(claim: UnitSignClaim, p: &[i128]) -> bool {
    (0..=96).all(|i| holds_at(claim, p, i, 96)) && (0..=7).all(|i| holds_at(claim, p, i, 7))
}

/// Bits of the largest exact intermediate of an accepted replay, mirroring the kernel.
#[derive(Default)]
struct Width {
    bits: u64,
}

impl Width {
    fn see(&mut self, value: &BigInt) {
        self.bits = self.bits.max(value.bits());
    }

    fn step(
        &mut self,
        poly: &[BigInt],
        low: &BigInt,
        high: &BigInt,
        factor: &BigInt,
        other: &[BigInt],
    ) -> Vec<BigInt> {
        let mut out = Vec::new();
        let mut previous = BigInt::from(0);
        for (current, extra) in poly.iter().zip(other) {
            let shifted = high * &previous;
            let kept = low * current;
            let added = factor * extra;
            let partial = &kept + &shifted;
            let sum = &partial + &added;
            for value in [&shifted, &kept, &added, &partial, &sum] {
                self.see(value);
            }
            out.push(sum);
            previous = current.clone();
        }
        out
    }

    fn padded(p: &[i128]) -> Vec<BigInt> {
        (0..UNIT_SIGN_COEFFICIENTS)
            .map(|k| BigInt::from(p.get(k).copied().unwrap_or(0)))
            .collect()
    }

    fn convolve(&mut self, left: &[BigInt], right: &[BigInt]) -> Vec<BigInt> {
        let zero = BigInt::from(0);
        let one = BigInt::from(1);
        let mut acc = vec![BigInt::from(0); UNIT_SIGN_COEFFICIENTS];
        for coefficient in right.iter().rev() {
            acc = self.step(&acc, &zero, &one, coefficient, left);
        }
        acc
    }

    fn power(&mut self, poly: Vec<BigInt>, low: i128, high: i128, times: usize) -> Vec<BigInt> {
        let zero = vec![BigInt::from(0); UNIT_SIGN_COEFFICIENTS];
        let mut acc = poly;
        for _ in 0..times {
            acc = self.step(&acc, &low.into(), &high.into(), &BigInt::from(0), &zero);
        }
        acc
    }

    fn measure(p: &[i128], certificate: &UnitSignCertificate) -> u64 {
        let mut width = Width::default();
        let zero = vec![BigInt::from(0); UNIT_SIGN_COEFFICIENTS];
        let big_zero = BigInt::from(0);
        let k = BigInt::from(certificate.scale);
        width.see(&k);
        width.step(&Self::padded(p), &k, &big_zero, &big_zero, &zero);
        let root = Self::padded(certificate.root);
        let factor = Self::padded(certificate.factor);
        let square = width.convolve(&root, &root);
        let core = width.convolve(&square, &factor);
        let right = width.power(core, 1, -1, certificate.right_order);
        width.power(right, 0, 1, certificate.left_order);
        let degree = certificate.factor.len().saturating_sub(1);
        let mut cursor = BigInt::from(0);
        let mut cursor_scale = BigInt::from(1);
        for leaf in certificate.leaves {
            let scale = BigInt::from(1) << leaf.depth;
            let index = BigInt::from(leaf.index);
            let next = &index + 1;
            for value in [
                &scale,
                &(&index * &cursor_scale),
                &(&cursor * &scale),
                &next,
            ] {
                width.see(value);
            }
            let mut power = zero.clone();
            power[0] = BigInt::from(1);
            let mut acc = zero.clone();
            acc[0] = factor[degree].clone();
            for coefficient in factor[..degree].iter().rev() {
                power = width.step(&power, &scale, &scale, &big_zero, &zero);
                acc = width.step(&acc, &index, &next, coefficient, &power);
            }
            cursor = next;
            cursor_scale = scale;
        }
        width.bits
    }
}

fn binomial(n: usize, k: usize) -> BigInt {
    if k > n {
        return BigInt::from(0);
    }
    (0..k).fold(BigInt::from(1), |acc, i| acc * (n - i) / (i + 1))
}

/// The scaled Bernstein coefficients by the closed form: `q_i = Σ_j h_j C(j, i) a^(j−i)
/// 2^(D(n−j))` are the coefficients of `2^(Dn) h((a + v) / 2^D)`, and `c_k = Σ_{i ≤ k}
/// C(n − i, k − i) q_i`.
fn closed_form_controls(factor: &[i128], depth: u32, index: u64) -> Vec<BigInt> {
    let n = factor.len() - 1;
    let a = BigInt::from(index);
    let q: Vec<BigInt> = (0..=n)
        .map(|i| {
            (i..=n)
                .map(|j| {
                    BigInt::from(factor[j])
                        * binomial(j, i)
                        * a.pow((j - i) as u32)
                        * (BigInt::from(1) << (depth as usize * (n - j)))
                })
                .sum()
        })
        .collect();
    (0..=n)
        .map(|k| (0..=k).map(|i| binomial(n - i, k - i) * &q[i]).sum())
        .collect()
}

// Control polynomials in the local parameter u in [0, 1].

#[test]
fn rate_six_u_one_minus_u_is_nonnegative() {
    let p = [0, 6, -6];
    let leaves = [LEAF];
    let proof = verify_unit_sign(
        UnitSignClaim::Nonnegative,
        &p,
        &certificate(1, 1, 1, &[1], &[6], &leaves),
    )
    .unwrap();
    assert_eq!(proof.claim(), UnitSignClaim::Nonnegative);
    // The token borrows the very slice it was checked against.
    assert!(core::ptr::eq(proof.polynomial(), &p[..]));
}

#[test]
fn rate_with_interior_double_zero_needs_its_root() {
    // 12 (u − 1/2)² = 3 (2u − 1)².
    let p = [3, -12, 12];
    let leaves = [LEAF];
    let cert = certificate(1, 0, 0, &[-1, 2], &[3], &leaves);
    assert!(verify_unit_sign(UnitSignClaim::Nonnegative, &p, &cert).is_ok());
    // With a constant root the factor is p itself, which vanishes at 1/2: no cover exists.
    assert!(matches!(
        proposal(&p, 24),
        Err(LeafProposalFailure::DepthCap { .. })
    ));
    for depth in 0..=8 {
        let uniform: Vec<_> = (0..1u64 << depth).map(|i| leaf(depth, i)).collect();
        assert!(matches!(
            verify_unit_sign(
                UnitSignClaim::Nonnegative,
                &p,
                &certificate(1, 0, 0, &[1], &p, &uniform),
            ),
            Err(UnitSignRefusal::LeafSign { .. })
        ));
    }
}

#[test]
fn trap_rate_is_refuted_inside_with_zero_endpoints() {
    // −u (1 − u)(1 − 2u) / 4, cleared to integers.
    let p = [0, -1, 3, -2];
    let refutation = refute_unit_sign(UnitSignClaim::Nonnegative, &p, point(1, 4)).unwrap();
    assert_eq!(refutation.claim(), UnitSignClaim::Nonnegative);
    assert_eq!(refutation.point(), point(1, 4));
    assert!(core::ptr::eq(refutation.polynomial(), &p[..]));
    for x in [point(0, 1), point(1, 1)] {
        assert_eq!(sign_at(&p, x.numerator, x.denominator), Ordering::Equal);
        assert_eq!(
            refute_unit_sign(UnitSignClaim::Nonnegative, &p, x),
            Err(UnitRefutationRefusal::NoViolation)
        );
    }
    // The natural factorization u (1 − u) h has h = 2u − 1, negative at 0.
    assert!(matches!(
        proposal(&[-1, 2], 24),
        Err(LeafProposalFailure::DepthCap { .. })
    ));
}

#[test]
fn trap_state_is_nonnegative_with_a_double_end_zero() {
    // (1 − u)² (1 + 2u − u²/8). The multiplier k = 8 clears its denominators; on the
    // integer numerators 8 p the same factor certifies with k = 1.
    let factor = [8, 16, -1];
    let p = certified(0, 2, &[1], &factor);
    assert_eq!(p, [8, 0, -25, 18, -1]);
    let leaves = leaves_for(&factor);
    assert_eq!(leaves, [LEAF]);
    let cert = certificate(1, 0, 2, &[1], &factor, &leaves);
    assert!(verify_unit_sign(UnitSignClaim::Nonnegative, &p, &cert).is_ok());
    // Read literally, k = 8 on the numerators breaks the identity at the constant term.
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Nonnegative,
            &p,
            &certificate(8, 0, 2, &[1], &factor, &leaves)
        ),
        Err(UnitSignRefusal::Identity { coefficient: 0 })
    );
}

#[test]
fn final_prefix_gaps_make_first_contact() {
    // (1/4)(1 − u)(2 + 2u − u²) and (7/16)(1 − u)² (1 + 2u), cleared to integers.
    for (beta, factor) in [(1, vec![2, 2, -1]), (2, vec![7, 14])] {
        let p = certified(0, beta, &[1], &factor);
        let leaves = leaves_for(&factor);
        let cert = certificate(1, 0, beta, &[1], &factor, &leaves);
        let proof = verify_unit_sign(UnitSignClaim::FirstContact, &p, &cert).unwrap();
        assert_eq!(proof.claim(), UnitSignClaim::FirstContact);
        assert!(holds_on_grid(UnitSignClaim::FirstContact, &p));
        for x in [point(0, 1), point(1, 2), point(1, 1)] {
            assert_eq!(
                refute_unit_sign(UnitSignClaim::FirstContact, &p, x),
                Err(UnitRefutationRefusal::NoViolation)
            );
        }
    }
}

#[test]
fn early_plateau_is_not_positive_and_the_zero_gap_is_no_first_contact() {
    // 1/2 − (3u²/2 − u³), cleared to integers, vanishes at 1.
    let gap = [1, 0, -3, 2];
    assert_eq!(
        refute_unit_sign(UnitSignClaim::Positive, &gap, point(1, 1))
            .unwrap()
            .claim(),
        UnitSignClaim::Positive
    );
    assert!(matches!(
        proposal(&gap, 24),
        Err(LeafProposalFailure::DepthCap { .. })
    ));
    let leaves = [LEAF];
    for zero in [&[][..], &[0][..], &[0, 0, 0][..]] {
        assert_eq!(
            verify_unit_sign(
                UnitSignClaim::FirstContact,
                zero,
                &certificate(1, 0, 1, &[1], &[1], &leaves)
            ),
            Err(UnitSignRefusal::Identity { coefficient: 0 })
        );
        assert!(refute_unit_sign(UnitSignClaim::FirstContact, zero, point(0, 1)).is_ok());
    }
}

#[test]
fn double_zero_families_need_their_roots() {
    for (root, square) in [
        (vec![-1, 3], vec![1, -6, 9]),
        (vec![-1, 0, 2], vec![1, 0, -4, 0, 4]),
    ] {
        assert_eq!(mul(&root, &root), square);
        let leaves = [LEAF];
        let cert = certificate(1, 0, 0, &root, &[1], &leaves);
        assert!(verify_unit_sign(UnitSignClaim::Nonnegative, &square, &cert).is_ok());
        assert!(matches!(
            proposal(&square, 24),
            Err(LeafProposalFailure::DepthCap { .. })
        ));
    }
}

/// Leaf counts of the adaptive cover of `4^k (3u − 1)² + 1`, `k = 1..8`.
const NEAR_ZERO_LEAVES: [usize; 8] = [3, 4, 5, 6, 7, 8, 9, 10];

#[test]
fn near_double_zero_needs_linearly_many_leaves() {
    let mut counts = Vec::new();
    for k in 1..=8u32 {
        let factor = add(&scale(&[1, -6, 9], 4i128.pow(k)), &[1]);
        let leaves = leaves_for(&factor);
        let cert = certificate(1, 0, 0, &[1], &factor, &leaves);
        assert!(verify_unit_sign(UnitSignClaim::Positive, &factor, &cert).is_ok());
        let third = leaves
            .iter()
            .find(|l| 3 * l.index < 1 << l.depth && (1 << l.depth) < 3 * (l.index + 1))
            .expect("one leaf holds 1/3 inside");
        assert!(third.depth > k, "k = {k}: depth {}", third.depth);
        counts.push(leaves.len());
    }
    assert_eq!(counts, NEAR_ZERO_LEAVES);
}

#[test]
fn named_controls_fit_comfortably_in_i128() {
    let mut widths = Vec::new();
    let one = [LEAF];
    widths.push(Width::measure(
        &[0, 6, -6],
        &certificate(1, 1, 1, &[1], &[6], &one),
    ));
    widths.push(Width::measure(
        &[3, -12, 12],
        &certificate(1, 0, 0, &[-1, 2], &[3], &one),
    ));
    widths.push(Width::measure(
        &[8, 0, -25, 18, -1],
        &certificate(1, 0, 2, &[1], &[8, 16, -1], &one),
    ));
    for (beta, factor) in [(1, vec![2, 2, -1]), (2, vec![7, 14])] {
        let leaves = leaves_for(&factor);
        let p = certified(0, beta, &[1], &factor);
        widths.push(Width::measure(
            &p,
            &certificate(1, 0, beta, &[1], &factor, &leaves),
        ));
    }
    for k in 1..=8u32 {
        let factor = add(&scale(&[1, -6, 9], 4i128.pow(k)), &[1]);
        let leaves = leaves_for(&factor);
        widths.push(Width::measure(
            &factor,
            &certificate(1, 0, 0, &[1], &factor, &leaves),
        ));
    }
    assert_eq!(widths, [3, 4, 6, 3, 5, 8, 12, 16, 20, 24, 28, 32, 36]);
}

// Edge cases of the contract.

#[test]
fn zero_polynomial_is_nonnegative() {
    let leaves = [LEAF];
    for zero in [&[][..], &[0][..], &[0; UNIT_SIGN_COEFFICIENTS][..]] {
        for root in [&[][..], &[0][..], &[0, 0][..]] {
            let cert = certificate(1, 0, 0, root, &[1], &leaves);
            assert!(verify_unit_sign(UnitSignClaim::Nonnegative, zero, &cert).is_ok());
        }
    }
}

#[test]
fn shapes_follow_the_claim() {
    let leaves = [LEAF];
    let shape = |claim, alpha, beta, root: &[i128]| {
        let p = certified(alpha, beta, root, &[1]);
        verify_unit_sign(claim, &p, &certificate(1, alpha, beta, root, &[1], &leaves))
            .map(|proof| proof.claim())
    };
    let refused = |shape| Err(UnitSignRefusal::ClaimShape { shape });
    assert!(shape(UnitSignClaim::Positive, 0, 0, &[2]).is_ok());
    assert_eq!(
        shape(UnitSignClaim::Positive, 1, 0, &[1]),
        refused(UnitSignShape::LeftOrder)
    );
    assert_eq!(
        shape(UnitSignClaim::Positive, 0, 1, &[1]),
        refused(UnitSignShape::RightOrder)
    );
    assert_eq!(
        shape(UnitSignClaim::Positive, 0, 0, &[0]),
        refused(UnitSignShape::Root)
    );
    assert_eq!(
        shape(UnitSignClaim::Positive, 0, 0, &[1, 0]),
        refused(UnitSignShape::Root)
    );
    assert_eq!(
        shape(UnitSignClaim::Positive, 0, 0, &[]),
        refused(UnitSignShape::Root)
    );
    assert!(shape(UnitSignClaim::FirstContact, 0, 3, &[-1]).is_ok());
    assert_eq!(
        shape(UnitSignClaim::FirstContact, 1, 1, &[1]),
        refused(UnitSignShape::LeftOrder)
    );
    assert_eq!(
        shape(UnitSignClaim::FirstContact, 0, 0, &[1]),
        refused(UnitSignShape::RightOrder)
    );
    assert_eq!(
        shape(UnitSignClaim::FirstContact, 0, 1, &[0, 1]),
        refused(UnitSignShape::Root)
    );
    assert!(shape(UnitSignClaim::Nonnegative, 2, 3, &[1, 1]).is_ok());
}

#[test]
fn caps_and_scale_are_checked_before_arithmetic() {
    let leaves = [LEAF];
    let long = [1; UNIT_SIGN_COEFFICIENTS + 1];
    let full = [1; UNIT_SIGN_COEFFICIENTS];
    let degree_cap = |operand| Err(UnitSignRefusal::DegreeCap { operand });
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Nonnegative,
            &long,
            &certificate(1, 0, 0, &[1], &[1], &leaves)
        ),
        degree_cap(UnitSignOperand::Polynomial)
    );
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Nonnegative,
            &[1],
            &certificate(1, 0, 0, &long, &[1], &leaves)
        ),
        degree_cap(UnitSignOperand::Root)
    );
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Nonnegative,
            &[1],
            &certificate(1, 0, 0, &[1], &long, &leaves)
        ),
        degree_cap(UnitSignOperand::Factor)
    );
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Nonnegative,
            &[1],
            &certificate(0, 0, 0, &[1], &[1], &leaves)
        ),
        Err(UnitSignRefusal::ZeroScale)
    );
    // Degree 32 fits exactly; one more order does not.
    let p = certified(0, 0, &[1], &full);
    let cover = leaves_for(&full);
    assert!(
        verify_unit_sign(
            UnitSignClaim::Positive,
            &p,
            &certificate(1, 0, 0, &[1], &full, &cover)
        )
        .is_ok()
    );
    for (alpha, beta, root) in [
        (1, 0, &[1][..]),
        (0, 1, &[1][..]),
        (0, 0, &[1, 1][..]),
        (usize::MAX, 0, &[1][..]),
        (0, usize::MAX, &[1][..]),
    ] {
        assert_eq!(
            verify_unit_sign(
                UnitSignClaim::Nonnegative,
                &p,
                &certificate(1, alpha, beta, root, &full, &cover)
            ),
            Err(UnitSignRefusal::ProductDegreeCap)
        );
    }
}

#[test]
fn former_width_pins_reach_their_checks() {
    // Each input refused with `WidthCap` by the 128-bit word now meets the check behind it.
    let leaves = [LEAF];
    // Was `WidthCap { Scaled }`: 2 · i128::MAX is exact, and 1 · 1² · 1 differs from it.
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Nonnegative,
            &[i128::MAX],
            &certificate(2, 0, 0, &[1], &[1], &leaves)
        ),
        Err(UnitSignRefusal::Identity { coefficient: 0 })
    );
    // Was `WidthCap { Product }`: s² = 2^128 is exact, and differs from k p = 0.
    let big = 1i128 << 64;
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Nonnegative,
            &[0],
            &certificate(1, 0, 0, &[big], &[1], &leaves)
        ),
        Err(UnitSignRefusal::Identity { coefficient: 0 })
    );
    // Adjacency is checked before the controls, which would overflow on this leaf.
    let factor = [1i128 << 120, 1i128 << 120];
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Positive,
            &factor,
            &certificate(1, 0, 0, &[1], &factor, &[leaf(8, 1)])
        ),
        Err(UnitSignRefusal::LeafGap { leaf: 0 })
    );
    // Was `WidthCap { Leaf 0 }`: h = 2^120 + 2^120 u is positive, and its controls on the
    // depth-8 leaves, about 2^128, are exact, so the cover is accepted.
    let halves: Vec<_> = (0..256).map(|i| leaf(8, i)).collect();
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Positive,
            &factor,
            &certificate(1, 0, 0, &[1], &factor, &halves)
        )
        .map(|proof| proof.claim()),
        Ok(UnitSignClaim::Positive)
    );
}

#[test]
fn identity_names_the_first_differing_coefficient() {
    let leaves = [LEAF];
    let cert = certificate(3, 1, 1, &[1], &[6], &leaves);
    // 3 p = 6u − 6u².
    assert!(verify_unit_sign(UnitSignClaim::Nonnegative, &[0, 2, -2], &cert).is_ok());
    assert_eq!(
        verify_unit_sign(UnitSignClaim::Nonnegative, &[0, 2, -2, 1], &cert),
        Err(UnitSignRefusal::Identity { coefficient: 3 })
    );
    assert_eq!(
        verify_unit_sign(UnitSignClaim::Nonnegative, &[0, 2], &cert),
        Err(UnitSignRefusal::Identity { coefficient: 2 })
    );
}

#[test]
fn leaf_cover_is_checked_in_order() {
    let factor = [1, 1];
    let p = factor;
    let check = |leaves: &[DyadicLeaf]| {
        verify_unit_sign(
            UnitSignClaim::Positive,
            &p,
            &certificate(1, 0, 0, &[1], &factor, leaves),
        )
    };
    let halves = [leaf(1, 0), leaf(1, 1)];
    assert!(check(&halves).is_ok());
    assert!(check(&[leaf(1, 0), leaf(2, 2), leaf(3, 6), leaf(3, 7)]).is_ok());
    assert_eq!(check(&[]), Err(UnitSignRefusal::LeafCount));
    assert_eq!(
        check(&[leaf(1, 1), leaf(1, 0)]),
        Err(UnitSignRefusal::LeafGap { leaf: 0 })
    );
    assert_eq!(
        check(&[leaf(1, 0), leaf(2, 3)]),
        Err(UnitSignRefusal::LeafGap { leaf: 1 })
    );
    assert_eq!(
        check(&[leaf(1, 0), leaf(2, 1), leaf(1, 1)]),
        Err(UnitSignRefusal::LeafOverlap { leaf: 1 })
    );
    assert_eq!(check(&[leaf(1, 0)]), Err(UnitSignRefusal::ShortCover));
    assert_eq!(
        check(&[LEAF, LEAF]),
        Err(UnitSignRefusal::LeafOverlap { leaf: 1 })
    );
    assert_eq!(
        check(&[leaf(UNIT_SIGN_MAX_DEPTH + 1, 0)]),
        Err(UnitSignRefusal::LeafRange { leaf: 0 })
    );
    assert_eq!(
        check(&[leaf(1, 2)]),
        Err(UnitSignRefusal::LeafRange { leaf: 0 })
    );
    assert_eq!(
        check(&[leaf(0, u64::MAX)]),
        Err(UnitSignRefusal::LeafRange { leaf: 0 })
    );
    // The deepest leaves still compare exactly.
    let deep = UNIT_SIGN_MAX_DEPTH;
    let last = (1u64 << deep) - 1;
    let mut fine = vec![leaf(1, 0)];
    for d in 2..=deep {
        fine.push(leaf(d, (1 << d) - 2));
    }
    fine.push(leaf(deep, last));
    assert!(check(&fine).is_ok());
}

#[test]
fn leaf_count_cap_is_inclusive() {
    let factor = [1, 1];
    let depth = UNIT_SIGN_MAX_LEAVES.trailing_zeros();
    assert_eq!(1 << depth, UNIT_SIGN_MAX_LEAVES);
    let uniform: Vec<_> = (0..UNIT_SIGN_MAX_LEAVES as u64)
        .map(|i| leaf(depth, i))
        .collect();
    let cert = certificate(1, 0, 0, &[1], &factor, &uniform);
    assert!(verify_unit_sign(UnitSignClaim::Positive, &factor, &cert).is_ok());
    let mut over = uniform.clone();
    over.push(LEAF);
    let cert = certificate(1, 0, 0, &[1], &factor, &over);
    assert_eq!(
        verify_unit_sign(UnitSignClaim::Positive, &factor, &cert),
        Err(UnitSignRefusal::LeafCount)
    );
}

#[test]
fn leaf_sign_names_the_leaf_and_coefficient() {
    // h = (2u − 1)² + 1/16, scaled: 64u² − 64u + 17. Its controls on [0, 1] are
    // 17, −15, 17; on each half they are nonnegative.
    let factor = [17, -64, 64];
    let one = [LEAF];
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Positive,
            &factor,
            &certificate(1, 0, 0, &[1], &factor, &one)
        ),
        Err(UnitSignRefusal::LeafSign {
            leaf: 0,
            coefficient: 1
        })
    );
    let halves = [leaf(1, 0), leaf(1, 1)];
    assert!(
        verify_unit_sign(
            UnitSignClaim::Positive,
            &factor,
            &certificate(1, 0, 0, &[1], &factor, &halves)
        )
        .is_ok()
    );
    // h = (1 − u)(1 − 2u) has controls 1, −1, 0 on [0, 1]: the right end is checked before
    // the interior.
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Nonnegative,
            &[1, -3, 2],
            &certificate(1, 0, 0, &[1], &[1, -3, 2], &one)
        ),
        Err(UnitSignRefusal::LeafSign {
            leaf: 0,
            coefficient: 2
        })
    );
    // A zero at the right end fails the last control.
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Nonnegative,
            &[1, -1],
            &certificate(1, 0, 0, &[1], &[1, -1], &one)
        ),
        Err(UnitSignRefusal::LeafSign {
            leaf: 0,
            coefficient: 1
        })
    );
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Nonnegative,
            &[0, 1],
            &certificate(1, 0, 0, &[1], &[0, 1], &one)
        ),
        Err(UnitSignRefusal::LeafSign {
            leaf: 0,
            coefficient: 0
        })
    );
}

/// The controls with the exponent `2^(D(n − i))`, the coefficients of `2^(Dn) h(a + v / 2^D)`:
/// the wrong Taylor shift, kept to show that the regression below has teeth.
fn literal_shift_controls(factor: &[i128], depth: u32, index: u64) -> Vec<BigInt> {
    let n = factor.len() - 1;
    let a = BigInt::from(index);
    let q: Vec<BigInt> = (0..=n)
        .map(|i| {
            (i..=n)
                .map(|j| {
                    BigInt::from(factor[j])
                        * binomial(j, i)
                        * a.pow((j - i) as u32)
                        * (BigInt::from(1) << (depth as usize * (n - i)))
                })
                .sum()
        })
        .collect();
    (0..=n)
        .map(|k| (0..=k).map(|i| binomial(n - i, k - i) * &q[i]).sum())
        .collect()
}

#[test]
fn leaf_controls_follow_the_source_exponent() {
    // (8u − 5)(8u − 7) is negative on (5/8, 7/8). The literal exponent would pass both
    // halves; the kernel refuses the right half at its middle control 2·12 − 64 = −40.
    let factor = [35, -96, 64];
    for index in 0..2 {
        assert!(
            literal_shift_controls(&factor, 1, index)
                .iter()
                .all(|c| *c > BigInt::from(0))
        );
    }
    assert_eq!(closed_form_controls(&factor, 1, 1)[1], BigInt::from(-40));
    let halves = [leaf(1, 0), leaf(1, 1)];
    assert_eq!(
        verify_unit_sign(
            UnitSignClaim::Positive,
            &factor,
            &certificate(1, 0, 0, &[1], &factor, &halves)
        ),
        Err(UnitSignRefusal::LeafSign {
            leaf: 1,
            coefficient: 1
        })
    );
    assert_eq!(sign_at(&factor, 3, 4), Ordering::Less);
}

#[test]
fn refutation_checks_its_point() {
    assert_eq!(
        refute_unit_sign(UnitSignClaim::Nonnegative, &[-1], point(0, 0)),
        Err(UnitRefutationRefusal::PointRange)
    );
    assert_eq!(
        refute_unit_sign(UnitSignClaim::Nonnegative, &[-1], point(3, 2)),
        Err(UnitRefutationRefusal::PointRange)
    );
    assert_eq!(
        refute_unit_sign(
            UnitSignClaim::Nonnegative,
            &[1; UNIT_SIGN_COEFFICIENTS + 1],
            point(0, 1)
        ),
        Err(UnitRefutationRefusal::DegreeCap)
    );
    // Was `WidthCap`: den² = (2^64 − 1)² is exact, and u² ≥ 0 at u = 1 is no violation.
    assert_eq!(
        refute_unit_sign(
            UnitSignClaim::Nonnegative,
            &[0, 0, 1],
            point(u64::MAX, u64::MAX)
        ),
        Err(UnitRefutationRefusal::NoViolation)
    );
    // FirstContact at 1 refutes a nonzero end value of either sign.
    for p in [[1, 0], [-1, 0]] {
        assert!(refute_unit_sign(UnitSignClaim::FirstContact, &p, point(5, 5)).is_ok());
    }
    assert!(refute_unit_sign(UnitSignClaim::Positive, &[0, 1], point(0, 3)).is_ok());
    assert_eq!(
        refute_unit_sign(UnitSignClaim::Nonnegative, &[0, 1], point(0, 3)),
        Err(UnitRefutationRefusal::NoViolation)
    );
}

#[test]
fn producer_reports_its_caps() {
    assert_eq!(
        propose_leaves(&[1; UNIT_SIGN_COEFFICIENTS + 1], 8, &mut [LEAF; 4]),
        Err(LeafProposalFailure::DegreeCap)
    );
    let factor = [17, -64, 64];
    assert_eq!(
        propose_leaves(&factor, 8, &mut [LEAF; 1]),
        Err(LeafProposalFailure::LeafCap)
    );
    assert_eq!(
        propose_leaves(&factor, 0, &mut [LEAF; 4]),
        Err(LeafProposalFailure::DepthCap { leaf: LEAF })
    );
    // 2^100 (2u − 1)² fails on every leaf ending at 1/2. It outgrew i128 before depth 60
    // (`WidthCap`); the wide word reaches the depth cap on the last such leaf.
    assert_eq!(
        propose_leaves(&[1 << 100, -(1 << 102), 1 << 102], 60, &mut [LEAF; 256]),
        Err(LeafProposalFailure::DepthCap {
            leaf: leaf(60, (1 << 59) - 1)
        })
    );
}

// Properties.

fn small_poly(max_len: usize, bound: i128) -> impl Strategy<Value = Vec<i128>> {
    prop::collection::vec(-bound..=bound, 0..=max_len)
}

/// A factor positive on `[0, 1]`: `g² + m` with `m ≥ 1`, possibly nearly vanishing.
fn positive_factor() -> impl Strategy<Value = Vec<i128>> {
    (small_poly(3, 6), 1i128..=4).prop_map(|(g, m)| add(&mul(&g, &g), &[m]))
}

fn claim_inputs() -> impl Strategy<Value = (UnitSignClaim, usize, usize, Vec<i128>)> {
    prop_oneof![
        (0usize..=3, 0usize..=3, small_poly(3, 4)).prop_map(|(a, b, s)| (
            UnitSignClaim::Nonnegative,
            a,
            b,
            s
        )),
        (-5i128..=5)
            .prop_filter("nonzero", |c| *c != 0)
            .prop_map(|c| (UnitSignClaim::Positive, 0, 0, vec![c])),
        (1usize..=4, -5i128..=5)
            .prop_filter("nonzero", |(_, c)| *c != 0)
            .prop_map(|(b, c)| (UnitSignClaim::FirstContact, 0, b, vec![c])),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn constructed_certificates_are_accepted(
        (claim, alpha, beta, root) in claim_inputs(),
        factor in positive_factor(),
        k in 1u64..=5,
    ) {
        let leaves = leaves_for(&factor);
        // k p = u^α (1 − u)^β s² (k h) with p the product for h.
        let p = certified(alpha, beta, &root, &factor);
        let scaled = scale(&factor, k as i128);
        let cover = leaves_for(&scaled);
        prop_assert_eq!(&cover, &leaves);
        let cert = certificate(k, alpha, beta, &root, &scaled, &cover);
        let proof = verify_unit_sign(claim, &p, &cert);
        prop_assert_eq!(proof.map(|proof| proof.claim()), Ok(claim));
        prop_assert!(holds_on_grid(claim, &p));
    }

    #[test]
    fn accepted_certificates_are_sound(
        claim in prop_oneof![
            Just(UnitSignClaim::Nonnegative),
            Just(UnitSignClaim::Positive),
            Just(UnitSignClaim::FirstContact),
        ],
        alpha in 0usize..=2,
        beta in 0usize..=2,
        root in small_poly(2, 3),
        factor in small_poly(3, 9),
        k in 1u64..=3,
        noise in small_poly(4, 1),
        depth in 0u32..=3,
    ) {
        // Mostly honest products with a little noise and uniform leaves, so that both
        // acceptance and every refusal occur.
        let p = add(&certified(alpha, beta, &root, &factor), &noise);
        let leaves: Vec<_> = (0..1u64 << depth).map(|i| leaf(depth, i)).collect();
        let cert = certificate(k, alpha, beta, &root, &factor, &leaves);
        if let Ok(proof) = verify_unit_sign(claim, &p, &cert) {
            prop_assert_eq!(proof.claim(), claim);
            prop_assert!(holds_on_grid(claim, &p));
        }
        for x in [point(0, 1), point(1, 3), point(1, 2), point(5, 7), point(1, 1)] {
            if let Ok(refutation) = refute_unit_sign(claim, &p, x) {
                prop_assert!(!holds_at(claim, &p, x.numerator, x.denominator));
                prop_assert_eq!(refutation.point(), x);
                prop_assert!(verify_unit_sign(claim, &p, &cert).is_err());
            }
        }
    }

    #[test]
    fn perturbed_coefficients_break_the_identity(
        (claim, alpha, beta, root) in claim_inputs(),
        factor in positive_factor(),
        index in 0usize..12,
        delta in prop_oneof![-3i128..=-1, 1i128..=3],
    ) {
        let leaves = leaves_for(&factor);
        let mut p = certified(alpha, beta, &root, &factor);
        if index >= p.len() {
            p.resize(index + 1, 0);
        }
        p[index] += delta;
        let cert = certificate(1, alpha, beta, &root, &factor, &leaves);
        prop_assert_eq!(
            verify_unit_sign(claim, &p, &cert),
            Err(UnitSignRefusal::Identity { coefficient: index })
        );
    }

    #[test]
    fn tiling_defects_are_refused(
        factor in positive_factor(),
        depth in 1u32..=4,
        pick in any::<prop::sample::Index>(),
        defect in 0usize..3,
    ) {
        let leaves: Vec<_> = (0..1u64 << depth).map(|i| leaf(depth, i)).collect();
        let p = factor.clone();
        let cert = certificate(1, 0, 0, &[1], &factor, &leaves);
        prop_assume!(verify_unit_sign(UnitSignClaim::Positive, &p, &cert).is_ok());
        let i = pick.index(leaves.len() - 1);
        let mut broken = leaves.clone();
        let expected = match defect {
            0 => {
                broken.remove(i);
                UnitSignRefusal::LeafGap { leaf: i }
            }
            1 => {
                broken.insert(i + 1, leaves[i]);
                UnitSignRefusal::LeafOverlap { leaf: i + 1 }
            }
            _ => {
                broken.swap(i, i + 1);
                UnitSignRefusal::LeafGap { leaf: i }
            }
        };
        let cert = certificate(1, 0, 0, &[1], &factor, &broken);
        prop_assert_eq!(verify_unit_sign(UnitSignClaim::Positive, &p, &cert), Err(expected));
        broken = leaves.clone();
        broken.pop();
        let cert = certificate(1, 0, 0, &[1], &factor, &broken);
        prop_assert_eq!(
            verify_unit_sign(UnitSignClaim::Positive, &p, &cert),
            Err(UnitSignRefusal::ShortCover)
        );
    }

    #[test]
    fn leaf_controls_match_the_closed_form(
        factor in prop::collection::vec(-20i128..=20, 1..=6),
        depth in 0u32..=8,
        seed in any::<u64>(),
    ) {
        let index = seed % (1 << depth);
        let poly = kernel::load(&factor).unwrap();
        let degree = factor.len() - 1;
        let scale = kernel::pow2(depth).unwrap();
        let controls =
            kernel::leaf_controls(&poly, degree, kernel::word_from_u64(index), scale).unwrap();
        let expected = closed_form_controls(&factor, depth, index);
        for (k, value) in controls.iter().enumerate() {
            let want = expected.get(k).cloned().unwrap_or_default();
            prop_assert_eq!(word::big(*value), want);
        }
    }
}

#[test]
fn propose_leaves_with_checkpoint_matches_propose_leaves_and_stops_on_interrupt() {
    // 64u^2 - 64u + 17 = (2u - 1)^2 + 1/16 needs bisection into two halves.
    let factor = [17i128, -64, 64];
    let mut base = [LEAF; 8];
    let n_base = propose_leaves(&factor, 8, &mut base).expect("base cover");
    let mut checked = [LEAF; 8];
    let mut ticks = 0usize;
    let n_checked = propose_leaves_with_checkpoint(&factor, 8, &mut checked, || {
        ticks += 1;
        Ok::<(), &'static str>(())
    })
    .expect("no interrupt")
    .expect("checked cover");
    assert_eq!(n_base, n_checked);
    assert_eq!(&base[..n_base], &checked[..n_checked]);
    assert!(ticks >= n_base);

    let mut aborted = [LEAF; 8];
    let mut stop_ticks = 0usize;
    let res = propose_leaves_with_checkpoint(&factor, 8, &mut aborted, || {
        stop_ticks += 1;
        if stop_ticks >= 2 {
            Err("cancelled")
        } else {
            Ok(())
        }
    });
    assert_eq!(res, Err("cancelled"));
    assert_eq!(stop_ticks, 2);

    // Deterministic cross-thread rendezvous with bounded timeout: pause the worker at leaf
    // checkpoint #2, signal stop from the main thread, release it, and verify early exit.
    // A Drop guard notifies the condvar if the worker exits or panics early so the test
    // fails promptly instead of hanging.
    #[derive(Default)]
    struct Rendezvous {
        reached: bool,
        release: bool,
        exited: bool,
    }
    let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let sync = std::sync::Arc::new((
        std::sync::Mutex::new(Rendezvous::default()),
        std::sync::Condvar::new(),
    ));
    let worker_stop = std::sync::Arc::clone(&stop);
    let worker_sync = std::sync::Arc::clone(&sync);
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            struct ExitGuard(std::sync::Arc<(std::sync::Mutex<Rendezvous>, std::sync::Condvar)>);
            impl Drop for ExitGuard {
                fn drop(&mut self) {
                    let (lock, cvar) = &*self.0;
                    if let Ok(mut state) = lock.lock() {
                        state.exited = true;
                        cvar.notify_all();
                    }
                }
            }
            let _guard = ExitGuard(std::sync::Arc::clone(&worker_sync));
            let mut out = [LEAF; 64];
            let mut seen = 0usize;
            let outcome = propose_leaves_with_checkpoint(&factor, 16, &mut out, || {
                seen += 1;
                if seen == 2 {
                    let (lock, cvar) = &*worker_sync;
                    let mut state = lock.lock().expect("lock rendezvous");
                    state.reached = true;
                    cvar.notify_all();
                    let (state, timeout) = cvar
                        .wait_timeout_while(state, std::time::Duration::from_secs(5), |s| {
                            !s.release
                        })
                        .expect("wait release");
                    assert!(!timeout.timed_out(), "worker timed out waiting for release");
                    drop(state);
                }
                if worker_stop.load(std::sync::atomic::Ordering::Relaxed) {
                    Err("interrupted")
                } else {
                    Ok(())
                }
            });
            (outcome, seen)
        })
        .expect("spawn proposal worker");
    {
        let (lock, cvar) = &*sync;
        let state = lock.lock().expect("lock rendezvous");
        let (mut state, timeout) = cvar
            .wait_timeout_while(state, std::time::Duration::from_secs(5), |s| {
                !s.reached && !s.exited
            })
            .expect("wait checkpoint");
        assert!(
            !timeout.timed_out() && state.reached,
            "worker failed to reach checkpoint #2 before exiting"
        );
        stop.store(true, std::sync::atomic::Ordering::Relaxed);
        state.release = true;
        cvar.notify_all();
    }
    let (outcome, seen) = handle.join().expect("join proposal worker");
    assert_eq!(outcome, Err("interrupted"));
    assert_eq!(seen, 2);
}

mod bracket;
mod differential;
mod oracle;
mod weighted;
mod wide;
mod word;
