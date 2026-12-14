use super::*;

use UnitMultiplier::{Both, Left, One, Right};

fn term(multiplier: UnitMultiplier, weight: i128, square: &[i128]) -> UnitSquareTerm {
    UnitSquareTerm::new(multiplier, weight, square).expect("the square fits")
}

fn weighted<'a>(
    scale: i128,
    left_order: usize,
    right_order: usize,
    root: &'a [i128],
    offset: i128,
    terms: &'a [UnitSquareTerm],
) -> UnitWeightedCertificate<'a> {
    UnitWeightedCertificate {
        scale,
        left_order,
        right_order,
        root,
        offset,
        terms,
    }
}

/// `u^l (1 − u)^r` for a multiplier.
fn multiplier_poly(multiplier: UnitMultiplier) -> Vec<i128> {
    match multiplier {
        One => vec![1],
        Left => vec![0, 1],
        Right => vec![1, -1],
        Both => vec![0, 1, -1],
    }
}

/// `R = E + Σ weight · multiplier · F²`.
fn core_of(offset: i128, terms: &[UnitSquareTerm]) -> Vec<i128> {
    terms.iter().fold(vec![offset], |acc, t| {
        let square = mul(&t.square, &t.square);
        add(
            &acc,
            &scale(&mul(&multiplier_poly(t.multiplier), &square), t.weight),
        )
    })
}

/// `u^α (1 − u)^β S² R` for the certificate, without trailing zeros.
fn assembled(cert: &UnitWeightedCertificate) -> Vec<i128> {
    let mut p = certified(
        cert.left_order,
        cert.right_order,
        cert.root,
        &core_of(cert.offset, cert.terms),
    );
    while p.last() == Some(&0) {
        p.pop();
    }
    p
}

fn verify(
    claim: UnitSignClaim,
    p: &[i128],
    cert: &UnitWeightedCertificate,
) -> Result<UnitSignClaim, UnitWeightedRefusal> {
    verify_weighted_unit_sign(claim, p, cert).map(|proof| {
        assert!(core::ptr::eq(proof.polynomial(), p));
        proof.claim()
    })
}

const CLAIMS: [UnitSignClaim; 3] = [
    UnitSignClaim::Nonnegative,
    UnitSignClaim::Positive,
    UnitSignClaim::FirstContact,
];

#[test]
fn wrapping_identity_attack_is_refused() {
    // The audit's 16-bit attack at 128 bits: p = −1, E = 2^64 and one term
    // (2^64 − 1)(2^64 + 1)². The true right side is 2^192 + 2^128 − 1; modulo 2^128 it is
    // −1 = K p, which a wrapping verifier would accept as `−1 ≥ 0`.
    let h = 1i128 << 64;
    let terms = [term(One, h - 1, &[h + 1])];
    let wrapped = (h + 1)
        .wrapping_mul(h + 1)
        .wrapping_mul(h - 1)
        .wrapping_add(h);
    assert_eq!(wrapped, -1);
    // The 128-bit word refused the square with `WidthCap { Term 0 }`; the wide word holds the
    // true right side and the identity fails at the constant term.
    assert_eq!(
        verify(
            UnitSignClaim::Nonnegative,
            &[-1],
            &weighted(1, 0, 0, &[1], h, &terms)
        ),
        Err(UnitWeightedRefusal::Identity { coefficient: 0 })
    );
}

/// The largest `k` for which `4^k (3u − 1)² + 1` has `i128` coefficients; its one-square
/// certificate is accepted up to it.
const NEAR_ZERO_LARGEST: u32 = 61;

#[test]
fn near_double_zero_has_a_one_square_certificate() {
    // 4^k (3u − 1)² + 1 with E = 1 and the square 3u − 1 of weight 4^k, against k + 2
    // Bernstein leaves. The widest integer is the top coefficient 9 · 4^k.
    let square = [-1, 3];
    for k in 0..=NEAR_ZERO_LARGEST {
        let weight = 1i128 << (2 * k);
        let terms = [term(One, weight, &square)];
        let p = add(&scale(&[1, -6, 9], weight), &[1]);
        let cert = weighted(1, 0, 0, &[1], 1, &terms);
        assert_eq!(assembled(&cert), p);
        for claim in [UnitSignClaim::Nonnegative, UnitSignClaim::Positive] {
            assert_eq!(verify(claim, &p, &cert), Ok(claim), "k = {k}");
        }
    }
    // At k = 62 the top coefficient 9 · 4^62 of the polynomial leaves i128, so no slice holds
    // it. The term itself is exact in the wide word (the 128-bit word refused it with
    // `WidthCap { Term 0 }`), and any i128 slice, here p = 1, fails the identity.
    let weight = 1i128 << (2 * (NEAR_ZERO_LARGEST + 1));
    assert_eq!(weight.checked_mul(9), None);
    let terms = [term(One, weight, &square)];
    assert_eq!(
        verify(
            UnitSignClaim::Positive,
            &[1],
            &weighted(1, 0, 0, &[1], 1, &terms)
        ),
        Err(UnitWeightedRefusal::Identity { coefficient: 0 })
    );
}

#[test]
fn one_plus_u_squared_takes_two_squares() {
    // One rational square per block cannot write 1 + u² (its ratio would be −1 ± √2); the
    // two squares 1² + u², or the offset 1 and u², can.
    let p = [1, 0, 1];
    let two = [term(One, 1, &[1]), term(One, 1, &[0, 1])];
    let cert = weighted(1, 0, 0, &[1], 0, &two);
    assert_eq!(assembled(&cert), p);
    assert_eq!(
        verify(UnitSignClaim::Nonnegative, &p, &cert),
        Ok(UnitSignClaim::Nonnegative)
    );
    // Positive needs E > 0 even though R = 1 + u² is positive.
    assert_eq!(
        verify(UnitSignClaim::Positive, &p, &cert),
        Err(UnitWeightedRefusal::Offset)
    );
    let one = [term(One, 1, &[0, 1])];
    assert_eq!(
        verify(
            UnitSignClaim::Positive,
            &p,
            &weighted(1, 0, 0, &[1], 1, &one)
        ),
        Ok(UnitSignClaim::Positive)
    );
}

#[test]
fn endpoint_family_is_short_with_its_wrapper() {
    // u (1 − u)^(2m): the wrapper states both endpoint orders with no square at all; the
    // flat form needs the square (1 − u)^m with m + 1 nonzero coefficients.
    for m in 0..=15usize {
        let wrapper = weighted(1, 1, 2 * m, &[1], 1, &[]);
        let p = assembled(&wrapper);
        assert_eq!(p, certified(1, 2 * m, &[1], &[1]));
        assert_eq!(
            verify(UnitSignClaim::Nonnegative, &p, &wrapper),
            Ok(UnitSignClaim::Nonnegative)
        );
        let flat = (0..m).fold(vec![1], |acc, _| mul(&acc, &[1, -1]));
        let terms = [term(Left, 1, &flat)];
        let cert = weighted(1, 0, 0, &[1], 0, &terms);
        assert_eq!(assembled(&cert), p);
        assert_eq!(
            verify(UnitSignClaim::Nonnegative, &p, &cert),
            Ok(UnitSignClaim::Nonnegative)
        );
        // u vanishes at 0, so neither strict claim has a certificate.
        assert_eq!(
            verify(UnitSignClaim::Positive, &p, &wrapper),
            Err(UnitWeightedRefusal::ClaimShape {
                shape: UnitSignShape::LeftOrder
            })
        );
    }
}

#[test]
fn first_contact_states_the_exact_order_at_one() {
    // (1 − u)² (2 + u) with R = 1 + 2u + (1 − u) = 2 + u, positive at 1 (the audit's T6).
    let p = [2, -3, 0, 1];
    let terms = [term(Left, 2, &[1]), term(Right, 1, &[1])];
    let cert = weighted(1, 0, 2, &[1], 1, &terms);
    assert_eq!(assembled(&cert), p);
    assert_eq!(
        verify(UnitSignClaim::FirstContact, &p, &cert),
        Ok(UnitSignClaim::FirstContact)
    );
    for beta in [1, 3] {
        assert!(matches!(
            verify(
                UnitSignClaim::FirstContact,
                &p,
                &weighted(1, 0, beta, &[1], 1, &terms)
            ),
            Err(UnitWeightedRefusal::Identity { .. })
        ));
    }
    assert_eq!(
        verify(UnitSignClaim::Positive, &p, &cert),
        Err(UnitWeightedRefusal::ClaimShape {
            shape: UnitSignShape::RightOrder
        })
    );
}

#[test]
fn zero_root_is_refused_on_every_claim() {
    // Both Lean weighted languages require S ≠ 0. A zero S would certify the zero polynomial
    // whatever E and the terms are; it is refused before the offset is read.
    let terms = [term(Both, 3, &[1, 2])];
    for root in [
        &[][..],
        &[0][..],
        &[0, 0][..],
        &[0; UNIT_SIGN_COEFFICIENTS][..],
    ] {
        for claim in CLAIMS {
            let beta = usize::from(claim == UnitSignClaim::FirstContact);
            assert_eq!(
                verify(claim, &[], &weighted(5, 0, beta, root, -7, &terms)),
                Err(UnitWeightedRefusal::ClaimShape {
                    shape: UnitSignShape::Root
                })
            );
        }
    }
    // A zero S beyond the coefficient cap meets the cap, not the zero scan.
    assert_eq!(
        verify(
            UnitSignClaim::Nonnegative,
            &[],
            &weighted(5, 0, 0, &[0; UNIT_SIGN_COEFFICIENTS + 1], 0, &terms)
        ),
        Err(UnitWeightedRefusal::DegreeCap {
            operand: UnitWeightedOperand::Root
        })
    );
    // A nonzero coefficient anywhere passes the shape check of `Nonnegative`.
    assert_eq!(
        verify(
            UnitSignClaim::Nonnegative,
            &[],
            &weighted(5, 0, 0, &[0, 0, 1], -7, &terms)
        ),
        Err(UnitWeightedRefusal::Offset)
    );
}

#[test]
fn zero_polynomial_is_only_nonnegative() {
    // S = 1, E = 0 and no terms certify the zero polynomial.
    for zero in [&[][..], &[0][..], &[0; UNIT_SIGN_COEFFICIENTS][..]] {
        for k in [1, 5] {
            assert_eq!(
                verify(
                    UnitSignClaim::Nonnegative,
                    zero,
                    &weighted(k, 0, 0, &[1], 0, &[])
                ),
                Ok(UnitSignClaim::Nonnegative)
            );
        }
        // A nonzero constant root forces R = 0, which E > 0 forbids.
        for claim in [UnitSignClaim::Positive, UnitSignClaim::FirstContact] {
            let beta = usize::from(claim == UnitSignClaim::FirstContact);
            assert_eq!(
                verify(claim, zero, &weighted(1, 0, beta, &[1], 1, &[])),
                Err(UnitWeightedRefusal::Identity { coefficient: 0 })
            );
        }
    }
}

// The audit's false-claim certificates F1 to F10 and its true edge cases T1 to T7. Its even
// form maps to the multipliers 1 and u(1 − u), its odd form to u and 1 − u.

#[test]
fn audit_false_claims_are_refused() {
    let shape = |shape| Err(UnitWeightedRefusal::ClaimShape { shape });
    // F1: (3u − 1)² is not positive; a nonconstant S is refused for the strict claim.
    assert_eq!(
        verify(
            UnitSignClaim::Positive,
            &[1, -6, 9],
            &weighted(1, 0, 0, &[-1, 3], 1, &[])
        ),
        shape(UnitSignShape::Root)
    );
    // F2 and F8: u (1 − u) with α = 1 is no first contact.
    assert_eq!(
        verify(
            UnitSignClaim::FirstContact,
            &[0, 1, -1],
            &weighted(1, 1, 1, &[1], 1, &[])
        ),
        shape(UnitSignShape::LeftOrder)
    );
    // F3 and F4: K = −1 and K = 0.
    assert_eq!(
        verify(
            UnitSignClaim::Nonnegative,
            &[-1],
            &weighted(-1, 0, 0, &[1], 1, &[])
        ),
        Err(UnitWeightedRefusal::Scale)
    );
    assert_eq!(
        verify(
            UnitSignClaim::Nonnegative,
            &[-1, 2],
            &weighted(0, 0, 0, &[1], 0, &[])
        ),
        Err(UnitWeightedRefusal::Scale)
    );
    // F5: (1 − u)² with E = 0 is no positivity certificate.
    let falling = [term(One, 1, &[1, -1])];
    assert_eq!(
        verify(
            UnitSignClaim::Positive,
            &[1, -2, 1],
            &weighted(1, 0, 0, &[1], 0, &falling)
        ),
        Err(UnitWeightedRefusal::Offset)
    );
    // F6: S = 0 on 1 − 2u, refused by its shape before the identity, which would also fail.
    assert_eq!(
        verify(
            UnitSignClaim::Nonnegative,
            &[1, -2],
            &weighted(1, 0, 0, &[0], 0, &[])
        ),
        Err(UnitWeightedRefusal::ClaimShape {
            shape: UnitSignShape::Root
        })
    );
    // F7: (1 − u)² + u (1 − u) = 1 − u, not 1 − 2u.
    let padded = [term(One, 1, &[1, -1]), term(Both, 1, &[1])];
    assert_eq!(
        verify(
            UnitSignClaim::Nonnegative,
            &[1, -2],
            &weighted(1, 0, 0, &[1], 0, &padded)
        ),
        Err(UnitWeightedRefusal::Identity { coefficient: 1 })
    );
    // F9: the zero polynomial is not positive.
    assert_eq!(
        verify(
            UnitSignClaim::Positive,
            &[0],
            &weighted(1, 0, 0, &[1], 1, &[])
        ),
        Err(UnitWeightedRefusal::Identity { coefficient: 0 })
    );
    // F10: β = 2^70 exceeds usize; the largest β is refused before any power is formed.
    assert_eq!(
        verify(
            UnitSignClaim::Nonnegative,
            &[1],
            &weighted(1, 0, usize::MAX, &[1], 1, &[])
        ),
        Err(UnitWeightedRefusal::ProductDegreeCap)
    );
}

#[test]
fn audit_true_edge_cases_are_accepted() {
    let accepted = |claim, p: &[i128], cert: UnitWeightedCertificate| {
        let mut trimmed = p.to_vec();
        while trimmed.last() == Some(&0) {
            trimmed.pop();
        }
        assert_eq!(assembled(&cert), trimmed);
        verify(claim, p, &cert)
    };
    // T1: the zero polynomial with K = 5 and S = 2.
    assert_eq!(
        accepted(
            UnitSignClaim::Nonnegative,
            &[0, 0],
            weighted(5, 0, 0, &[2], 0, &[])
        ),
        Ok(UnitSignClaim::Nonnegative)
    );
    // T2: trailing zeros everywhere, 1 + u = 2u + (1 − u).
    let odd = [term(Left, 2, &[1, 0]), term(Right, 1, &[1])];
    assert_eq!(
        accepted(
            UnitSignClaim::Nonnegative,
            &[1, 1, 0],
            weighted(1, 0, 0, &[1, 0], 0, &odd)
        ),
        Ok(UnitSignClaim::Nonnegative)
    );
    // T3 and T4: a zero square and a zero weight add nothing.
    let zero_square = [term(Both, 5, &[0])];
    let zero_weight = [term(One, 0, &[7])];
    for terms in [&zero_square[..], &zero_weight[..]] {
        assert_eq!(
            accepted(
                UnitSignClaim::Positive,
                &[3],
                weighted(1, 0, 0, &[1], 3, terms)
            ),
            Ok(UnitSignClaim::Positive)
        );
    }
    // T5: 2 + u = 1 + 2u + (1 − u).
    let constants = [term(Left, 2, &[1]), term(Right, 1, &[1])];
    assert_eq!(
        accepted(
            UnitSignClaim::Positive,
            &[2, 1],
            weighted(1, 0, 0, &[1], 1, &constants)
        ),
        Ok(UnitSignClaim::Positive)
    );
    // T6 is `first_contact_states_the_exact_order_at_one`. T7: 2 (3u − 1)², nonnegative
    // with E > 0 and a nonconstant S.
    assert_eq!(
        accepted(
            UnitSignClaim::Nonnegative,
            &[2, -12, 18],
            weighted(1, 0, 0, &[-1, 3], 2, &[])
        ),
        Ok(UnitSignClaim::Nonnegative)
    );
}

#[test]
fn multipliers_are_their_polynomials() {
    // Each multiplier alone, with F = 1 and weight 1; the other three break the identity.
    let all = [One, Left, Right, Both];
    for m in all {
        let p = multiplier_poly(m);
        let terms = [term(m, 1, &[1])];
        assert_eq!(
            verify(
                UnitSignClaim::Nonnegative,
                &p,
                &weighted(1, 0, 0, &[1], 0, &terms)
            ),
            Ok(UnitSignClaim::Nonnegative)
        );
        for other in all.into_iter().filter(|o| *o != m) {
            let terms = [term(other, 1, &[1])];
            assert!(matches!(
                verify(
                    UnitSignClaim::Nonnegative,
                    &p,
                    &weighted(1, 0, 0, &[1], 0, &terms)
                ),
                Err(UnitWeightedRefusal::Identity { .. })
            ));
        }
    }
}

#[test]
fn shapes_follow_the_claim() {
    let shape = |claim, alpha, beta, root: &[i128]| {
        let cert = weighted(1, alpha, beta, root, 1, &[]);
        verify(claim, &assembled(&cert), &cert)
    };
    let refused = |shape| Err(UnitWeightedRefusal::ClaimShape { shape });
    assert_eq!(
        shape(UnitSignClaim::Positive, 0, 0, &[2]),
        Ok(UnitSignClaim::Positive)
    );
    assert_eq!(
        shape(UnitSignClaim::Positive, 1, 0, &[1]),
        refused(UnitSignShape::LeftOrder)
    );
    assert_eq!(
        shape(UnitSignClaim::Positive, 0, 1, &[1]),
        refused(UnitSignShape::RightOrder)
    );
    for root in [&[][..], &[0][..], &[1, 0][..]] {
        assert_eq!(
            shape(UnitSignClaim::Positive, 0, 0, root),
            refused(UnitSignShape::Root)
        );
        assert_eq!(
            shape(UnitSignClaim::FirstContact, 0, 1, root),
            refused(UnitSignShape::Root)
        );
    }
    assert_eq!(
        shape(UnitSignClaim::FirstContact, 0, 3, &[-1]),
        Ok(UnitSignClaim::FirstContact)
    );
    assert_eq!(
        shape(UnitSignClaim::FirstContact, 1, 1, &[1]),
        refused(UnitSignShape::LeftOrder)
    );
    assert_eq!(
        shape(UnitSignClaim::FirstContact, 0, 0, &[1]),
        refused(UnitSignShape::RightOrder)
    );
    assert_eq!(
        shape(UnitSignClaim::Nonnegative, 2, 3, &[1, 1]),
        Ok(UnitSignClaim::Nonnegative)
    );
}

#[test]
fn refusals_follow_the_documented_order() {
    let one = [term(One, 1, &[1])];
    let p = [2];
    let check = |claim, p: &[i128], cert: UnitWeightedCertificate| verify(claim, p, &cert);
    // Shape before offset, offset before caps.
    assert_eq!(
        check(
            UnitSignClaim::Positive,
            &p,
            weighted(0, 1, 0, &[1], -1, &one)
        ),
        Err(UnitWeightedRefusal::ClaimShape {
            shape: UnitSignShape::LeftOrder
        })
    );
    let long = [1; UNIT_SIGN_COEFFICIENTS + 1];
    for claim in CLAIMS {
        let beta = usize::from(claim == UnitSignClaim::FirstContact);
        assert_eq!(
            check(claim, &long, weighted(1, 0, beta, &[1], -1, &one)),
            Err(UnitWeightedRefusal::Offset)
        );
    }
    for claim in [UnitSignClaim::Positive, UnitSignClaim::FirstContact] {
        let beta = usize::from(claim == UnitSignClaim::FirstContact);
        assert_eq!(
            check(claim, &p, weighted(1, 0, beta, &[1], 0, &one)),
            Err(UnitWeightedRefusal::Offset)
        );
    }
    let degree_cap = |operand| Err(UnitWeightedRefusal::DegreeCap { operand });
    assert_eq!(
        check(
            UnitSignClaim::Nonnegative,
            &long,
            weighted(0, 0, 0, &long, 0, &one)
        ),
        degree_cap(UnitWeightedOperand::Polynomial)
    );
    assert_eq!(
        check(
            UnitSignClaim::Nonnegative,
            &p,
            weighted(0, 0, 0, &long, 0, &one)
        ),
        degree_cap(UnitWeightedOperand::Root)
    );
    // The term cap is inclusive; weights are checked in order, before the scale.
    let many = vec![term(One, 0, &[1]); UNIT_SIGN_MAX_TERMS + 1];
    assert_eq!(
        check(
            UnitSignClaim::Nonnegative,
            &p,
            weighted(0, 0, 0, &[1], 2, &many)
        ),
        Err(UnitWeightedRefusal::TermCount)
    );
    assert_eq!(
        check(
            UnitSignClaim::Nonnegative,
            &p,
            weighted(1, 0, 0, &[1], 2, &many[..UNIT_SIGN_MAX_TERMS])
        ),
        Ok(UnitSignClaim::Nonnegative)
    );
    let signs = [term(One, 1, &[1]), term(One, -1, &[1]), term(One, -2, &[1])];
    assert_eq!(
        check(
            UnitSignClaim::Nonnegative,
            &p,
            weighted(0, 0, 0, &[1], 2, &signs)
        ),
        Err(UnitWeightedRefusal::Weight { term: 1 })
    );
    assert_eq!(
        check(
            UnitSignClaim::Nonnegative,
            &p,
            weighted(0, 0, 0, &[1], 2, &[])
        ),
        Err(UnitWeightedRefusal::Scale)
    );
    // Degree 32 fits exactly: u^30 (1 − u) F² with deg F = 0 and the multiplier u. One more
    // order, deg S = 1 with 2 deg F + 2 = 32, or 2 deg F = 34 do not.
    let left = [term(Left, 1, &[1])];
    let fits = weighted(1, 30, 1, &[1], 0, &left);
    let top = assembled(&fits);
    assert_eq!(top.len(), UNIT_SIGN_COEFFICIENTS);
    assert_eq!(
        check(UnitSignClaim::Nonnegative, &top, fits),
        Ok(UnitSignClaim::Nonnegative)
    );
    let mut defect = top.clone();
    defect[32] += 1;
    assert_eq!(
        check(UnitSignClaim::Nonnegative, &defect, fits),
        Err(UnitWeightedRefusal::Identity { coefficient: 32 })
    );
    for cert in [
        weighted(1, 31, 1, &[1], 0, &left),
        weighted(1, 30, 2, &[1], 0, &left),
        weighted(1, 0, 0, &[1, 1], 0, &[term(Both, 1, &[1; 16])]),
        weighted(1, 0, 0, &[1], 0, &[term(One, 1, &[1; 18])]),
        weighted(1, 33, 0, &[1], 0, &[]),
    ] {
        assert_eq!(
            check(UnitSignClaim::Nonnegative, &p, cert),
            Err(UnitWeightedRefusal::ProductDegreeCap)
        );
    }
    // The bound is taken before expansion: R = 1 + u^32 + u (1 − u) u^30 = 1 + u^31, and
    // (1 − u) R has degree 32, but the bound is 1 + 32.
    let mut sixteen = [0; 17];
    sixteen[16] = 1;
    let mut fifteen = [0; 16];
    fifteen[15] = 1;
    let cancelling = [term(One, 1, &sixteen), term(Both, 1, &fifteen)];
    let cancelled = weighted(1, 0, 1, &[1], 1, &cancelling);
    let product = assembled(&cancelled);
    assert_eq!(product.len(), UNIT_SIGN_COEFFICIENTS);
    assert_eq!(
        check(UnitSignClaim::Nonnegative, &product, cancelled),
        Err(UnitWeightedRefusal::ProductDegreeCap)
    );
    // A zero square of formal length 16 has degree 0 and fits.
    assert_eq!(
        check(
            UnitSignClaim::Nonnegative,
            &p,
            weighted(1, 0, 0, &[1, 1], 2, &[term(Both, 1, &[0; 16])])
        ),
        Err(UnitWeightedRefusal::Identity { coefficient: 1 })
    );
}

#[test]
fn the_scale_is_a_full_word() {
    // K = 2^64 exceeds u64: 2^64 (1 + u²) = 2^64 + 2^64 u².
    let k = 1i128 << 64;
    let terms = [term(One, k, &[0, 1])];
    assert_eq!(
        verify(
            UnitSignClaim::Positive,
            &[1, 0, 1],
            &weighted(k, 0, 0, &[1], k, &terms)
        ),
        Ok(UnitSignClaim::Positive)
    );
    assert_eq!(
        verify(
            UnitSignClaim::Positive,
            &[1, 0, 1],
            &weighted(k + 1, 0, 0, &[1], k, &terms)
        ),
        Err(UnitWeightedRefusal::Identity { coefficient: 0 })
    );
    // The largest scale: K · 1 = E = i128::MAX.
    assert_eq!(
        verify(
            UnitSignClaim::Positive,
            &[1],
            &weighted(i128::MAX, 0, 0, &[1], i128::MAX, &[])
        ),
        Ok(UnitSignClaim::Positive)
    );
}

#[test]
fn squares_are_padded_to_the_capacity() {
    let padded = UnitSquareTerm::new(Both, 2, &[3, 4]).unwrap();
    assert_eq!((padded.multiplier, padded.weight), (Both, 2));
    assert_eq!(&padded.square[..2], &[3, 4]);
    assert!(padded.square[2..].iter().all(|c| *c == 0));
    assert!(UnitSquareTerm::new(One, 1, &[1; UNIT_SIGN_COEFFICIENTS]).is_some());
    assert_eq!(
        UnitSquareTerm::new(One, 1, &[1; UNIT_SIGN_COEFFICIENTS + 1]),
        None
    );
}

#[test]
fn former_width_pins_reach_their_checks() {
    // Each input refused with `WidthCap` by the 128-bit word now meets the check behind it.
    let identity = Err(UnitWeightedRefusal::Identity { coefficient: 0 });
    // Was `WidthCap { Scaled }`: 2 · i128::MAX is exact, and differs from R = E = 0.
    assert_eq!(
        verify(
            UnitSignClaim::Nonnegative,
            &[i128::MAX],
            &weighted(2, 0, 0, &[1], 0, &[])
        ),
        identity
    );
    // Was `WidthCap { Term 1 }`: i128::MAX + 1 is exact, and differs from k p = 0.
    let terms = [term(One, i128::MAX, &[1]), term(One, 1, &[1])];
    assert_eq!(
        verify(
            UnitSignClaim::Nonnegative,
            &[0],
            &weighted(1, 0, 0, &[1], 0, &terms)
        ),
        identity
    );
    // Was `WidthCap { Product }`: S² R = 2^128 is exact, and differs from k p = 0.
    let big = [1i128 << 64];
    assert_eq!(
        verify(
            UnitSignClaim::Nonnegative,
            &[0],
            &weighted(1, 0, 0, &big, 1, &[])
        ),
        identity
    );
}

#[test]
fn identities_past_the_former_word_are_accepted() {
    // K p = 2^64 (2^64 + 1) and R = 2^64 + 1 · (2^64)², both 2^128 + 2^64, past the 128-bit
    // word: the oracle refuses with `WidthCap`, the wide word accepts the identity.
    let h = 1i128 << 64;
    let terms = [term(One, 1, &[h])];
    let cert = weighted(h, 0, 0, &[1], h, &terms);
    let p = [h + 1];
    assert_eq!(
        verify(UnitSignClaim::Positive, &p, &cert),
        Ok(UnitSignClaim::Positive)
    );
    assert!(matches!(
        oracle::verify_weighted_unit_sign(UnitSignClaim::Positive, &p, &cert),
        Err(UnitWeightedRefusal::WidthCap { .. })
    ));
    // One more in the constant coefficient breaks the identity there.
    assert_eq!(
        verify(UnitSignClaim::Positive, &[h + 2], &cert),
        Err(UnitWeightedRefusal::Identity { coefficient: 0 })
    );
}

/// Random terms with nonnegative weights.
fn terms_strategy() -> impl Strategy<Value = Vec<UnitSquareTerm>> {
    let multiplier = prop_oneof![Just(One), Just(Left), Just(Right), Just(Both)];
    prop::collection::vec((multiplier, 0i128..=6, small_poly(3, 5)), 0..=4)
        .prop_map(|terms| terms.into_iter().map(|(m, w, f)| term(m, w, &f)).collect())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn assembled_certificates_are_accepted(
        (claim, alpha, beta, root) in claim_inputs(),
        terms in terms_strategy(),
        offset in 1i128..=5,
        k in 1i128..=4,
        index in 0usize..20,
        delta in prop_oneof![-3i128..=-1, 1i128..=3],
    ) {
        // p is the product for (E, weights); the certificate scales both by K.
        let plain = weighted(1, alpha, beta, &root, offset, &terms);
        let p = assembled(&plain);
        let scaled: Vec<_> = terms
            .iter()
            .map(|t| UnitSquareTerm { weight: t.weight * k, ..*t })
            .collect();
        let cert = weighted(k, alpha, beta, &root, offset * k, &scaled);
        if root.iter().all(|c| *c == 0) {
            // Only `Nonnegative` draws a zero root, which every claim refuses.
            prop_assert_eq!(
                verify(claim, &p, &cert),
                Err(UnitWeightedRefusal::ClaimShape { shape: UnitSignShape::Root })
            );
            return Ok(());
        }
        prop_assert_eq!(verify(claim, &p, &cert), Ok(claim));
        prop_assert!(holds_on_grid(claim, &p));
        // One coefficient off breaks the identity there.
        let mut broken = p.clone();
        if index >= broken.len() {
            broken.resize(index + 1, 0);
        }
        broken[index] += delta;
        prop_assert_eq!(
            verify(claim, &broken, &cert),
            Err(UnitWeightedRefusal::Identity { coefficient: index })
        );
        // A flipped weight is refused before any arithmetic.
        if let Some(i) = scaled.iter().position(|t| t.weight > 0) {
            let mut flipped = scaled.clone();
            flipped[i].weight = -flipped[i].weight;
            let cert = weighted(k, alpha, beta, &root, offset * k, &flipped);
            prop_assert_eq!(
                verify(claim, &p, &cert),
                Err(UnitWeightedRefusal::Weight { term: i })
            );
        }
    }

    #[test]
    fn accepted_weighted_certificates_are_sound(
        claim in prop_oneof![
            Just(UnitSignClaim::Nonnegative),
            Just(UnitSignClaim::Positive),
            Just(UnitSignClaim::FirstContact),
        ],
        alpha in 0usize..=2,
        beta in 0usize..=2,
        root in small_poly(2, 3),
        offset in -1i128..=3,
        terms in terms_strategy(),
        k in 1i128..=3,
        noise in small_poly(4, 1),
    ) {
        // Mostly honest products with a little noise, so that acceptance and every refusal
        // occur.
        let cert = weighted(k, alpha, beta, &root, offset, &terms);
        let p = add(&scale(&assembled(&cert), 1), &noise);
        if verify(claim, &p, &cert).is_ok() {
            prop_assert!(holds_on_grid(claim, &p));
        }
    }
}
