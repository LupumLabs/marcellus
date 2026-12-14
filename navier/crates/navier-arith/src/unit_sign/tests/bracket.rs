use super::*;

const CLAIMS: [UnitBracketClaim; 2] = [UnitBracketClaim::Positive, UnitBracketClaim::FirstContact];

fn bracket<'a>(
    scale: u64,
    divisor: &'a [i128],
    cofactor: &'a [i128],
    low: UnitPoint,
    high: UnitPoint,
) -> UnitSignBracket<'a> {
    UnitSignBracket {
        scale,
        divisor,
        cofactor,
        low,
        high,
    }
}

/// Every check passes for both claims, and the token records the claim, the ends and the
/// slice.
fn assert_refutes(p: &[i128], evidence: &UnitSignBracket) {
    for claim in CLAIMS {
        let refutation = refute_unit_sign_bracket(claim, p, evidence).unwrap();
        assert_eq!(refutation.claim(), claim.claim());
        assert_eq!(refutation.low(), evidence.low);
        assert_eq!(refutation.high(), evidence.high);
        assert!(core::ptr::eq(refutation.polynomial(), p));
    }
}

fn refusal(p: &[i128], evidence: &UnitSignBracket) -> UnitBracketRefusal {
    let refused = refute_unit_sign_bracket(UnitBracketClaim::Positive, p, evidence).unwrap_err();
    assert_eq!(
        refute_unit_sign_bracket(UnitBracketClaim::FirstContact, p, evidence),
        Err(refused)
    );
    refused
}

/// No point of the grids `i / 96` and `i / 7` refutes the claim.
fn no_grid_point_refutes(claim: UnitSignClaim, p: &[i128]) -> bool {
    let quiet =
        |x: UnitPoint| refute_unit_sign(claim, p, x) == Err(UnitRefutationRefusal::NoViolation);
    (0..=96).all(|i| quiet(point(i, 96))) && (0..=7).all(|i| quiet(point(i, 7)))
}

#[test]
fn irrational_double_zeros_are_bracketed_by_their_divisors() {
    // 2u² − 1 vanishes at √2 / 2, and (3u − 1)² − 2 at (1 + √2) / 3; both change sign on
    // [0, 1]. Their squares are positive at every rational, so no point refutes them.
    for f in [vec![-1, 0, 2], vec![-1, -6, 9]] {
        assert_eq!(sign_at(&f, 0, 1), Ordering::Less);
        assert_eq!(sign_at(&f, 1, 1), Ordering::Greater);
        let p = mul(&f, &f);
        assert!(no_grid_point_refutes(UnitSignClaim::Positive, &p));
        assert_refutes(&p, &bracket(1, &f, &f, point(0, 1), point(1, 1)));
        // (1 − u) f² is a first contact everywhere but at the irrational zero of f.
        let g = mul(&[1, -1], &f);
        let contact = mul(&f, &g);
        assert!(no_grid_point_refutes(UnitSignClaim::FirstContact, &contact));
        assert_refutes(&contact, &bracket(1, &f, &g, point(0, 1), point(1, 1)));
    }
}

#[test]
fn cluster_brackets_need_fine_ends() {
    // s_q = (qu − 2)² − 2 has zeros (2 ± √2) / q. Every bracket of s_q² has an end of
    // denominator above q / 4; the ends 0 and 1 see s_q > 0 at both.
    for q in [4i128, 8, 16, 64] {
        let s = vec![2, -4 * q, q * q];
        let p = mul(&s, &s);
        let q = q as u64;
        assert_refutes(&p, &bracket(1, &s, &s, point(0, 1), point(1, q)));
        assert_eq!(
            refusal(&p, &bracket(1, &s, &s, point(0, 1), point(1, 1))),
            UnitBracketRefusal::SameSign
        );
        assert!(no_grid_point_refutes(UnitSignClaim::Positive, &p));
    }
}

#[test]
fn a_bracketed_root_can_be_a_double_zero_of_a_nonnegative_polynomial() {
    // (2u − 1)² is nonnegative and not positive; its divisor 2u − 1 brackets 1/2. A bracket
    // never refutes Nonnegative, which is why UnitBracketClaim has no such variant.
    let f = [-1, 2];
    let p = mul(&f, &f);
    assert_refutes(&p, &bracket(1, &f, &f, point(0, 1), point(1, 1)));
    assert_refutes(&p, &bracket(1, &f, &f, point(1, 3), point(2, 3)));
    let leaves = [LEAF];
    assert!(
        verify_unit_sign(
            UnitSignClaim::Nonnegative,
            &p,
            &certificate(1, 0, 0, &f, &[1], &leaves)
        )
        .is_ok()
    );
}

#[test]
fn the_scale_clears_a_content() {
    // 3 (2u² − 1)² = (6u² − 3)(2u² − 1).
    let f = [-1, 0, 2];
    let p = mul(&f, &f);
    let tripled = scale(&f, 3);
    assert_refutes(&p, &bracket(3, &tripled, &f, point(0, 1), point(1, 1)));
    assert_eq!(
        refusal(&p, &bracket(2, &tripled, &f, point(0, 1), point(1, 1))),
        UnitBracketRefusal::Identity { coefficient: 0 }
    );
}

#[test]
fn literal_shift_exponent_regression_is_bracketed() {
    // (8u − 5)(8u − 7) is negative between its zeros 5/8 and 7/8.
    let f = [-5, 8];
    let g = [-7, 8];
    let p = mul(&f, &g);
    assert_refutes(&p, &bracket(1, &f, &g, point(1, 2), point(3, 4)));
    assert_refutes(&p, &bracket(1, &g, &f, point(3, 4), point(1, 1)));
}

#[test]
fn refusals_name_the_failed_check() {
    let f = [-1, 0, 2];
    let p = mul(&f, &f);
    let check = |p: &[i128], evidence: UnitSignBracket| refusal(p, &evidence);
    let whole = |scale| bracket(scale, &f, &f, point(0, 1), point(1, 1));
    // f(3/4) = 1/8 and f(1) = 1 agree in sign; f(1/2) = −1/2 and f(0) = −1 too.
    assert_eq!(
        check(&p, bracket(1, &f, &f, point(3, 4), point(1, 1))),
        UnitBracketRefusal::SameSign
    );
    assert_eq!(
        check(&p, bracket(1, &f, &f, point(0, 1), point(1, 2))),
        UnitBracketRefusal::SameSign
    );
    // A zero at an end is no sign change: 2u − 1 vanishes at 1/2.
    let line = [-1, 2];
    assert_eq!(
        check(
            &mul(&line, &line),
            bracket(1, &line, &line, point(1, 2), point(1, 1))
        ),
        UnitBracketRefusal::SameSign
    );
    // Nor at the right end: 1 − u is a first contact and vanishes at 1, where a zero counted
    // as a sign change would refute it falsely.
    let falling = [1, -1];
    assert!(
        verify_unit_sign(
            UnitSignClaim::FirstContact,
            &falling,
            &certificate(1, 0, 1, &[1], &[1], &[LEAF])
        )
        .is_ok()
    );
    assert_eq!(
        check(
            &falling,
            bracket(1, &falling, &[1], point(0, 1), point(1, 1))
        ),
        UnitBracketRefusal::SameSign
    );
    // The identity, off by one in one coefficient.
    for index in 0..p.len() {
        let mut broken = p.clone();
        broken[index] += 1;
        assert_eq!(
            check(&broken, whole(1)),
            UnitBracketRefusal::Identity { coefficient: index }
        );
    }
    let mut longer = p.clone();
    longer.push(-1);
    assert_eq!(
        check(&longer, whole(1)),
        UnitBracketRefusal::Identity {
            coefficient: p.len()
        }
    );
    // Ends out of order, or equal as rationals.
    for (low, high) in [
        (point(1, 2), point(2, 4)),
        (point(1, 1), point(0, 1)),
        (point(2, 3), point(1, 2)),
    ] {
        assert_eq!(
            check(&p, bracket(1, &f, &f, low, high)),
            UnitBracketRefusal::Order
        );
    }
    // Ends outside [0, 1] or with a zero denominator.
    let low_range = UnitBracketRefusal::PointRange {
        end: UnitBracketEnd::Low,
    };
    let high_range = UnitBracketRefusal::PointRange {
        end: UnitBracketEnd::High,
    };
    assert_eq!(
        check(&p, bracket(1, &f, &f, point(0, 0), point(1, 1))),
        low_range
    );
    assert_eq!(
        check(&p, bracket(1, &f, &f, point(3, 2), point(1, 1))),
        low_range
    );
    assert_eq!(
        check(&p, bracket(1, &f, &f, point(0, 1), point(5, 4))),
        high_range
    );
    assert_eq!(
        check(&p, bracket(1, &f, &f, point(0, 1), point(1, 0))),
        high_range
    );
    assert_eq!(check(&p, whole(0)), UnitBracketRefusal::ZeroScale);
}

#[test]
fn caps_are_checked_before_arithmetic() {
    let f = [-1, 0, 2];
    let p = mul(&f, &f);
    let long = [1; UNIT_SIGN_COEFFICIENTS + 1];
    let check = |p: &[i128], divisor: &[i128], cofactor: &[i128]| {
        refusal(p, &bracket(0, divisor, cofactor, point(0, 0), point(0, 0)))
    };
    let degree_cap = |operand| UnitBracketRefusal::DegreeCap { operand };
    assert_eq!(
        check(&long, &f, &f),
        degree_cap(UnitBracketOperand::Polynomial)
    );
    assert_eq!(
        check(&p, &long, &f),
        degree_cap(UnitBracketOperand::Divisor)
    );
    assert_eq!(
        check(&p, &f, &long),
        degree_cap(UnitBracketOperand::Cofactor)
    );
    // Degree 32 fits exactly: (1 − 2u) Σ_{j < 32} (2u)^j = 1 − 2^32 u^32, and a defect in the
    // top coefficient alone breaks the identity there.
    let line = [1, -2];
    let geometric: Vec<i128> = (0..32).map(|j| 1i128 << j).collect();
    let top = mul(&line, &geometric);
    assert_eq!(top.len(), UNIT_SIGN_COEFFICIENTS);
    assert_eq!((top[0], top[32]), (1, -(1i128 << 32)));
    assert!(top[1..32].iter().all(|c| *c == 0));
    let ends = (point(0, 1), point(1, 1));
    assert_refutes(&top, &bracket(1, &line, &geometric, ends.0, ends.1));
    assert_eq!(
        refusal(&[1], &bracket(1, &line, &geometric, ends.0, ends.1)),
        UnitBracketRefusal::Identity { coefficient: 32 }
    );
    // One more cofactor coefficient, or degrees 20 and 13, exceed the cap.
    let mut longer = geometric.clone();
    longer.push(0);
    assert_eq!(
        refusal(&top, &bracket(1, &line, &longer, ends.0, ends.1)),
        UnitBracketRefusal::ProductDegreeCap
    );
    assert_eq!(
        refusal(&p, &bracket(1, &[1; 21], &[1; 14], ends.0, ends.1)),
        UnitBracketRefusal::ProductDegreeCap
    );
}

#[test]
fn former_width_pins_reach_their_checks() {
    // Each input refused with `WidthCap` by the 128-bit word now meets the check behind it.
    let f = [-1, 0, 2];
    let p = mul(&f, &f);
    // Was `WidthCap { Ends }`: (2^64 − 2)(2^64 − 1) < (2^64 − 1)² compare exactly, and
    // 2u² − 1 is positive at both ends, near 1 and at 1.
    let near = u64::MAX - 1;
    assert_eq!(
        refusal(
            &p,
            &bracket(1, &f, &f, point(near, u64::MAX), point(u64::MAX, u64::MAX))
        ),
        UnitBracketRefusal::SameSign
    );
    // Was `WidthCap { Scaled }`: 2 · i128::MAX is exact, and differs from f² at u⁰.
    assert_eq!(
        refusal(&[i128::MAX], &bracket(2, &f, &f, point(0, 1), point(1, 1))),
        UnitBracketRefusal::Identity { coefficient: 0 }
    );
    // Was `WidthCap { Product }`: f g = 2^128 is exact, and differs from k p = 0.
    let big = [1i128 << 64];
    assert_eq!(
        refusal(&[0], &bracket(1, &big, &big, point(0, 1), point(1, 1))),
        UnitBracketRefusal::Identity { coefficient: 0 }
    );
    // Was `WidthCap { Value }` at either end: 2u^8 − 1 homogenized at denominator 2^20 needs
    // (2^20)^8 = 2^160, exact now, and its sign changes on [0, 1], so both brackets refute.
    let mut octic = vec![0; 9];
    octic[0] = -1;
    octic[8] = 2;
    let fine = 1u64 << 20;
    assert_refutes(
        &octic,
        &bracket(1, &octic, &[1], point(0, fine), point(1, 1)),
    );
    assert_refutes(
        &octic,
        &bracket(1, &octic, &[1], point(0, 1), point(fine, fine)),
    );
    // At denominator 2^15 the values fit: (2^15)^8 = 2^120.
    let fits = 1u64 << 15;
    assert_refutes(
        &octic,
        &bracket(1, &octic, &[1], point(0, fits), point(fits, fits)),
    );
}

/// A divisor `f = (den u − num) h` with `h > 0` on `[0, 1]`, so `f` has the sign of
/// `u − num / den` there, a cofactor, a scale, and the zero `num / den` inside `(0, 1)`.
fn planted() -> impl Strategy<Value = (Vec<i128>, Vec<i128>, u64, (u64, u64))> {
    (2u64..=8)
        .prop_flat_map(|den| (1..den, Just(den)))
        .prop_flat_map(|zero| (positive_factor(), small_poly(3, 5), 1u64..=4, Just(zero)))
        .prop_map(|(h, g, k, (num, den))| {
            (mul(&[-(num as i128), den as i128], &h), g, k, (num, den))
        })
}

/// An end `n / d` with `d ≤ 8`.
fn end() -> impl Strategy<Value = UnitPoint> {
    (1u64..=8)
        .prop_flat_map(|d| (0..=d, Just(d)))
        .prop_map(|(n, d)| point(n, d))
}

/// Ends `a < num / den < b` on grids refining `1 / den`.
fn straddling(num: u64, den: u64) -> impl Strategy<Value = (UnitPoint, UnitPoint)> {
    (1u64..=3, 1u64..=3).prop_flat_map(move |(m, n)| {
        (0..num * m, num * n + 1..=den * n)
            .prop_map(move |(low, high)| (point(low, den * m), point(high, den * n)))
    })
}

/// Ends `a < b`, both left or both right of `num / den`.
fn one_sided(num: u64, den: u64) -> impl Strategy<Value = (UnitPoint, UnitPoint)> {
    (2u64..=4, any::<bool>()).prop_flat_map(move |(m, left)| {
        let (first, last) = if left {
            (0, num * m - 1)
        } else {
            (num * m + 1, den * m)
        };
        (first..last)
            .prop_flat_map(move |low| (Just(low), low + 1..=last))
            .prop_map(move |(low, high)| (point(low, den * m), point(high, den * m)))
    })
}

/// Whether `x < y` as rationals.
fn less(x: UnitPoint, y: UnitPoint) -> bool {
    x.numerator * y.denominator < y.numerator * x.denominator
}

/// Coefficients padded to the kernel's capacity.
fn padded(p: &[i128]) -> Vec<i128> {
    (0..UNIT_SIGN_COEFFICIENTS)
        .map(|k| p.get(k).copied().unwrap_or(0))
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn planted_sign_changes_are_accepted(
        ((f, g, k, (num, den)), (low, high)) in planted()
            .prop_flat_map(|planted| (Just(planted.clone()), straddling(planted.3.0, planted.3.1))),
        index in 0usize..12,
        delta in prop_oneof![-3i128..=-1, 1i128..=3],
    ) {
        let zero = point(num, den);
        prop_assert!(less(low, zero) && less(zero, high));
        let p = mul(&f, &g);
        let divisor = scale(&f, k as i128);
        let evidence = bracket(k, &divisor, &g, low, high);
        for claim in CLAIMS {
            let refutation = refute_unit_sign_bracket(claim, &p, &evidence);
            prop_assert_eq!(refutation.map(|r| r.claim()), Ok(claim.claim()));
        }
        // The planted zero is a root of p, so neither claim holds.
        prop_assert_eq!(sign_at(&p, num, den), Ordering::Equal);
        // One coefficient off breaks the identity at that coefficient.
        let mut broken = p.clone();
        if index >= broken.len() {
            broken.resize(index + 1, 0);
        }
        broken[index] += delta;
        prop_assert_eq!(
            refusal(&broken, &evidence),
            UnitBracketRefusal::Identity { coefficient: index }
        );
    }

    #[test]
    fn ends_on_one_side_are_refused(
        ((f, g, k, (num, den)), (low, high)) in planted()
            .prop_flat_map(|planted| (Just(planted.clone()), one_sided(planted.3.0, planted.3.1))),
    ) {
        let zero = point(num, den);
        prop_assert!(less(low, high) && (less(high, zero) || less(zero, low)));
        let p = mul(&f, &g);
        let divisor = scale(&f, k as i128);
        prop_assert_eq!(
            refusal(&p, &bracket(k, &divisor, &g, low, high)),
            UnitBracketRefusal::SameSign
        );
    }

    #[test]
    fn accepted_brackets_are_sound(
        f in small_poly(4, 4),
        g in small_poly(3, 4),
        k in 1u64..=3,
        noise in small_poly(3, 1),
        low in end(),
        high in end(),
    ) {
        // Mostly honest products with a little noise, so that acceptance and refusals occur.
        let p = add(&mul(&f, &g), &noise);
        let divisor = scale(&f, k as i128);
        let evidence = bracket(k, &divisor, &g, low, high);
        let outcome = refute_unit_sign_bracket(UnitBracketClaim::Positive, &p, &evidence);
        prop_assert_eq!(
            refute_unit_sign_bracket(UnitBracketClaim::FirstContact, &p, &evidence)
                .map(|r| r.claim()),
            outcome.map(|_| UnitSignClaim::FirstContact)
        );
        if outcome.is_ok() {
            prop_assert!(less(low, high));
            prop_assert_eq!(padded(&p), padded(&mul(&f, &g)));
            let signs = (
                sign_at(&f, low.numerator, low.denominator),
                sign_at(&f, high.numerator, high.denominator),
            );
            prop_assert!(matches!(
                signs,
                (Ordering::Less, Ordering::Greater) | (Ordering::Greater, Ordering::Less)
            ));
        }
    }
}

#[test]
fn bracket_claims_name_their_sign_claims() {
    assert_eq!(UnitBracketClaim::Positive.claim(), UnitSignClaim::Positive);
    assert_eq!(
        UnitBracketClaim::FirstContact.claim(),
        UnitSignClaim::FirstContact
    );
    let f = [-1, 2];
    let p = mul(&f, &f);
    let evidence = bracket(1, &f, &f, point(0, 1), point(1, 1));
    for (claim, named) in [
        (UnitBracketClaim::Positive, UnitSignClaim::Positive),
        (UnitBracketClaim::FirstContact, UnitSignClaim::FirstContact),
    ] {
        assert_eq!(
            refute_unit_sign_bracket(claim, &p, &evidence).map(|r| r.claim()),
            Ok(named)
        );
    }
}
