use super::super::tests::r;
use super::*;
use proptest::prelude::*;

fn exact(value: Dyadic) -> CertificateRational {
    value.to_rational().unwrap()
}

/// `lo <= x <= hi` and `(hi - lo) 2^118 <= max(|lo|, |hi|)`.
fn encloses(enclosure: Enclosure, x: &CertificateRational) -> bool {
    let (lo, hi) = (exact(enclosure.lower()), exact(enclosure.upper()));
    let width = hi.subtract(&lo).unwrap();
    let scale = CertificateRational::from_dyadic(false, 1, 118).unwrap();
    let magnitude = exact(enclosure.magnitude_upper());
    lo.compare(x).unwrap() != Ordering::Greater
        && x.compare(&hi).unwrap() != Ordering::Greater
        && width.multiply(&scale).unwrap().compare(&magnitude).unwrap() != Ordering::Greater
}

fn rational() -> impl Strategy<Value = CertificateRational> {
    (any::<i64>(), 1..=u64::MAX).prop_map(|(n, d)| r(i128::from(n), u128::from(d)))
}

/// A dyadic point of up to 120 bits, scaled by `2^e` for `|e| <= 200`.
fn point() -> impl Strategy<Value = (Enclosure, CertificateRational)> {
    (any::<i128>(), -200_i32..=200).prop_map(|(m, e)| {
        let m = m >> 7;
        let enclosure = Enclosure::integer(m).unwrap().shifted(e).unwrap();
        assert!(enclosure.is_point());
        let x = exact(enclosure.lower());
        (enclosure, x)
    })
}

#[test]
fn integers_and_dyadic_rationals_are_points() {
    for value in [0, 1, -1, 3, (1 << 119) + 1, -(1 << 120) + 1] {
        let e = Enclosure::integer(value).unwrap();
        assert!(e.is_point());
        assert_eq!(exact(e.lower()), r(value, 1));
    }
    let e = Enclosure::from_rational(&r(-3, 1 << 70)).unwrap();
    assert!(e.is_point());
    assert_eq!(exact(e.upper()), r(-3, 1 << 70));
    assert_eq!(
        Enclosure::from_rational(&CertificateRational::zero()).unwrap(),
        Enclosure::ZERO
    );
}

#[test]
fn a_third_rounds_outward_by_one_unit() {
    let third = Enclosure::from_rational(&r(1, 3)).unwrap();
    assert!(!third.is_point());
    assert!(encloses(third, &r(1, 3)));
    let negative = Enclosure::from_rational(&r(-1, 3)).unwrap();
    assert_eq!(negative, third.negate());
}

#[test]
fn wide_integers_round_outward() {
    let wide = (1_i128 << 126) + 1;
    let e = Enclosure::integer(wide).unwrap();
    assert!(encloses(e, &r(wide, 1)));
    assert_eq!(exact(e.lower()), r(1 << 126, 1));
}

#[test]
fn square_roots_bound_from_above() {
    for value in [2_i128, 4, 3, 1 << 101, 12_345_678_901] {
        let x = Enclosure::integer(value).unwrap().upper();
        let root = exact(x.sqrt_upper().unwrap());
        assert!(root.square().unwrap().compare(&r(value, 1)).unwrap() != Ordering::Less);
        let shrink = CertificateRational::from_dyadic(false, (1 << 118) - 1, -118).unwrap();
        let below = root.multiply(&shrink).unwrap();
        assert_eq!(
            below.square().unwrap().compare(&r(value, 1)).unwrap(),
            Ordering::Less
        );
    }
    assert_eq!(
        exact(Enclosure::integer(9).unwrap().upper().sqrt_upper().unwrap()),
        r(3, 1)
    );
    assert_eq!(
        Enclosure::integer(-1).unwrap().upper().sqrt_upper(),
        Err(CertificateRefusal::NegativeOperand)
    );
}

#[test]
fn exponent_overflow_is_a_capacity_refusal() {
    let one = Enclosure::integer(1).unwrap();
    let far = one.shifted(i32::MAX - 100).unwrap();
    assert_eq!(far.shifted(i32::MAX), Err(CertificateRefusal::Capacity));
    let big = one.shifted(i32::MAX - 200).unwrap();
    assert_eq!(big.multiply(big), Err(CertificateRefusal::Capacity));
}

#[test]
fn exponential_uppers_dominate_taylor_lowers_tightly() {
    for (n, d) in [(0, 1), (1, 1000), (1, 2), (1, 1), (5, 1), (17, 3)] {
        let x = r(n, d);
        let upper = exact(
            Enclosure::from_rational(&x)
                .unwrap()
                .upper()
                .exp_upper()
                .unwrap(),
        );
        let lower = x.taylor_lower(120).unwrap();
        assert!(lower.compare(&upper).unwrap() != Ordering::Greater, "{x}");
        let slack = CertificateRational::integer(1)
            .add(&CertificateRational::from_dyadic(false, 1, -100).unwrap())
            .unwrap();
        assert_eq!(
            upper.compare(&lower.multiply(&slack).unwrap()).unwrap(),
            Ordering::Less,
            "{x}"
        );
        if x.compare(&r(1, 1)).unwrap() != Ordering::Greater {
            assert!(x.taylor_within(EXP_ORDER, &upper).unwrap(), "{x}");
        }
    }
    assert_eq!(
        Enclosure::integer(-1).unwrap().upper().exp_upper(),
        Err(CertificateRefusal::NegativeOperand)
    );
    let huge = Enclosure::integer(1).unwrap().shifted(70).unwrap().upper();
    assert_eq!(huge.exp_upper(), Err(CertificateRefusal::Capacity));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]
    #[test]
    fn exponential_uppers_are_tight_on_zero_to_two(n in 0_i128..=1 << 20) {
        let x = r(n, 1 << 19);
        let upper = exact(Enclosure::from_rational(&x).unwrap().upper().exp_upper().unwrap());
        // `x^40/40! < 2^-118 e^x` on `[0, 2]`.
        let lower = x.taylor_lower(40).unwrap();
        prop_assert!(lower.compare(&upper).unwrap() != Ordering::Greater);
        let slack = CertificateRational::integer(1)
            .add(&CertificateRational::from_dyadic(false, 1, -100).unwrap())
            .unwrap();
        prop_assert!(upper.compare(&lower.multiply(&slack).unwrap()).unwrap() == Ordering::Less);
    }
}

proptest! {
    #[test]
    fn wide_rationals_are_enclosed(x in rational(), y in rational(), z in rational()) {
        let wide = x.multiply(&y).unwrap().multiply(&z).unwrap().add(&r(1, 3)).unwrap();
        prop_assert!(encloses(Enclosure::from_rational(&wide).unwrap(), &wide));
    }

    #[test]
    fn rationals_are_enclosed(x in rational()) {
        prop_assert!(encloses(Enclosure::from_rational(&x).unwrap(), &x));
    }

    #[test]
    fn operations_enclose_their_exact_results(
        (a, x) in point(), (b, y) in point(), z in rational(),
    ) {
        prop_assert!(encloses(a.sum(b).unwrap(), &x.add(&y).unwrap()));
        prop_assert!(encloses(a.subtract(b).unwrap(), &x.subtract(&y).unwrap()));
        prop_assert!(encloses(a.multiply(b).unwrap(), &x.multiply(&y).unwrap()));
        let scaled = a.scale(&z).unwrap();
        let exact_scaled = x.multiply(&z).unwrap();
        // One rounding of `z`, one of the product.
        prop_assert!(exact(scaled.lower()).compare(&exact_scaled).unwrap() != Ordering::Greater);
        prop_assert!(exact_scaled.compare(&exact(scaled.upper())).unwrap() != Ordering::Greater);
        let magnitude = exact(a.magnitude_upper());
        prop_assert_eq!(magnitude, x.absolute());
    }

    #[test]
    fn rounded_operands_stay_enclosed_through_chains(
        u in rational(), v in rational(), w in rational(),
    ) {
        let (a, b, c) = (
            Enclosure::from_rational(&u).unwrap(),
            Enclosure::from_rational(&v).unwrap(),
            Enclosure::from_rational(&w).unwrap(),
        );
        let e = a.multiply(b).unwrap().sum(c).unwrap().subtract(a).unwrap();
        let x = u.multiply(&v).unwrap().add(&w).unwrap().subtract(&u).unwrap();
        prop_assert!(exact(e.lower()).compare(&x).unwrap() != Ordering::Greater);
        prop_assert!(x.compare(&exact(e.upper())).unwrap() != Ordering::Greater);
    }

    #[test]
    fn square_roots_are_upper_and_tight(m in 1_u64.., e in -60_i32..60) {
        let x = Enclosure::integer(i128::from(m)).unwrap().shifted(e).unwrap().upper();
        let root = exact(x.sqrt_upper().unwrap());
        let value = exact(x);
        prop_assert!(root.square().unwrap().compare(&value).unwrap() != Ordering::Less);
        // `root (1 - 2^-118)` squares below `value`.
        let shrink = CertificateRational::integer(1)
            .subtract(&CertificateRational::from_dyadic(false, 1, -118).unwrap()).unwrap();
        let below = root.multiply(&shrink).unwrap().square().unwrap();
        prop_assert!(below.compare(&value).unwrap() == Ordering::Less);
    }
}

/// An interval from two small dyadics in either order, so every sign case occurs.
fn interval() -> impl Strategy<Value = Enclosure> {
    (-8_i128..=8, -8_i128..=8, any::<i128>(), -40_i32..=40).prop_map(|(x, y, m, e)| {
        let end = |k: i128| {
            let value = Enclosure::integer(k * (m >> 5))
                .unwrap()
                .shifted(e)
                .unwrap();
            value.lower()
        };
        let (lo, hi) = (
            end(x.min(y)).min(end(x.max(y))),
            end(x.min(y)).max(end(x.max(y))),
        );
        Enclosure { lo, hi }
    })
}

proptest! {
    #[test]
    fn sign_cases_match_the_four_corner_product(a in interval(), b in interval()) {
        let corners = [(a.lo, b.lo), (a.lo, b.hi), (a.hi, b.lo), (a.hi, b.hi)];
        let lo = corners.iter().map(|(x, y)| x.multiply(*y, Direction::Down).unwrap()).min().unwrap();
        let hi = corners.iter().map(|(x, y)| x.multiply(*y, Direction::Up).unwrap()).max().unwrap();
        prop_assert_eq!(a.multiply(b).unwrap(), Enclosure { lo, hi });
    }
}
