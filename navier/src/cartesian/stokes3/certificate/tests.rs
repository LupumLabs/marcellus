use super::*;
use crate::cartesian::{Axis3, ExactRational3, InitialSineMode3, PatchOrientation3};
use crate::cartesian::{PeriodicPatch3, RationalTurn3, TurnSpan3};
use crate::reference::{NonZeroRegister, Register};
use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;
use std::cmp::Ordering;

fn q(n: i128, d: i128) -> ExactRational3 {
    ExactRational3::new(n, d).unwrap()
}
fn t(n: u32, d: u32) -> RationalTurn3 {
    RationalTurn3::new(n, d).unwrap()
}
pub(super) fn r(n: i128, d: u128) -> CertificateRational {
    CertificateRational::new(n, d).unwrap()
}
pub(super) fn big(value: &CertificateRational) -> BigRational {
    value.to_string().parse().unwrap()
}
fn decimal(text: &str) -> CertificateRational {
    ExactDecimal::parse(text).unwrap().into_rational()
}

/// The real fixture problem with the given viscosity and first phase.
fn fixture(viscosity: ExactRational3, first_phase: RationalTurn3) -> TerminalProblem3 {
    classed(viscosity, first_phase, FieldClass::Real)
}
/// The fixture asserted in `field`.
fn classed(
    viscosity: ExactRational3,
    first_phase: RationalTurn3,
    field: FieldClass,
) -> TerminalProblem3 {
    sized([q(2, 1), q(3, 1), q(5, 1)], viscosity, first_phase, field)
}
/// The fixture with its periods doubled.
pub(super) fn doubled_problem() -> TerminalProblem3 {
    sized(
        [q(4, 1), q(6, 1), q(10, 1)],
        q(1, 20),
        t(1, 7),
        FieldClass::Real,
    )
}
#[rustfmt::skip]
fn sized(lengths: [ExactRational3; 3], viscosity: ExactRational3, first_phase: RationalTurn3, field: FieldClass) -> TerminalProblem3 {
    let mode = |k, v, phi, p| TerminalMode3::new(InitialSineMode3::new(k, v, phi), p);
    TerminalProblem3::new(
        lengths,
        viscosity,
        q(1, 5),
        [
            mode([1, 1, 1], [q(1, 10), q(-3, 10), q(1, 4)], first_phase, q(1, 10)),
            mode([1, -1, 2], [q(1, 20), q(9, 40), q(1, 8)], t(2, 9), q(-7, 100)),
            mode([2, 1, -1], [q(1, 25), q(-3, 50), q(1, 10)], t(3, 11), q(1, 25)),
        ],
        [
            AxisPressure3::new(q(2, 25), t(1, 13)),
            AxisPressure3::new(q(3, 50), t(2, 17)),
            AxisPressure3::new(q(-1, 20), t(3, 19)),
        ],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        field,
    )
    .unwrap()
}
pub(super) fn problem() -> TerminalProblem3 {
    fixture(q(1, 20), t(1, 7))
}
/// The fixture asserted `Complex`: same data, another identity.
pub(super) fn complex_problem() -> TerminalProblem3 {
    classed(q(1, 20), t(1, 7), FieldClass::Complex)
}
/// The fixture with viscosity `1/10`: same frequencies, another identity.
pub(super) fn other_problem() -> TerminalProblem3 {
    fixture(q(1, 10), t(1, 7))
}
pub(super) fn surface(problem: &TerminalProblem3, axis: Axis3) -> SharpSurface3 {
    let patch = PeriodicPatch3::new(
        axis,
        PatchOrientation3::Positive,
        t(7, 20),
        [t(9, 10), t(22, 25)],
        [
            TurnSpan3::new(4, 15).unwrap(),
            TurnSpan3::new(6, 25).unwrap(),
        ],
    );
    SharpSurface3::new(problem, patch).unwrap()
}

#[test]
fn fixture_identity_is_exact_and_stable() {
    let first = problem();
    let second = problem();
    assert_eq!(first.id().as_bytes(), second.id().as_bytes());
    assert!(first.id().as_bytes().starts_with(identity::PROBLEM_TAG));
    assert_ne!(first.id(), fixture(q(1, 21), t(1, 7)).id());
    assert_ne!(first.id(), fixture(q(1, 20), t(2, 7)).id());
    // Phases are residues, so 8/7 turns is the same problem.
    assert_eq!(first.id(), fixture(q(1, 20), t(8, 7)).id());
    // The field class is the last byte: 2 for `Real`, 1 for `Complex`.
    let complex = complex_problem();
    assert_eq!(first.field_class(), FieldClass::Real);
    assert_eq!(complex.field_class(), FieldClass::Complex);
    assert_ne!(first.id(), complex.id());
    let (real, other) = (first.id().as_bytes(), complex.id().as_bytes());
    assert_eq!(real.len(), other.len());
    assert_eq!(real[..real.len() - 1], other[..other.len() - 1]);
    assert_eq!((real[real.len() - 1], other[other.len() - 1]), (2, 1));
    assert_eq!(identity::PROBLEM_TAG, b"navier.stokes3.terminal-problem.v2");
    for (axis, area) in [
        (Axis3::X, r(24, 25)),
        (Axis3::Y, r(16, 25)),
        (Axis3::Z, r(48, 125)),
    ] {
        let positive = surface(&first, axis);
        assert_eq!(positive.area(), &area);
        assert_eq!(positive.id(), surface(&second, axis).id());
        let negative = positive.reversed();
        assert_ne!(negative.id(), positive.id());
        assert_eq!(negative.id(), &positive.id().reversed());
        assert_eq!(negative.reversed(), positive);
        let direct = SharpSurface3::new(&first, negative.patch()).unwrap();
        assert_eq!(direct, negative);
        // Equal geometry and lengths on another problem: a distinct surface.
        let other = surface(&fixture(q(1, 21), t(1, 7)), axis);
        assert_eq!(other.area(), positive.area());
        assert_ne!(other.id(), positive.id());
    }
    assert_ne!(
        surface(&first, Axis3::X).id(),
        surface(&first, Axis3::Y).id()
    );
}

#[test]
fn problem_constructor_refuses_illegal_data() {
    use CertificateRefusal as Refused;
    let p = problem();
    let (lengths, modes, axis) = (p.lengths(), *p.modes(), *p.axis_pressure());
    let build = |lengths, nu, time, modes| {
        let forcing = ForcingConvention::StationaryLinearReference;
        let (gauge, field) = (GaugeRule::MeanZero, FieldClass::Real);
        TerminalProblem3::new(lengths, nu, time, modes, axis, gauge, forcing, field).unwrap_err()
    };
    let y = Axis3::Y;
    let flat = [q(2, 1), q(0, 1), q(5, 1)];
    assert_eq!(
        build(flat, q(1, 20), q(1, 5), modes),
        Refused::NonPositiveLength { axis: y }
    );
    assert_eq!(
        build(lengths, q(-1, 20), q(1, 5), modes),
        Refused::NonPositiveViscosity
    );
    assert_eq!(
        build(lengths, q(1, 20), q(0, 1), modes),
        Refused::NonPositiveTime
    );
    let mut zero = modes;
    let velocity = modes[1].sine().velocity();
    zero[1] = TerminalMode3::new(InitialSineMode3::new([0; 3], velocity, t(2, 9)), q(0, 1));
    assert_eq!(
        build(lengths, q(1, 20), q(1, 5), zero),
        Refused::ZeroFrequency { mode: 1 }
    );
    // Changing one velocity component of mode 3 breaks `s·v = 0`.
    let mut divergent = modes;
    let velocity = [q(1, 25), q(-3, 50), q(1, 11)];
    let sine = InitialSineMode3::new([2, 1, -1], velocity, t(3, 11));
    divergent[2] = TerminalMode3::new(sine, q(1, 25));
    assert_eq!(
        build(lengths, q(1, 20), q(1, 5), divergent),
        Refused::Divergence { mode: 2 }
    );
}

#[test]
fn decimal_grammar() {
    for (text, value) in [
        ("0", r(0, 1)),
        ("-0", r(0, 1)),
        ("+12", r(12, 1)),
        ("-0.5", r(-1, 2)),
        ("0.0010", r(1, 1000)),
        ("007.250", r(29, 4)),
    ] {
        assert_eq!(decimal(text), value, "{text}");
    }
    assert_eq!(
        decimal("-0.024015876692498689052815721197551294").to_string(),
        "-12007938346249344526407860598775647/500000000000000000000000000000000000"
    );
    for text in [
        "", "+", "-", "+-1", "--1", "1e-3", "1E3", "0.", ".5", "1.2.3", " 1", "1 ", "0x1", "1/2",
        "٣", "1_0",
    ] {
        assert_eq!(
            ExactDecimal::parse(text).unwrap_err(),
            CertificateRefusal::MalformedDecimal,
            "{text:?}"
        );
    }
    let wide = "9".repeat(4000);
    assert_eq!(
        ExactDecimal::parse(&wide).unwrap_err(),
        CertificateRefusal::OperandWidth
    );
    let long = format!("1.{}", "0".repeat(600));
    assert_eq!(
        ExactDecimal::parse(&long).unwrap_err(),
        CertificateRefusal::OperandWidth
    );
    assert_eq!(decimal(&format!("1.{}", "0".repeat(300))), r(1, 1));
}

#[test]
fn binary64_decoding_is_exact() {
    for value in [
        0.0,
        -0.0,
        1.0,
        -0.1,
        f64::MAX,
        -f64::MAX,
        f64::MIN_POSITIVE,
        f64::from_bits(1),
        -f64::from_bits((1 << 52) - 1),
        f64::from_bits(0x3f958eff31b167ed),
    ] {
        let exact = CertificateRational::from_binary64(value.to_bits()).unwrap();
        assert_eq!(
            big(&exact),
            BigRational::from_float(value).unwrap(),
            "{value:e}"
        );
    }
    let negative_zero = CertificateRational::from_binary64((-0.0_f64).to_bits()).unwrap();
    assert!(!negative_zero.is_negative());
    for value in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(CertificateRational::from_binary64(value.to_bits()).is_none());
    }
    // consumer_controls.json binary64_T: the word 0x3fc999999999999a is not 1/5.
    let t = CertificateRational::from_binary64(0x3fc9_9999_9999_999a).unwrap();
    let error = t.subtract(&r(1, 5)).unwrap().to_string();
    assert_eq!(error, "1/90071992547409920");
}

pub(super) fn from_big(value: &BigRational) -> CertificateRational {
    unreduced(value.numer(), value.denom())
}

/// `n/d` through `from_parts`, without prior reduction.
fn unreduced(n: &BigInt, d: &BigInt) -> CertificateRational {
    let limbs = |n: &BigInt| {
        let mut out = [0_u64; CERTIFICATE_LIMBS];
        for (slot, digit) in out.iter_mut().zip(n.magnitude().to_u64_digits()) {
            *slot = digit;
        }
        Register::from_limbs(out)
    };
    CertificateRational::from_parts(
        n.sign() == num_bigint::Sign::Minus,
        &limbs(n),
        &NonZeroRegister::new(limbs(d)).unwrap(),
    )
}

/// The derived width bound: extreme finite words against 256-bit coprime
/// operands complete without `Capacity`.
#[test]
fn width_bound_covers_every_finite_word() {
    let p = problem();
    let s = surface(&p, Axis3::X);
    let two = BigInt::from(2);
    // Distinct odd 256-bit denominators and near-maximal numerators.
    let wide = |offset: u32| {
        let den = two.pow(256) - BigInt::from(2 * offset + 1);
        let num = two.pow(255) + BigInt::from(offset);
        let value = from_big(&BigRational::new(num, den));
        assert!(value.fits(OPERAND_BITS));
        value
    };
    let bounds = [
        [wide(1).negate(), wide(2)],
        [wide(3).negate(), wide(4)],
        [wide(5), wide(6)],
    ];
    let too_wide = from_big(&BigRational::new(BigInt::from(1), two.pow(256)));
    assert_eq!(
        TractionTolerance::new(too_wide.clone()).unwrap_err(),
        CertificateRefusal::OperandWidth
    );
    let mut refused = bounds.clone();
    refused[1][1] = too_wide;
    assert_eq!(
        TruthEnclosure::new(&p, &s, refused, wide(7), SupplierEvidence::Conditional).unwrap_err(),
        CertificateRefusal::OperandWidth
    );
    let reference: Vec<[BigRational; 2]> =
        bounds.iter().map(|[lo, hi]| [big(lo), big(hi)]).collect();
    let enclosure =
        TruthEnclosure::new(&p, &s, bounds, wide(7), SupplierEvidence::Conditional).unwrap();
    let tolerance = TractionTolerance::new(wide(10)).unwrap();
    for words in [
        [f64::MAX, -f64::MAX, f64::from_bits(1)],
        [f64::from_bits(1), -f64::from_bits(3), f64::MAX],
        [-f64::MIN_POSITIVE, f64::MAX, -f64::from_bits(1)],
    ] {
        let candidate = CandidateWords::new(
            p.id().clone(),
            s.id().clone(),
            p.time(),
            GaugeRule::MeanZero,
            words.map(f64::to_bits),
        );
        let verdict = compare_terminal(&enclosure, &candidate, &tolerance).unwrap();
        let zero = BigRational::from_integer(0.into());
        let abs = |x: BigRational| if x < zero { -x } else { x };
        let (mut near, mut far) = (zero.clone(), zero.clone());
        for ([lo, hi], c) in reference.iter().zip(words) {
            let c = BigRational::from_float(c).unwrap();
            let gap = (lo - &c).max(zero.clone()).max(&c - hi);
            let reach = abs(&c - lo).max(abs(&c - hi));
            near += &gap * &gap;
            far += &reach * &reach;
        }
        assert_eq!(big(verdict.lower_squared()), near);
        assert_eq!(big(verdict.upper_squared()), far);
        assert_eq!(verdict.judgment(), TerminalJudgment::LowerFailure);
    }
    let half: BigRational = reference
        .iter()
        .map(|[lo, hi]| {
            let h = (hi - lo) / BigInt::from(2);
            &h * &h
        })
        .sum();
    assert_eq!(big(&enclosure.half_diagonal_squared().unwrap()), half);
    assert!(!enclosure.midpoint_meets(&tolerance).unwrap());
}

#[test]
fn display_matches_reference() {
    assert_eq!(r(0, 7).to_string(), "0");
    assert_eq!(r(-6, 4).to_string(), "-3/2");
    assert_eq!(
        r(10_000_000_000_000_000_000, 1).to_string(),
        "10000000000000000000"
    );
    let large = r(i128::MAX, u128::MAX);
    assert_eq!(
        big(&large),
        BigRational::new(BigInt::from(i128::MAX), BigInt::from(u128::MAX))
    );
}

fn small() -> impl Strategy<Value = (i64, u64)> {
    (any::<i64>(), 1_u64..)
}

fn wide_rational() -> impl Strategy<Value = BigRational> {
    let natural = |bits| {
        proptest::collection::vec(any::<u64>(), 4).prop_map(move |limbs| {
            let n = limbs
                .iter()
                .fold(BigInt::from(0), |acc, &l| (acc << 64) + BigInt::from(l));
            n >> (256 - bits)
        })
    };
    (any::<bool>(), 1_u32..=256, 1_u32..=256)
        .prop_flat_map(move |(negative, nb, db)| (Just(negative), natural(nb), natural(db)))
        .prop_map(|(negative, n, d)| {
            let n = if negative { -n } else { n };
            BigRational::new(n, d.max(BigInt::from(1)))
        })
}

proptest! {
    #[test]
    fn wide_arithmetic_agrees_with_big_rationals(bx in wide_rational(), by in wide_rational()) {
        let (x, y) = (from_big(&bx), from_big(&by));
        prop_assert!(x.fits(OPERAND_BITS));
        prop_assert_eq!(big(&x), bx.clone());
        let common = by.denom() * BigInt::from(6);
        prop_assert_eq!(unreduced(&(bx.numer() * &common), &(bx.denom() * &common)), x.clone());
        prop_assert_eq!(big(&x.add(&y).unwrap()), &bx + &by);
        prop_assert_eq!(big(&x.subtract(&y).unwrap()), &bx - &by);
        prop_assert_eq!(big(&x.multiply(&y).unwrap()), &bx * &by);
        prop_assert_eq!(big(&x.square().unwrap()), &bx * &bx);
        prop_assert_eq!(big(&x.half().unwrap()), &bx / BigInt::from(2));
        prop_assert_eq!(big(&x.negate()), -bx.clone());
        prop_assert_eq!(x.compare(&y).unwrap(), bx.cmp(&by));
        prop_assert_eq!(big(&x.max(&y).unwrap()), bx.clone().max(by.clone()));
    }

    #[test]
    fn arithmetic_agrees_with_big_rationals(a in small(), b in small()) {
        let (x, y) = (r(a.0.into(), a.1.into()), r(b.0.into(), b.1.into()));
        let (bx, by) = (
            BigRational::new(a.0.into(), a.1.into()),
            BigRational::new(b.0.into(), b.1.into()),
        );
        prop_assert_eq!(big(&x.add(&y).unwrap()), &bx + &by);
        prop_assert_eq!(big(&x.subtract(&y).unwrap()), &bx - &by);
        prop_assert_eq!(big(&x.multiply(&y).unwrap()), &bx * &by);
        prop_assert_eq!(big(&x.half().unwrap()), &bx / BigInt::from(2));
        prop_assert_eq!(big(&x.negate()), -bx.clone());
        prop_assert_eq!(x.compare(&y).unwrap(), bx.cmp(&by));
        prop_assert_eq!(big(&x.max(&y).unwrap()), bx.clone().max(by.clone()));
        let product = x.multiply(&y).unwrap().multiply(&x).unwrap();
        prop_assert_eq!(big(&product), &bx * &by * &bx);
        prop_assert_eq!(x.compare(&x.clone()).unwrap(), Ordering::Equal);
    }

    #[test]
    fn decimal_round_trip(negative in any::<bool>(), magnitude in any::<u128>(), places in 0_usize..40) {
        let digits = magnitude.to_string();
        let padded = format!("{digits:0>width$}", width = places + 1);
        let (whole, fraction) = padded.split_at(padded.len() - places);
        let sign = if negative { "-" } else { "" };
        let text = if places == 0 {
            format!("{sign}{whole}")
        } else {
            format!("{sign}{whole}.{fraction}")
        };
        let value = decimal(&text);
        let mut expected = BigRational::new(magnitude.into(), BigInt::from(10).pow(places as u32));
        if negative {
            expected = -expected;
        }
        prop_assert_eq!(big(&value), expected);
        // Rational back to the same fixed-point spelling.
        let scaled = big(&value) * BigInt::from(10).pow(places as u32);
        prop_assert!(scaled.is_integer());
        let again = scaled.to_integer().magnitude().to_string();
        let again = format!("{again:0>width$}", width = places + 1);
        let (w, f) = again.split_at(again.len() - places);
        let respelled = if places == 0 { format!("{sign}{w}") } else { format!("{sign}{w}.{f}") };
        let respelled = if magnitude == 0 { respelled.trim_start_matches('-').to_string() } else { respelled };
        let text = if magnitude == 0 { text.trim_start_matches('-').to_string() } else { text };
        prop_assert_eq!(respelled, text);
    }

    #[test]
    fn binary64_round_trip(bits in any::<u64>()) {
        let value = f64::from_bits(bits);
        match CertificateRational::from_binary64(bits) {
            Some(exact) => prop_assert_eq!(big(&exact), BigRational::from_float(value).unwrap()),
            None => prop_assert!(!value.is_finite()),
        }
    }
}
