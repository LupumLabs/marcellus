use super::super::arithmetic::isqrt_floor;
use super::super::tests::{big, other_problem, problem, r};
use super::*;
use crate::cartesian::stokes3::certificate::{BridgeMultipliers, CERTIFICATE_LIMBS, OPERAND_BITS};
use crate::reference::Register;
use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;

/// Frequencies `3 e_a`: the lattice `3 Z^3` misses the unit box.
#[rustfmt::skip]
fn sparse_problem() -> TerminalProblem3 {
    use crate::cartesian::stokes3::certificate::{FieldClass, ForcingConvention, GaugeRule, TerminalMode3};
    use crate::cartesian::{AxisPressure3, ExactRational3, InitialSineMode3, RationalTurn3};
    let q = |n| ExactRational3::new(n, 1).unwrap();
    let zero = RationalTurn3::new(0, 1).unwrap();
    let mode = |k, v| TerminalMode3::new(InitialSineMode3::new(k, v, zero), q(0));
    let modes = [mode([3, 0, 0], [q(0), q(1), q(0)]), mode([0, 3, 0], [q(0), q(0), q(1)]),
        mode([0, 0, 3], [q(1), q(0), q(0)])];
    let pressure = [(); 3].map(|()| AxisPressure3::new(q(0), zero));
    TerminalProblem3::new([q(2), q(3), q(5)], q(1), q(1), modes, pressure, GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference, FieldClass::Real).unwrap()
}

fn lattice() -> SupportLattice {
    SupportLattice::new(&problem(), 4).unwrap()
}

fn natural(value: &Register<CERTIFICATE_LIMBS>) -> BigInt {
    let mut out = BigInt::from(0);
    for limb in value.limbs().iter().rev() {
        out = (out << 64) + BigInt::from(*limb);
    }
    out
}

fn taylor_reference(order: u32, x: &BigRational) -> BigRational {
    let mut sum = BigRational::from_integer(0.into());
    let mut term = BigRational::from_integer(1.into());
    for m in 0..order {
        sum += &term;
        term = term * x / BigInt::from(m + 1);
    }
    sum
}

/// `A/(Bq T^2)` from the definitions, with `BigInt::sqrt` for `s`.
fn reference_upper(p: [i64; 3], q: [i64; 3], rho: &BigRational) -> BigRational {
    let w = |l: [i64; 3]| -> Vec<BigRational> {
        l.iter()
            .zip([2, 3, 5])
            .map(|(c, len)| BigRational::new((*c).into(), len.into()))
            .collect()
    };
    let dot = |a: &[BigRational], b: &[BigRational]| -> BigRational {
        a.iter().zip(b).map(|(x, y)| x * y).sum()
    };
    let (wp, wq) = (w(p), w(q));
    let ws: Vec<_> = wp.iter().zip(&wq).map(|(a, b)| a + b).collect();
    let cross: Vec<_> = (0..3)
        .map(|i| &wp[(i + 1) % 3] * &wq[(i + 2) % 3] - &wp[(i + 2) % 3] * &wq[(i + 1) % 3])
        .collect();
    let (c, s) = (dot(&cross, &cross), dot(&ws, &ws));
    let bq = dot(&wp, &wp) * dot(&wq, &wq) * &s * &s;
    let n2 = dot(&wq, &wq);
    let root: BigInt = ((n2.numer() * n2.denom()) << 128_u32).sqrt();
    let lower = BigRational::new(root, n2.denom() << 64);
    let x = BigRational::new(666.into(), 106.into()) * rho * lower;
    let t = taylor_reference(8, &x);
    &c * &c / (bq * &t * &t)
}

#[test]
fn square_root_and_taylor_lower_bounds_are_exact() {
    for (n, d) in [
        (0, 1),
        (1, 1),
        (2, 1),
        (3, 1),
        (361, 900),
        (5, 7),
        (1 << 100, 3),
    ] {
        let x = r(n, d);
        for bits in [0, 1, 64] {
            let s = big(&x.sqrt_lower(bits).unwrap());
            let unit = BigRational::new(1.into(), big(&x).denom() << bits);
            assert!(&s * &s <= big(&x) && big(&x) < (&s + &unit) * (&s + &unit));
        }
    }
    assert_eq!(r(361, 900).sqrt_lower(64).unwrap(), r(19, 30));
    assert_eq!(r(361, 900).sqrt_upper(64).unwrap(), r(19, 30));
    assert_eq!(r(3, 1).sqrt_upper(0).unwrap(), r(2, 1));
    assert_eq!(
        r(-1, 2).sqrt_upper(8).unwrap_err(),
        CertificateRefusal::NegativeOperand
    );
    assert_eq!(r(3, 1).sqrt_lower(0).unwrap(), r(1, 1));
    for (n, d) in [(0, 1), (1, 3), (6327, 79500), (7, 2)] {
        for order in [1, 2, 8, 16] {
            let t = r(n, d).taylor_lower(order).unwrap();
            assert_eq!(big(&t), taylor_reference(order, &big(&r(n, d))));
        }
    }
    assert_eq!(
        r(1, 2).taylor_lower(0).unwrap_err(),
        CertificateRefusal::TaylorOrder
    );
    assert_eq!(
        r(-1, 2).taylor_lower(8).unwrap_err(),
        CertificateRefusal::NegativeOperand
    );
    assert_eq!(
        r(-1, 2).sqrt_lower(8).unwrap_err(),
        CertificateRefusal::NegativeOperand
    );
    assert_eq!(r(-3, 7).reciprocal().unwrap(), r(-7, 3));
    assert!(r(0, 1).reciprocal().is_none());
}

#[test]
fn support_lattice_of_the_fixture() {
    let lattice = lattice();
    assert_eq!(lattice.determinant(), 7);
    assert_eq!(lattice.matrix(), &[[1, 1, 2], [1, -1, 1], [1, 2, -1]]);
    assert_eq!(lattice.adjugate(), &[[-1, 5, 3], [2, -3, 1], [3, -1, -2]]);
    for i in 0..3 {
        for j in 0..3 {
            let entry: i128 = (0..3)
                .map(|l| i128::from(lattice.matrix()[i][l]) * lattice.adjugate()[l][j])
                .sum();
            assert_eq!(entry, if i == j { 7 } else { 0 });
        }
    }
    assert_eq!(lattice.vectors().len(), 128);
    assert_eq!(lattice.representatives().count(), 64);
    for v in lattice.vectors() {
        assert!(lattice.contains(*v).unwrap());
        assert!(lattice.vectors().contains(&v.map(|c| -c)));
    }
    assert!(lattice.contains([1, 1, 1]).unwrap());
    assert!(lattice.contains([0, 0, 0]).unwrap());
    assert!(!lattice.contains([1, 0, 0]).unwrap());
    assert!(lattice.contains([7, 0, 0]).unwrap());
    assert_eq!(lattice.order(), 4);
    assert_eq!(lattice.id().order(), 4);
    assert_ne!(
        lattice.id(),
        SupportLattice::new(&problem(), 3).unwrap().id()
    );
    assert_eq!(
        lattice.id(),
        SupportLattice::new(&problem(), 4).unwrap().id()
    );
    for order in [0, 17] {
        assert_eq!(
            SupportLattice::new(&problem(), order).unwrap_err(),
            CertificateRefusal::SupportOrder
        );
    }
}

fn check(
    rho: CertificateRational,
    window: [u32; 3],
) -> Result<PressureMultiplierCertificate, CertificateRefusal> {
    check_angular_pressure(&problem(), &lattice(), rho, window, 8, pinned(PI_LOWER))
}

/// Expected values from an independent `Fraction` enumeration.
#[test]
fn small_box_enumeration() {
    let certificate = check(r(1, 5), [1, 1, 3]).unwrap();
    assert_eq!(certificate.lattice_points(), 8);
    assert_eq!(certificate.pairs(), 1016);
    assert_eq!(certificate.maximizer(), [[0, -1, -3], [-1, 0, 2]]);
    let [p, q] = certificate.maximizer();
    assert_eq!(
        big(certificate.maximum()),
        reference_upper(p, q, &big(&r(1, 5)))
    );
    let gap = certificate.lattice_gap();
    assert_eq!(gap.gap(), &r(361, 900));
    assert_eq!(gap.gap_vector(), [1, 1, 1]);
    assert_eq!(certificate.multiplier(), r(8, 5));
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    assert_eq!(gap.evidence(), SupplierEvidence::Conditional);
    let x = r(2 * 333 * 19, 106 * 5 * 30);
    let exact = x.taylor_lower(8).unwrap().reciprocal().unwrap();
    let beta = exact.dyadic_ceiling(BETA_BITS).unwrap();
    assert_eq!(gap.gap_factor(), &beta);
    let unit = BigRational::new(1.into(), BigInt::from(1) << BETA_BITS);
    assert!(big(&exact) <= big(&beta) && big(&beta) < big(&exact) + unit);
    // The gap alone is the same certificate.
    let alone = check_lattice_gap(
        &problem(),
        &lattice(),
        r(1, 5),
        [1, 1, 3],
        8,
        pinned(PI_LOWER),
    );
    assert_eq!(&alone.unwrap(), gap);
}

/// `beta_upper` is a 127-bit dyadic, so its multipliers fit every order.
#[test]
fn gap_factor_is_rounded_to_an_operand() {
    let unit = BigRational::new(1.into(), BigInt::from(1) << BETA_BITS);
    let mut betas = Vec::new();
    for order in [8, 10, 12] {
        let gap = check_lattice_gap(
            &problem(),
            &lattice(),
            r(1, 50),
            [4, 6, 10],
            order,
            pinned(PI_LOWER),
        )
        .unwrap();
        assert!(gap.gap_factor().fits(128));
        let multipliers = [
            BridgeMultipliers::gap(&gap).unwrap(),
            BridgeMultipliers::from_angular(&check(r(1, 5), [1, 1, 3]).unwrap()).unwrap(),
        ];
        for m in multipliers {
            assert!(m.pressure().fits(OPERAND_BITS) && m.quadratic().fits(OPERAND_BITS));
        }
        betas.push(big(gap.gap_factor()));
    }
    assert!(betas[2] <= &betas[0] + unit);
}

#[test]
fn refusals() {
    use CertificateRefusal::*;
    let rho = || r(1, 5);
    let at = |pi: CertificateRational, window, order| {
        check_angular_pressure(&problem(), &lattice(), rho(), window, order, pi)
    };
    let pi = || pinned(PI_LOWER);
    assert_eq!(at(r(334, 106), [1, 1, 3], 8).unwrap_err(), PiBound);
    assert_eq!(at(r(0, 1), [1, 1, 3], 8).unwrap_err(), PiBound);
    // A weaker lower bound on pi is still a valid one.
    at(r(3, 1), [1, 1, 3], 8).unwrap();
    for window in [[0, 1, 3], [1, 65, 3]] {
        assert_eq!(at(pi(), window, 8).unwrap_err(), PressureBox);
    }
    for order in [0, 17] {
        assert_eq!(at(pi(), [1, 1, 3], order).unwrap_err(), PressureTaylorOrder);
    }
    for rho in [r(0, 1), r(-1, 5)] {
        assert_eq!(
            check(rho, [1, 1, 3]).unwrap_err(),
            NonPositiveAnalyticRadius
        );
    }
    // First failing pair in (q, p) order.
    assert_eq!(
        check(r(1, 1_000_000), [1, 1, 3]).unwrap_err(),
        PairExceeded {
            p: [0, -1, 4],
            q: [-1, 1, -2]
        }
    );
    // (2 + 1)/5 = 3/5 is below 19/30 on Z.
    assert_eq!(check(r(1, 5), [1, 1, 2]).unwrap_err(), LatticeGap);
    // 128 (2 64 + 1)^3 pairs exceed 2^22.
    assert_eq!(check(r(1, 5), [64, 64, 64]).unwrap_err(), PressureWork);
    let sparse = sparse_problem();
    let cubic = SupportLattice::new(&sparse, 1).unwrap();
    for refusal in [
        check_lattice_gap(&sparse, &cubic, rho(), [1, 1, 1], 8, pi()).map(|_| ()),
        check_angular_pressure(&sparse, &cubic, rho(), [1, 1, 1], 8, pi()).map(|_| ()),
    ] {
        assert_eq!(refusal.unwrap_err(), LatticeEmpty);
    }
    assert_eq!(
        check(r(1, 50), [2, 1, 3]).unwrap_err(),
        TailExceeded { axis: Axis3::X }
    );
    let other = SupportLattice::new(&other_problem(), 4).unwrap();
    assert_eq!(
        check_angular_pressure(&problem(), &other, rho(), [1, 1, 3], 8, pi()).unwrap_err(),
        ProblemMismatch
    );
}

/// `1/T((box_a + 1)/L_a)` against `125/158` on the fixture box (4, 6, 10).
#[test]
fn fixture_tail_inequalities() {
    let rate = r(2 * 333, 106 * 50);
    let tail = big(&pinned(TAIL_UPPER));
    let expected = [(5, 2), (7, 3), (11, 5)];
    let mut previous = BigRational::from_integer(0.into());
    for (n, d) in expected {
        let t = rate.multiply(&r(n, d)).unwrap().taylor_lower(8).unwrap();
        let upper = BigRational::from_integer(1.into()) / big(&t);
        assert!(upper <= tail && upper > previous);
        previous = upper.clone();
    }
    // 125/158 < 4/5.
    assert!(tail < big(&pinned(GAMMA_BOUND)));
}

proptest! {
    #[test]
    fn isqrt_floor_is_the_floor(limbs in proptest::collection::vec(any::<u64>(), 0..6)) {
        let mut out = [0_u64; CERTIFICATE_LIMBS];
        out[..limbs.len()].copy_from_slice(&limbs);
        let value = Register::from_limbs(out);
        let root = natural(&isqrt_floor(&value));
        let x = natural(&value);
        prop_assert!(&root * &root <= x && x < (&root + 1) * (&root + 1));
    }

    #[test]
    fn sqrt_upper_agrees_with_big_rationals(n in 0_i128..1 << 80, d in 1_u128..1 << 60, bits in 0_u32..80) {
        let x = r(n, d);
        let s = big(&x.sqrt_upper(bits).unwrap());
        let unit = BigRational::new(1.into(), big(&x).denom() << bits);
        let below = &s - &unit;
        prop_assert!(&s * &s >= big(&x) && (below <= BigRational::from_integer(0.into()) || &below * &below < big(&x)));
    }

    #[test]
    fn sqrt_lower_agrees_with_big_rationals(n in 0_i128..1 << 80, d in 1_u128..1 << 60, bits in 0_u32..80) {
        let x = r(n, d);
        let s = big(&x.sqrt_lower(bits).unwrap());
        let unit = BigRational::new(1.into(), big(&x).denom() << bits);
        prop_assert!(&s * &s <= big(&x) && big(&x) < (&s + &unit) * (&s + &unit));
    }
}

/// Expected values from an independent `Fraction` evaluation of the formula.
#[test]
fn stationary_pressure_of_the_fixture() {
    let modes = stationary_pressure_modes(&problem()).unwrap();
    let expected = [
        ([2, 0, 3], r(25, 1088)),
        ([0, 2, -1], r(225, 3488)),
        ([3, 2, 0], r(9, 24250)),
        ([-1, 0, 2], r(1, 410)),
        ([3, 0, 1], r(4, 1145)),
        ([-1, -2, 3], r(36, 4745)),
    ];
    assert_eq!(modes, expected);
    let norm = stationary_pressure_wiener_norm(&problem()).unwrap();
    assert_eq!(norm, r(1_298_838_392_379_579, 12_812_169_986_408_000));
    let sum = expected
        .iter()
        .fold(BigRational::from_integer(0.into()), |acc, (_, a)| {
            acc + big(a)
        });
    assert_eq!(big(&norm), sum);
}

/// One sine mode written three times: `U = 3 v sin(theta)` has no pressure,
/// since `l = 2k` gives `w(2k) . v = 0` and `l = 0` is skipped.
#[rustfmt::skip]
#[test]
fn single_sine_mode_has_no_convective_pressure() {
    use crate::cartesian::stokes3::certificate::{FieldClass, ForcingConvention, GaugeRule, TerminalMode3};
    use crate::cartesian::{AxisPressure3, ExactRational3, InitialSineMode3, RationalTurn3};
    let q = |n, d| ExactRational3::new(n, d).unwrap();
    let phase = RationalTurn3::new(1, 7).unwrap();
    let sine = InitialSineMode3::new([1, 1, 1], [q(1, 10), q(-3, 10), q(1, 4)], phase);
    let modes = [(); 3].map(|()| TerminalMode3::new(sine, q(0, 1)));
    let pressure = [(); 3].map(|()| AxisPressure3::new(q(0, 1), phase));
    let single = TerminalProblem3::new([q(2, 1), q(3, 1), q(5, 1)], q(1, 20), q(1, 5), modes,
        pressure, GaugeRule::MeanZero, ForcingConvention::StationaryLinearReference,
        FieldClass::Real).unwrap();
    assert!(stationary_pressure_modes(&single).unwrap().is_empty());
    assert_eq!(stationary_pressure_wiener_norm(&single).unwrap(), CertificateRational::zero());
}

/// A repeated mode makes `k_1 + k_2` occur twice: the sum would only bound
/// `A_0(pi(U))`, so it is refused.
#[rustfmt::skip]
#[test]
fn coinciding_frequencies_are_refused() {
    use crate::cartesian::stokes3::certificate::{FieldClass, ForcingConvention, GaugeRule, TerminalMode3};
    use crate::cartesian::{AxisPressure3, ExactRational3, InitialSineMode3, RationalTurn3};
    let q = |n, d| ExactRational3::new(n, d).unwrap();
    let phase = RationalTurn3::new(1, 7).unwrap();
    let mode = |k, v| TerminalMode3::new(InitialSineMode3::new(k, v, phase), q(0, 1));
    let second = mode([1, -1, 2], [q(1, 20), q(9, 40), q(1, 8)]);
    let modes = [mode([1, 1, 1], [q(1, 10), q(-3, 10), q(1, 4)]), second, second];
    let pressure = [(); 3].map(|()| AxisPressure3::new(q(0, 1), phase));
    let repeated = TerminalProblem3::new([q(2, 1), q(3, 1), q(5, 1)], q(1, 20), q(1, 5), modes,
        pressure, GaugeRule::MeanZero, ForcingConvention::StationaryLinearReference,
        FieldClass::Real).unwrap();
    assert_eq!(stationary_pressure_modes(&repeated).unwrap().len(), 4);
    assert_eq!(stationary_pressure_wiener_norm(&repeated).unwrap_err(),
        CertificateRefusal::DuplicateMode { mode: [2, 0, 3] });
}
