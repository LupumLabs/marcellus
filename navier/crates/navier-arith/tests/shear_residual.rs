//! Independent power-basis witnesses for the homogeneous slab checker.

use navier_arith::hom_poly::{
    HOM_POLY_ZERO, HomPoly, HomStatus, I256, I256_ZERO, check_residual_energy_primitive as check,
    i256_from_i64 as word, i256_from_i128,
};
use proptest::prelude::*;

// u^j = u^j (u + (1-u))^(n-j), including deliberately elevated inputs.
fn homogeneous(power: &[i128]) -> HomPoly {
    let mut poly = HOM_POLY_ZERO;
    poly.degree = power.len() - 1;
    let mut coeffs = vec![0; power.len()];
    for (j, &c) in power.iter().enumerate() {
        let n = poly.degree - j;
        let mut choose = 1;
        for k in 0..=n {
            coeffs[j + k] += c * choose;
            choose = choose * (n - k) as i128 / (k + 1) as i128;
        }
    }
    for (slot, c) in poly.coeffs.iter_mut().zip(coeffs) {
        *slot = i256_from_i128(c);
    }
    poly
}

// lcm(1..=13) clears every denominator after integrating a sextic squared.
const SCALE: i64 = 360_360;

fn witness(defect: &[i128; 7], constant: i128) -> HomPoly {
    let mut primitive = [0; 14];
    primitive[0] = constant;
    for (i, &a) in defect.iter().enumerate() {
        for (j, &b) in defect.iter().enumerate() {
            let k = i + j + 1;
            primitive[k] += a * b * (i128::from(SCALE) / k as i128);
        }
    }
    homogeneous(&primitive)
}

#[test]
fn three_zero_samples_hide_energy() {
    // u(1-u)(1-2u) has integral square 1/210.
    let defect = [0, 1, -3, 2, 0, 0, 0];
    let rhs = homogeneous(&defect[..4]);
    let primitive = witness(&defect, -19);
    assert_eq!(primitive.coeffs[13], word(SCALE / 210 - 19));
    let verify = |p: &HomPoly| check(&HOM_POLY_ZERO, word(1), &rhs, word(-1), p, word(SCALE));
    assert_eq!(verify(&primitive), HomStatus::Ok);
    assert_eq!(verify(&HOM_POLY_ZERO), HomStatus::EqualityFailed);
    let mut forged = primitive;
    forged.coeffs[6] = word(1);
    assert_eq!(verify(&forged), HomStatus::EqualityFailed);
}

#[test]
fn clock_and_direction_precede_squaring() {
    let center = homogeneous(&[0, 0, 0, 1]);
    let rhs = homogeneous(&[0, 0, 12, 0, 0, 0, 0]);
    let verify = |rate| check(&center, word(rate), &rhs, word(-1), &HOM_POLY_ZERO, word(1));
    assert_eq!(verify(4), HomStatus::Ok);
    assert_eq!(verify(-4), HomStatus::EqualityFailed);
    assert_eq!(verify(1), HomStatus::EqualityFailed);
}

#[test]
fn polarization_recovers_a_negative_short_time_pairing() {
    // L = u^3 and R = -u^6. The two energies are positive, with difference -4/10.
    let signed_mass = |sign: i128| {
        let sum = [0, 0, 0, 1, 0, 0, -sign];
        let primitive = witness(&sum, 0);
        let status = check(
            &HOM_POLY_ZERO,
            I256_ZERO,
            &homogeneous(&sum),
            word(1),
            &primitive,
            word(SCALE),
        );
        assert_eq!(status, HomStatus::Ok);
        let mass = primitive.coeffs[13];
        assert_eq!(mass, word(mass.limbs[0] as i64));
        i128::from(mass.limbs[0])
    };
    assert_eq!(
        10 * (signed_mass(1) - signed_mass(-1)),
        -4 * i128::from(SCALE)
    );
}

#[test]
fn refusal_is_distinct_from_a_false_witness() {
    let verify =
        |p: &HomPoly, scale| check(&HOM_POLY_ZERO, word(1), p, word(1), &HOM_POLY_ZERO, scale);
    for scale in [I256_ZERO, word(-1)] {
        assert_eq!(verify(&HOM_POLY_ZERO, scale), HomStatus::InvalidScale);
    }
    let mut p = HOM_POLY_ZERO;
    let negative_zero = I256 {
        negative: true,
        ..I256_ZERO
    };
    assert_eq!(verify(&p, negative_zero), HomStatus::InvalidWord);
    p.coeffs[0] = negative_zero;
    assert_eq!(verify(&p, word(1)), HomStatus::InvalidWord);
    p.coeffs[0] = I256 {
        negative: false,
        limbs: [0, 0, 1, 0],
    };
    assert_eq!(verify(&p, word(1)), HomStatus::WidthLimit);
    p = HOM_POLY_ZERO;
    p.degree = 17;
    assert_eq!(verify(&p, word(1)), HomStatus::InvalidDegree);
}

proptest! {
    #[test]
    fn cubic_against_sextic(
        center in prop::array::uniform4(-1000i128..=1000),
        rhs in prop::array::uniform7(-1000i128..=1000),
        rate in -128i64..=128, factor in -128i64..=128,
        constant in any::<i64>(), interior in 1usize..13,
    ) {
        let mut defect = rhs.map(|c| c * i128::from(factor));
        for j in 1..=3 {
            defect[j - 1] += j as i128 * center[j] * i128::from(rate);
        }
        let mut primitive = witness(&defect, constant.into());
        let verify = |p: &HomPoly| check(&homogeneous(&center), word(rate), &homogeneous(&rhs),
            word(factor), p, word(SCALE));
        prop_assert_eq!(verify(&primitive), HomStatus::Ok);
        primitive.coeffs[interior] = if primitive.coeffs[interior] == I256_ZERO {
            word(1)
        } else {
            I256_ZERO
        };
        prop_assert_eq!(verify(&primitive), HomStatus::EqualityFailed);
    }
}
