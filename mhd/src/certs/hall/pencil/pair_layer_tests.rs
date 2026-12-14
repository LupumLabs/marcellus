use super::*;
use num_bigint::BigInt;
use proptest::prelude::*;

const UNIT: PairMoments = PairMoments {
    link: LinkMoments {
        scale: 1,
        first: 0,
        second: 1,
        compliance: 1,
        coupling: 0,
    },
    linear_compliance: 1,
    bubble_mass: 2,
    bubble_coupling: 1,
};

// Evaluate only after widening. The squared mixed term alone can exceed u128.
fn ratio(pencil: PairPencil) -> (BigInt, BigInt) {
    let m = pencil.second_mass();
    let product = BigInt::from(m.determinant) * m.pivot;
    let sum = BigInt::from(m.projection) * m.pivot + BigInt::from(m.mixed).pow(2);
    (sum * m.divisor + &product * m.margin, product * m.divisor)
}

fn assert_diagonal(m: PairMoments, numerator: i128, denominator: i128) {
    let (n, d) = ratio(complete_pair(m).unwrap());
    assert_eq!(n * denominator, d * numerator);
}

#[test]
fn constant_density_recovers_both_dirichlet_masses() {
    let m = PairMoments {
        link: LinkMoments {
            scale: 30240,
            first: 0,
            second: 2520,
            compliance: 2520,
            coupling: 0,
        },
        linear_compliance: 42,
        bubble_mass: 252,
        bubble_coupling: 0,
    };
    assert_diagonal(m, 1, 1);
    let (n, d) = complete(m.link).unwrap().bubble_mass();
    assert_eq!(
        n * i128::from(m.link.compliance),
        d * i128::from(m.bubble_mass)
    );
}

#[test]
fn affine_density_and_reflection_preserve_the_last_diagonal() {
    // p(y) = y + 1/2 and its reflection. All three mixed entries are nonzero.
    for sign in [-1, 1] {
        let m = PairMoments {
            link: LinkMoments {
                scale: 181440,
                first: sign * 15120,
                second: 15120,
                compliance: 15372,
                coupling: sign * 1008,
            },
            linear_compliance: 297,
            bubble_mass: 1554,
            bubble_coupling: sign * 97,
        };
        assert_diagonal(m, 30500375, 2643984);
    }
}

#[test]
fn quintic_reflection_is_invisible_until_the_second_signed_moment() {
    // p(y) = 1 ± P5(2y−1)/2.
    let forward = PairMoments {
        link: LinkMoments {
            scale: 164324160,
            first: 0,
            second: 13693680,
            compliance: 13709640,
            coupling: 0,
        },
        linear_compliance: 229482,
        bubble_mass: 1372560,
        bubble_coupling: 3953,
    };
    let reverse = PairMoments {
        bubble_coupling: -3953,
        ..forward
    };
    let a = complete_pair(forward).unwrap();
    let b = complete_pair(reverse).unwrap();
    assert_eq!(ratio(a), ratio(b));
    assert_eq!(a.moments().bubble_coupling, 3953);
    assert_eq!(b.moments().bubble_coupling, -3953);
}

#[test]
fn mixed_correction_prevents_a_negative_mass_direction() {
    // M = W = I. Omitting the mixed square gives −139/140 at (1,−1,−1,1).
    assert_diagonal(UNIT, 281, 140);
}

#[test]
fn rejects_singular_or_indefinite_blocks_in_order() {
    let mut m = UNIT;
    m.bubble_mass = 1;
    assert_eq!(complete_pair(m), Err(PairError::NonPositivePivot));
    m.bubble_mass = 0;
    assert_eq!(complete_pair(m), Err(PairError::NonPositivePivot));
    m.link.coupling = -1;
    assert_eq!(complete_pair(m), Err(PairError::NonPositiveResponse));
    m.link.compliance = 0;
    assert_eq!(complete_pair(m), Err(PairError::NonPositiveResponse));
    m.link.first = 1;
    assert_eq!(complete_pair(m), Err(PairError::NonPositiveMass));
    m.link.scale = 0;
    assert_eq!(complete_pair(m), Err(PairError::ZeroScale));
}

fn det3([[a, b, c], [d, e, f], [g, h, i]]: [[i128; 3]; 3]) -> i128 {
    a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
}

fn check_mass(m: PairMoments) {
    let d = i128::from(m.link.scale);
    let v = i128::from(m.link.second);
    let w = i128::from(m.link.compliance);
    let u = i128::from(m.linear_compliance);
    let p = i128::from(m.bubble_mass);
    let t = i128::from(m.link.first);
    let z = i128::from(m.link.coupling);
    let q = i128::from(m.bubble_coupling);
    let pivot = det3([[d, t, w], [t, v, z], [w, z, p]]);
    let response = w * u - z * z;
    let result = complete_pair(m);
    if d * v <= t * t || response <= 0 || pivot <= 0 {
        assert!(result.is_err());
        return;
    }
    let pencil = result.unwrap();
    assert_eq!(pencil.moments(), m);
    // The completed diagonal alone cannot distinguish opposite mixed minors.
    let mixed = det3([[d, t, z], [t, v, u], [w, z, q]]);
    assert_eq!(pencil.second_mass().mixed, mixed);
    let (n, den) = ratio(pencil);
    assert!(n > BigInt::ZERO && den > BigInt::ZERO);

    // Expand the four-coordinate mass determinant along its last row.
    let constant = -BigInt::from(z) * det3([[t, w, z], [v, z, u], [z, p, q]])
        + BigInt::from(u) * det3([[d, w, z], [t, z, u], [w, p, q]])
        - BigInt::from(q) * det3([[d, t, z], [t, v, u], [w, z, q]]);
    let determinant = n * pivot + &den * constant;
    assert_eq!(determinant * (140 * w), den * pivot * response);
}

#[test]
fn extreme_signed_couplings_and_unit_pivot() {
    for signed in [i32::MIN, i32::MAX] {
        check_mass(PairMoments {
            link: LinkMoments {
                scale: u32::MAX,
                first: signed,
                second: u32::MAX,
                compliance: 1 << 30,
                coupling: signed / 2,
            },
            linear_compliance: u32::MAX,
            bubble_mass: u32::MAX,
            bubble_coupling: signed,
        });
        check_mass(PairMoments {
            bubble_coupling: signed,
            ..UNIT
        });
    }
}

proptest! {
    #[test]
    fn last_minor_has_the_prescribed_margin(
        [scale, second, compliance, linear_compliance, bubble_mass] in any::<[u32; 5]>(),
        [first, coupling, bubble_coupling] in any::<[i32; 3]>()
    ) {
        check_mass(PairMoments {
            link: LinkMoments { scale, first, second, compliance, coupling },
            linear_compliance, bubble_mass, bubble_coupling,
        });
    }
}
