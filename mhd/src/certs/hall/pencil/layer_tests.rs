use super::*;
use num_bigint::BigInt;
use proptest::prelude::*;

const UNIFORM: LinkMoments = LinkMoments {
    scale: 12,
    first: 0,
    second: 1,
    compliance: 1,
    coupling: 0,
};

#[test]
fn constant_material_recovers_the_dirichlet_bubble_mass() {
    let (n, d) = complete(UNIFORM).unwrap().bubble_mass();
    assert_eq!(10 * n, d);
    assert!(d > 0);
}

#[test]
fn reflected_cubic_links_keep_opposite_response_entries() {
    // p = 1 ± L3/4. The entire static matrix and W00 agree.
    let link = LinkMoments {
        scale: 10080,
        first: 0,
        second: 840,
        compliance: 841,
        coupling: -12,
    };
    let forward = complete(link).unwrap();
    let reverse = complete(LinkMoments {
        coupling: 12,
        ..link
    })
    .unwrap();
    assert_eq!(forward.bubble_mass(), reverse.bubble_mass());
    assert_eq!(forward.moments().coupling, -12);
    assert_eq!(reverse.moments().coupling, 12);
    let erased = complete(LinkMoments {
        coupling: 0,
        ..link
    })
    .unwrap();
    let (n, d) = forward.bubble_mass();
    let (m, e) = erased.bubble_mass();
    assert!(n * e > m * d);
}

#[test]
fn rejects_degenerate_data_before_completion() {
    use PencilError::*;
    for (m, error) in [
        (
            LinkMoments {
                scale: 0,
                ..UNIFORM
            },
            ZeroScale,
        ),
        (
            LinkMoments {
                second: 0,
                ..UNIFORM
            },
            NonPositiveMass,
        ),
        (
            LinkMoments {
                first: -6,
                second: 3,
                ..UNIFORM
            },
            NonPositiveMass,
        ),
        (
            LinkMoments {
                first: i32::MIN,
                ..UNIFORM
            },
            NonPositiveMass,
        ),
        (
            LinkMoments {
                compliance: 0,
                ..UNIFORM
            },
            ZeroCompliance,
        ),
    ] {
        assert_eq!(complete(m), Err(error));
    }
}

fn check_schur(m: LinkMoments) {
    let d = i128::from(m.scale);
    let t = i128::from(m.first);
    let v = i128::from(m.second);
    let w = i128::from(m.compliance);
    let z = i128::from(m.coupling);
    let det = d * v - t * t;
    let result = complete(m);
    if d == 0 || det <= 0 || w == 0 {
        assert!(result.is_err());
        return;
    }
    let p = result.unwrap();
    assert_eq!(p.moments(), m);
    let (n, den) = p.bubble_mass();
    assert!(n > 0 && den > 0);

    // Eliminate the constant test first. This independent identity can exceed i128.
    let residual = BigInt::from(d * z - t * w);
    let projected = BigInt::from(det) * (w * w) + &residual * &residual;
    assert_eq!(
        BigInt::from(60 * n - den) * d * det * w,
        BigInt::from(60 * den) * projected
    );
}

#[test]
fn extreme_words_and_unit_determinant() {
    for first in [i32::MIN, i32::MAX] {
        for coupling in [i32::MIN, i32::MAX] {
            check_schur(LinkMoments {
                scale: u32::MAX,
                first,
                second: u32::MAX,
                compliance: u32::MAX,
                coupling,
            });
        }
    }
    check_schur(LinkMoments {
        scale: 1,
        first: -65535,
        second: 65535 * 65535 + 1,
        compliance: u32::MAX,
        coupling: i32::MIN,
    });
}

proptest! {
    #[test]
    fn completion_has_the_prescribed_schur_complement(
        scale: u32, first: i32, second: u32, compliance: u32, coupling: i32
    ) {
        check_schur(LinkMoments { scale, first, second, compliance, coupling });
    }
}
