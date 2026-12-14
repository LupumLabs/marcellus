use super::{Design, Profile, Rejection, SplitDesign, verify, verify_split};
use num_bigint::BigInt;
use proptest::prelude::*;

const PROFILE: Profile = Profile {
    contrast_num: 13,
    contrast_den: 25,
    rate: 22,
};
const WITNESS: Design = Design {
    x: 771,
    y: -1007,
    z: 1523,
    difference: 1021,
    denominator: 2991,
};

fn profile(contrast_num: u8, rate: u8) -> Profile {
    Profile {
        contrast_num,
        rate,
        ..PROFILE
    }
}

#[test]
fn first_integer_rate_and_mode_separation() {
    assert_eq!(verify(PROFILE, WITNESS), Ok(()));
    assert_eq!(verify(profile(13, 21), WITNESS), Err(Rejection::SlowMode));
    assert_eq!(verify(profile(25, 22), WITNESS), Err(Rejection::FastMode));
    assert_eq!(verify(profile(0, 22), WITNESS), Ok(()));
    let compact = Design {
        x: 118,
        y: -154,
        z: 233,
        difference: 156,
        denominator: 458,
    };
    assert_eq!(verify(profile(13, 32), compact), Ok(()));
}

#[test]
fn singular_slow_block_is_not_strict() {
    // At x = 4487 the leading entry and off-diagonal both vanish exactly.
    let w = Design {
        x: 4487,
        y: -4608,
        z: 8448,
        difference: 4476,
        denominator: 15360,
    };
    let p = profile(0, 8);
    assert_eq!(verify(p, w), Err(Rejection::SlowMode));
    assert_eq!(verify(p, Design { x: w.x - 1, ..w }), Ok(()));
}

#[test]
fn validate_before_testing_modes() {
    let low = profile(13, 2);
    let bad_profile = Profile {
        contrast_den: 0,
        ..low
    };
    let bad_design = Design {
        denominator: 0,
        ..WITNESS
    };
    assert_eq!(
        verify(bad_profile, WITNESS),
        Err(Rejection::ZeroDenominator)
    );
    assert_eq!(verify(low, bad_design), Err(Rejection::ZeroDenominator));
    assert_eq!(verify(low, WITNESS), Err(Rejection::RateBelowThree));
    assert_eq!(verify(profile(13, 3), WITNESS), Err(Rejection::SlowMode));
}

// Form every penalized entry at scale 60 n q² λ². The full determinant
// can exceed i128, so the oracle does no rank-one cancellation.
fn direct(w: Design, rate: u8, m: i128, n: i128) -> bool {
    let [x, y, z, l] = [w.x, w.y, w.z, w.difference].map(i128::from);
    let q = i128::from(w.denominator);
    let k = q * i128::from(rate).pow(2);
    let test = |a: i128, b: i128, d: i128, v: i128| {
        let a = a - 25 * n * v * v;
        let b = b - 100 * n * y * y;
        let d = d - 50 * n * v * y;
        a > 0 && BigInt::from(a) * b > BigInt::from(d) * d
    };
    let left = test(
        60 * k * (4 * m * z - 4 * n * x - n * q),
        4 * k * n * (7 * q + 20 * y),
        60 * k * (n * l + m * y),
        4 * z,
    );
    let right = test(
        60 * k * n * (4 * x - q),
        4 * k * (7 * n * q - 20 * m * z - 20 * n * y),
        60 * k * (n * l - m * x),
        4 * z - 3 * l,
    );
    left && right
}

fn expected(p: Profile, w: Design) -> Result<(), Rejection> {
    expected_modes(p, w, w)
}

fn expected_modes(p: Profile, slow: Design, fast: Design) -> Result<(), Rejection> {
    let n = 3 * i128::from(p.contrast_den);
    let m = n + 2 * i128::from(p.contrast_num);
    if p.contrast_den == 0 || slow.denominator == 0 {
        Err(Rejection::ZeroDenominator)
    } else if p.rate < 3 {
        Err(Rejection::RateBelowThree)
    } else if !direct(slow, p.rate, 1, 1) {
        Err(Rejection::SlowMode)
    } else if !direct(fast, p.rate, m, n) {
        Err(Rejection::FastMode)
    } else {
        Ok(())
    }
}

#[test]
fn extreme_fields() {
    for mask in 0..16 {
        let signed = |bit: i32| {
            if mask & (1 << bit) == 0 {
                i16::MIN
            } else {
                i16::MAX
            }
        };
        let w = Design {
            x: signed(0),
            y: signed(1),
            z: signed(2),
            difference: signed(3),
            denominator: u16::MAX,
        };
        let p = Profile {
            contrast_num: u8::MAX,
            contrast_den: u8::MAX,
            rate: u8::MAX,
        };
        assert_eq!(verify(p, w), expected(p, w));
    }
}

fn scaled_witness(k: i16) -> Design {
    Design {
        x: k * WITNESS.x,
        y: k * WITNESS.y,
        z: k * WITNESS.z,
        difference: k * WITNESS.difference,
        denominator: k as u16 * WITNESS.denominator,
    }
}

#[test]
fn largest_fast_mode_coefficients() {
    // 21 is the largest common scaling that fits the signed design fields.
    let w = scaled_witness(21);
    for (contrast_num, result) in [(132, Ok(())), (u8::MAX, Err(Rejection::FastMode))] {
        let p = Profile {
            contrast_num,
            contrast_den: u8::MAX,
            rate: u8::MAX,
        };
        assert_eq!(expected(p, w), result);
        assert_eq!(verify(p, w), result);
    }
}

proptest! {
    #[test]
    fn positive_rescaling_preserves_acceptance(k in 1i16..=21, j in 1u8..=10, rate in 22..=255u8) {
        let p = Profile { contrast_num: 13*j, contrast_den: 25*j, rate };
        let w = scaled_witness(k);
        prop_assert_eq!(verify(p, w), Ok(()));
        prop_assert_eq!(expected(p, w), Ok(()));
    }

    #[test]
    fn matches_full_determinant(
        contrast_num in any::<u8>(), contrast_den in 1..=u8::MAX, rate in 3..=u8::MAX,
        fields in prop_oneof![any::<[i16; 4]>(), prop::array::uniform4(-10i16..=10)],
        denominator in 1..=u16::MAX, nearby in any::<bool>()
    ) {
        let p = Profile { contrast_num, contrast_den, rate };
        let [x,y,z,difference] = fields;
        let w = if nearby {
            Design { x: WITNESS.x.saturating_add(x), y: WITNESS.y.saturating_add(y),
                z: WITNESS.z.saturating_add(z), difference: WITNESS.difference.saturating_add(difference), ..WITNESS }
        } else {
            Design { x, y, z, difference, denominator }
        };
        prop_assert_eq!(verify(p, w), expected(p, w));
    }
}

const FRONTIER: Design = Design {
    x: 15063,
    y: -19694,
    z: 29711,
    difference: 20039,
    denominator: 58474,
};

#[test]
fn one_design_covers_the_subcritical_contrast_grid() {
    // 113/215 and 41/78 are adjacent on the eight-bit denominator grid.
    for contrast_den in 1..=u8::MAX {
        for contrast_num in 0..=u8::MAX {
            let p = Profile {
                contrast_num,
                contrast_den,
                rate: 230,
            };
            let result = if 215 * u16::from(contrast_num) <= 113 * u16::from(contrast_den) {
                Ok(())
            } else {
                Err(Rejection::FastMode)
            };
            assert_eq!(verify(p, FRONTIER), result, "{p:?}");
        }
    }
}

#[test]
fn last_subcritical_contrast_requires_rate_230_on_the_design_grid() {
    for rate in 3..=u8::MAX {
        let p = Profile {
            contrast_num: 113,
            contrast_den: 215,
            rate,
        };
        let result = verify(p, FRONTIER);
        assert_eq!(result, expected(p, FRONTIER), "{p:?}");
        assert_eq!(result.is_ok(), rate >= 230, "{p:?}");
    }
}

const SPLIT: SplitDesign = SplitDesign {
    slow: Design {
        x: 15055,
        y: -19894,
        z: 29710,
        difference: 19840,
        denominator: 58614,
    },
    fast_x: 14654,
    fast_y: -19710,
};
const SPLIT_PROFILE: Profile = Profile {
    contrast_num: 43,
    contrast_den: 81,
    rate: 198,
};

#[test]
fn split_witness_separates_symmetry_classes_at_the_grid_boundary() {
    let p = SPLIT_PROFILE;
    assert_eq!(verify_split(p, SPLIT), Ok(()));
    assert_eq!(verify(p, SPLIT.slow), Err(Rejection::FastMode));
    // Contrast interpolation for a fixed common witness fails for this split witness.
    assert_eq!(
        verify_split(
            Profile {
                contrast_num: 0,
                ..p
            },
            SPLIT
        ),
        Err(Rejection::FastMode)
    );
    assert_eq!(
        verify_split(Profile { rate: 197, ..p }, SPLIT),
        Err(Rejection::SlowMode)
    );
    for (fast_x, fast_y) in [(14653, -19710), (14654, -19709)] {
        assert_eq!(
            verify_split(
                p,
                SplitDesign {
                    fast_x,
                    fast_y,
                    ..SPLIT
                }
            ),
            Err(Rejection::FastMode)
        );
    }
}

proptest! {
    #[test]
    fn split_matches_full_determinants(
        contrast_num in any::<u8>(), contrast_den in any::<u8>(), rate in any::<u8>(),
        fast in any::<[i16; 2]>(), nearby in any::<bool>(), zero in any::<bool>(),
    ) {
        let mut slow = SPLIT.slow;
        if zero { slow.denominator = 0; }
        let (p, [fast_x, fast_y]) = if nearby {
            (Profile { rate, ..SPLIT_PROFILE },
                [SPLIT.fast_x + fast[0] % 3, SPLIT.fast_y + fast[1] % 3])
        } else {
            (Profile { contrast_num, contrast_den, rate }, fast)
        };
        let w = SplitDesign { slow, fast_x, fast_y };
        let other = Design { x: fast_x, y: fast_y, ..slow };
        prop_assert_eq!(verify_split(p, w), expected_modes(p, slow, other));
    }
}
