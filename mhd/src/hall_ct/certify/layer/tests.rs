use super::*;
use crate::hall_ct::arith::split_pow2;
use num_bigint::BigUint;
use proptest::prelude::*;

fn grid() -> Grid {
    let one = normalize(number(1.0).unwrap());
    Grid {
        dx: one,
        dy: one,
        dz: one,
        duration: one,
        density: 0,
        material: 0,
        numerator: 1,
        denominator: 8,
        aspect: 1,
    }
}

#[test]
fn rounded_square_cannot_authenticate_a_step_or_a_face() {
    let d = 1.0_f64.next_up();
    let rounded = d * d;
    assert_eq!(rounded / (8.0 * d * d), 0.125);
    let side = normalize(number(d).unwrap());
    let h = normalize(number(rounded).unwrap());
    assert!(
        geometry::check(Grid {
            dx: side,
            duration: h,
            aspect: 2,
            ..grid()
        })
        .is_none()
    );

    let units = geometry::check(Grid {
        dy: side,
        dz: side,
        ..grid()
    })
    .unwrap();
    assert!(!kernel::exact(units.x, 1, h));
    assert!(!kernel::axis(units.x, 1, 1, u32::MAX, h, h));
}

#[test]
fn wide_area_can_exhaust_the_endpoint_product_even_at_zero() {
    let side = normalize(number(1.0_f64.next_up()).unwrap());
    let units = geometry::check(Grid {
        dy: side,
        dz: side,
        ..grid()
    })
    .unwrap();
    let zero = number(0.0).unwrap();
    // (2^52 + 1)^2 fits with a 2^22 allowance. The next doubling
    // exceeds the signed significand budget at both ends of the interval.
    assert!(kernel::axis(units.x, 0, 0, 1 << 22, zero, zero));
    assert!(!kernel::axis(units.x, 0, 0, 1 << 23, zero, zero));
}

#[test]
fn subnormal_step_and_signed_zero_survive_without_underflow() {
    let tiny = number(f64::from_bits(1)).unwrap();
    let units = geometry::check(Grid {
        duration: tiny,
        material: 1074,
        ..grid()
    })
    .unwrap();
    assert!(kernel::exact(units.x, 0, number(-0.0).unwrap()));
    assert!(!kernel::exact(units.x, 0, tiny));
    assert!(!kernel::exact(units.k, 1, number(f64::MAX).unwrap()));
    assert!(number(f64::NAN).is_err());
    assert!(number(f64::NEG_INFINITY).is_err());
}

#[test]
fn worst_signed_endpoint_does_not_wrap() {
    let unit = grid().dx;
    let before = number(f64::from(i32::MIN)).unwrap();
    let endpoint = 2.0 * f64::from(i32::MAX) - f64::from(i32::MIN);
    let hi = endpoint + f64::from(u32::MAX);
    for (x, expected) in [
        (hi, true),
        (hi.next_up(), false),
        (endpoint - f64::from(u32::MAX), true),
    ] {
        assert_eq!(
            kernel::axis(
                unit,
                i32::MIN,
                i32::MAX,
                u32::MAX,
                before,
                number(x).unwrap()
            ),
            expected
        );
    }
}

// Clear the dyadic and rational denominators. To prove x ≥ √a + √b,
// check x² - a - b ≥ 0 before squaring a second time.
fn covers(x: f64, exponent: i16, q: u32, r: u64, w: u32, copies: u64, sites: u64) -> bool {
    if !x.is_finite() || x < 0.0 {
        return false;
    }
    let (mantissa, e) = split_pow2(x);
    let shift = e - 52 - i32::from(exponent);
    let top = BigUint::from((mantissa * (1_u64 << 52) as f64) as u64) << shift.max(0) as usize;
    let bottom = BigUint::from(1_u8) << (-shift).max(0) as usize;
    let x2 = (top * q).pow(2);
    let a = (&bottom * r * 2_u8).pow(2) * copies;
    let b = (&bottom * w * q).pow(2) * 3_u8 * sites;
    x2 >= &a + &b && (x2 - &a - &b).pow(2) >= 4_u8 * a * b
}

proptest! {
    #[test]
    fn compares_exact_binary64_words(a in any::<u64>(), b in any::<u64>()) {
        let x = f64::from_bits(a);
        let y = f64::from_bits(b);
        prop_assume!(x.is_finite() && y.is_finite());
        let left = number(x).unwrap();
        let right = number(y).unwrap();
        prop_assert_eq!(kernel::number::le(left, right), x <= y);
        prop_assert_eq!(kernel::number::le(normalize(left), normalize(right)), x <= y);
    }

    #[test]
    fn readout_covers_both_radicals(
        q in 1..=u32::MAX, radius in any::<u64>(), allowance in any::<u32>(),
        density in -1200_i16..900, copies in 1..=u32::MAX, layers in 1..=u32::MAX
    ) {
        let witness = LayerWitness {
            line: &[],
            density_exponent: density,
            material_exponent: 0,
            parameters: Parameters { numerator: 1, denominator: q, guide: 0, aspect: 1 },
            allowance,
        };
        let copies = u64::from(copies);
        let sites = copies * u64::from(layers);
        let y = error_bound(witness, radius, copies, sites).unwrap();
        prop_assert!(covers(y, density, q, radius, allowance, copies, sites));
    }
}
