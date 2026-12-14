//! Exact support comparison for common-storage covariance certificates.

mod kernel;

pub use kernel::{RadiusSquared, Supply, SupportError, verify_support};

impl core::fmt::Display for SupportError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::ZeroDenominator => "squared radius has a zero denominator",
            Self::Unbounded => "summed supply has a nonzero free storage coefficient",
            Self::Inconclusive => "supply reaches zero or above on the closed cylinder",
        })
    }
}

impl std::error::Error for SupportError {}

#[cfg(test)]
mod tests {
    use super::*;
    use SupportError::{Inconclusive, Unbounded, ZeroDenominator};
    use num_bigint::BigInt;
    use proptest::prelude::*;

    const TANGENT: Supply = Supply {
        constant: -3,
        x: 0,
        z: 2,
        v: -1,
        t: 4,
    };

    fn radius(numerator: u32, denominator: u32) -> RadiusSquared {
        RadiusSquared {
            numerator,
            denominator,
        }
    }

    #[test]
    fn closed_cylinder_requires_strict_separation() {
        assert_eq!(verify_support(TANGENT, radius(9, 13)), Err(Inconclusive));
        assert_eq!(verify_support(TANGENT, radius(8, 13)), Ok(()));
        assert_eq!(verify_support(TANGENT, radius(10, 13)), Err(Inconclusive));
        for constant in [0, 3, i32::MAX] {
            let form = Supply {
                constant,
                ..TANGENT
            };
            assert_eq!(verify_support(form, radius(0, 1)), Err(Inconclusive));
        }
    }

    #[test]
    fn zero_radius_still_leaves_x_free() {
        let form = Supply {
            constant: i32::MIN,
            x: 1,
            ..TANGENT
        };
        assert_eq!(verify_support(form, radius(0, 0)), Err(ZeroDenominator));
        assert_eq!(verify_support(form, radius(0, 1)), Err(Unbounded));
        assert_eq!(verify_support(TANGENT, radius(0, 1)), Ok(()));
    }

    #[test]
    fn trace_cut_removes_the_cost_245_contact() {
        let form = Supply {
            constant: -7,
            x: 0,
            z: 3,
            v: 1,
            t: 10,
        };
        assert_eq!(verify_support(form, radius(49, 60)), Err(Inconclusive));
        assert_eq!(
            verify_support(form, radius(1_959_999_951, 2_400_000_000)),
            Ok(())
        );
    }

    #[test]
    fn extreme_words_preserve_the_dual_metric() {
        let form = Supply {
            constant: i32::MIN,
            x: 0,
            z: i32::MIN,
            v: i32::MIN,
            t: i32::MIN,
        };
        assert_eq!(
            verify_support(form, radius(u32::MAX, u32::MAX)),
            Err(Inconclusive)
        );
        assert_eq!(verify_support(form, radius(1, u32::MAX)), Ok(()));
        assert_eq!(verify_support(form, radius(2, 5)), Err(Inconclusive));
    }

    proptest! {
        #[test]
        fn matches_exact_support(
            constant in i32::MIN..0, z: i32, v: i32, t: i32, n: u32, d in 1..=u32::MAX
        ) {
            let form = Supply { constant, x: 0, z, v, t };
            let sq = |x| BigInt::from(x).pow(2);
            let separated = sq(constant) * d * 2 > (sq(z) * 2 + sq(v) * 2 + sq(t)) * n;
            prop_assert_eq!(verify_support(form, radius(n, d)).is_ok(), separated);
        }
    }
}
