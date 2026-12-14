//! Integer bounds for cancellation errors in Hall radius obstructions.
//!
//! Each node uses the same four divided adjoint columns. The caller proves
//! their enclosures and the node lower bound separately. A small residual
//! alone gives no feasibility verdict.

/// Denominator for squared-frequency lower bounds, including both endpoints.
pub const NODE_SCALE: u128 = 4_294_967_295;

/// Absolute upper bounds on the divided residuals in common units.
/// Use zero for the absent mixed columns at radius zero.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ResidualBounds {
    /// First mixed column.
    pub u: u64,
    /// First even column.
    pub p: u64,
    /// Second even column.
    pub w: u64,
    /// Second mixed column.
    pub v: u64,
}

/// Upper numerator of one node's contribution to the cancellation error.
///
/// For bounds in units of 1/S and a squared frequency at least
/// `node_lower / NODE_SCALE`, divide the result by `5 * NODE_SCALE * S`.
/// Use zero if only nonnegativity of the node is known. A larger valid
/// lower bound reduces the charge on the w column.
///
/// The numerator is at most `44 * NODE_SCALE * u64::MAX`, so even the
/// sum of 2^26 such terms fits in a u128.
pub fn weighted_numerator(bounds: ResidualBounds, node_lower: u32) -> u128 {
    let base = 9 * u128::from(bounds.u) + 14 * u128::from(bounds.p) + 7 * u128::from(bounds.v);
    let w_weight = 14 * NODE_SCALE - 5 * u128::from(node_lower);
    base * NODE_SCALE + w_weight * u128::from(bounds.w)
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn largest_uniform_charge_fits_a_full_grid() {
        let bounds = ResidualBounds {
            u: u64::MAX,
            p: u64::MAX,
            w: u64::MAX,
            v: u64::MAX,
        };
        let charge = weighted_numerator(bounds, 0);
        assert_eq!(charge, 44 * NODE_SCALE * u128::from(u64::MAX));
        assert!(charge.checked_mul(1 << 26).is_some());
    }

    #[test]
    fn only_w_receives_the_endpoint_discount() {
        let bounds = ResidualBounds {
            u: 0,
            p: 1,
            w: 2,
            v: 0,
        };
        assert_eq!(weighted_numerator(bounds, u32::MAX), 32 * NODE_SCALE);
        assert_eq!(weighted_numerator(bounds, 0), 42 * NODE_SCALE);
    }

    #[test]
    fn four_sample_obstruction_charges_the_exact_remaining_budget() {
        let bounds = ResidualBounds {
            u: 0,
            p: 1,
            w: 1,
            v: 0,
        };
        assert_eq!(weighted_numerator(bounds, u32::MAX), 98_784_247_785);
    }

    proptest! {
        #[test]
        fn charge_is_affine_between_endpoint_weights(
            u: u64, p: u64, w: u64, v: u64, node: u32
        ) {
            let bounds = ResidualBounds { u, p, w, v };
            let [u, p, w, v] = [u, p, w, v].map(u128::from);
            let at_zero = 9*u + 14*(p+w) + 7*v;
            let at_one = 9*(u+w) + 14*p + 7*v;
            let y = u128::from(node);
            prop_assert_eq!(weighted_numerator(bounds, node), (NODE_SCALE-y)*at_zero + y*at_one);
        }
    }
}
