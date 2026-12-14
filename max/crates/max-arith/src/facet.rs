//! Strict containment of an expanded ellipsoid in an affine half-space.

/// Support data for one inward-facing affine facet, in any positive unit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Facet {
    /// Signed value at the center, using the inward-positive convention.
    pub offset: i32,
    /// Squared support radius at level one, in squared units.
    pub radius_squared: u64,
}

impl Facet {
    /// Require 0 < n/d < 1 and strict clearance through level 1 + n/d.
    ///
    /// The caller must bind both fields to the same ellipsoid and facet.
    /// The cross products are below 2⁹⁷, including unreduced margins.
    #[must_use]
    pub fn clears(self, n: u32, d: u32) -> bool {
        if n == 0 || n >= d || self.offset <= 0 {
            return false;
        }
        let offset = i128::from(self.offset);
        let denominator = d as i128;
        denominator * offset * offset > (denominator + n as i128) * self.radius_squared as i128
    }
}

#[cfg(test)]
mod tests {
    use super::Facet;

    #[test]
    fn rejects_contact_wrong_orientation_and_invalid_windows() {
        let facet = |offset, radius_squared| Facet {
            offset,
            radius_squared,
        };
        assert!(facet(3, 5).clears(1, 2));
        assert!(!facet(3, 6).clears(1, 2));
        assert!(!facet(3, 7).clears(1, 2));
        assert!(!facet(-3, 5).clears(1, 2));
        assert!(!facet(0, 0).clears(1, 2));
        for (n, d) in [(0, 100), (1, 0), (1, 1), (3, 2)] {
            assert!(!facet(50, 200).clears(n, d));
        }
    }

    #[test]
    fn full_width_and_rescaled_demo() {
        let d = u32::MAX;
        let mut f = Facet {
            offset: i32::MAX,
            radius_squared: u64::MAX,
        };
        assert!(!f.clears(d - 1, d));
        f.radius_squared = 1 << 60;
        assert!(f.clears(d - 1, d));
        f.offset = i32::MIN;
        assert!(!f.clears(d - 1, d));
        for k in [1, 100, i32::MAX / 5] {
            let f = Facet {
                offset: 5 * k,
                radius_squared: 2 * (k as u64).pow(2),
            };
            assert!(f.clears(1, 100));
            assert!(f.clears(100, 10000));
        }
    }
}
