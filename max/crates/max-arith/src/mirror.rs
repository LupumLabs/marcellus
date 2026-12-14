//! Infinite exceptional Coulomb equilibria from three reflected pairs.
//!
//! Each upper site has a partner at the opposite height with opposite charge.
//! Reflection cancels the weight sum and both horizontal field components on
//! the mirror plane. The remaining scalar equation has a regular zero at the
//! origin when the heights balance on a common sphere and the projections span.

/// Upper site in integer coordinates. All axes use the same unit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MirrorPair {
    /// First coordinate on the mirror plane.
    pub x: i32,
    /// Second coordinate on the mirror plane.
    pub y: i32,
    /// Height above the plane, checked to be strictly positive.
    pub z: i32,
}

impl MirrorPair {
    fn radius_squared(self) -> i128 {
        let x = i128::from(self.x);
        let y = i128::from(self.y);
        let z = i128::from(self.z);
        x * x + y * y + z * z
    }
}

/// First failed sufficient condition for the reflected construction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MirrorError {
    /// An upper site is on or below the plane.
    Height,
    /// The signed heights do not sum to zero.
    Balance,
    /// The sites have different distances from the origin.
    Radius,
    /// The projected triangle has zero area, including coincident vertices.
    Span,
}

/// Certify a regular analytic arc of exceptional equilibria through the origin.
/// The six sites are distinct and span three-dimensional space.
///
/// The upper charges at `a`, `b`, and `c` are +1, +1, and -1 respectively.
/// Rejection leaves the existence of other exceptional sets open.
pub fn verify_mirror_arc(a: MirrorPair, b: MirrorPair, c: MirrorPair) -> Result<(), MirrorError> {
    if a.z <= 0 || b.z <= 0 || c.z <= 0 {
        return Err(MirrorError::Height);
    }
    if i128::from(a.z) + i128::from(b.z) != i128::from(c.z) {
        return Err(MirrorError::Balance);
    }
    let radius = a.radius_squared();
    if b.radius_squared() != radius || c.radius_squared() != radius {
        return Err(MirrorError::Radius);
    }
    // Widen before subtraction. Differences fit 33 signed bits and each
    // cross product has magnitude below 2^64, even at opposite extremes.
    let bx = i128::from(b.x) - i128::from(a.x);
    let by = i128::from(b.y) - i128::from(a.y);
    let cx = i128::from(c.x) - i128::from(a.x);
    let cy = i128::from(c.y) - i128::from(a.y);
    if bx * cy == cx * by {
        return Err(MirrorError::Span);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{MirrorError, MirrorPair, verify_mirror_arc};

    const fn pair(x: i32, y: i32, z: i32) -> MirrorPair {
        MirrorPair { x, y, z }
    }

    #[test]
    fn six_unit_charges_and_large_similarities() {
        // At the largest scale, both a squared radius and an area product
        // exceed i64::MAX.
        for k in [1, 17, i32::MAX / 2] {
            let a = pair(2 * k, 2 * k, k);
            let b = pair(-2 * k, 2 * k, k);
            let c = pair(k, -2 * k, 2 * k);
            assert_eq!(verify_mirror_arc(a, b, c), Ok(()));
            assert_eq!(verify_mirror_arc(b, a, c), Ok(()));
            assert_eq!(verify_mirror_arc(a, c, b), Err(MirrorError::Balance));
        }
    }

    #[test]
    fn unequal_heights_and_axis_pair() {
        let c = pair(0, 0, 3);
        for x in [-2, 2] {
            for y in [-2, 2] {
                let a = pair(x, y, 1);
                let b = pair(x / 2, y, 2);
                assert_eq!(verify_mirror_arc(a, b, c), Ok(()));
                assert_eq!(
                    verify_mirror_arc(a, MirrorPair { x: 0, ..b }, c),
                    Err(MirrorError::Radius)
                );
            }
        }
    }

    #[test]
    fn distinguish_invalid_heights_imbalance_and_off_sphere_sites() {
        let a = pair(2, 2, 1);
        let b = pair(-2, 2, 1);
        for z in [i32::MIN, -2, 0] {
            let bad = pair(1, -2, z);
            assert_eq!(verify_mirror_arc(bad, a, b), Err(MirrorError::Height));
            assert_eq!(verify_mirror_arc(a, bad, b), Err(MirrorError::Height));
            assert_eq!(verify_mirror_arc(a, b, bad), Err(MirrorError::Height));
        }
        let high = pair(i32::MIN, i32::MIN, i32::MAX);
        assert_eq!(
            verify_mirror_arc(high, high, high),
            Err(MirrorError::Balance)
        );
        assert_eq!(
            verify_mirror_arc(a, b, pair(1, -1, 2)),
            Err(MirrorError::Radius)
        );
        assert_eq!(
            verify_mirror_arc(a, b, MirrorPair { z: 2, ..high }),
            Err(MirrorError::Radius)
        );
    }

    #[test]
    fn projected_area_uses_both_products() {
        // A vertical first edge makes only the second product nonzero.
        let a = pair(2, 2, 1);
        let b = pair(2, -2, 1);
        let c = pair(-2, 1, 2);
        assert_eq!(verify_mirror_arc(a, b, c), Ok(()));
        assert_eq!(verify_mirror_arc(b, a, c), Ok(()));

        // The projections lie on y = 4x/3. Both products are nonzero and equal.
        let a = pair(6, 8, 5);
        let b = pair(-6, -8, 5);
        let c = pair(3, 4, 10);
        assert_eq!(verify_mirror_arc(a, b, c), Err(MirrorError::Span));
        assert_eq!(verify_mirror_arc(b, a, c), Err(MirrorError::Span));
    }

    #[test]
    fn balanced_cospherical_pairs_can_still_be_planar() {
        let a = pair(2, 0, 1);
        let b = pair(-2, 0, 1);
        let c = pair(1, 0, 2);
        assert_eq!(verify_mirror_arc(a, b, c), Err(MirrorError::Span));
        assert_eq!(verify_mirror_arc(a, a, c), Err(MirrorError::Span));
    }
}
