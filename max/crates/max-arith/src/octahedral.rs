//! Degree-seven harmonic cancellation on the six axes and twelve edge directions.

/// Untrusted relative masses and squared radius of a concentric octahedral rule.
///
/// The unit axes share one total mass equally. The twelve signed permutations
/// of (1, 1, 0) are normalized to the inner radius and share the other mass.
/// Neither integer ratio needs to be reduced.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OctahedralRule {
    /// Total mass of all six axis sites.
    pub axis_mass: u32,
    /// Total mass of all twelve edge sites.
    pub edge_mass: u32,
    /// Numerator of the squared inner radius.
    pub radius_sq_num: u32,
    /// Denominator of the squared inner radius.
    pub radius_sq_den: u32,
}

/// First failed condition in the degree-seven test.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OctahedralError {
    /// Both orbits must carry positive mass.
    ZeroMass,
    /// The squared radius must be defined and strictly between zero and one.
    InvalidRadius,
    /// The invariant quartic harmonic has nonzero mean.
    FourthMoment,
    /// The quartic cancels but the invariant sextic harmonic does not.
    SixthMoment,
}

fn scaled_square(mass: u32, scale: u32) -> u128 {
    let s = u128::from(scale);
    u128::from(mass) * s * s
}

/// Check exactness at the origin for all harmonics through degree seven.
///
/// The orbit geometry is fixed by [`OctahedralRule`]. The two tests use
/// total masses before normalization. No coordinates or roots are rounded.
pub fn verify_octahedral(rule: OctahedralRule) -> Result<(), OctahedralError> {
    if rule.axis_mass == 0 || rule.edge_mass == 0 {
        return Err(OctahedralError::ZeroMass);
    }
    let n = rule.radius_sq_num;
    let d = rule.radius_sq_den;
    if n == 0 || n >= d {
        return Err(OctahedralError::InvalidRadius);
    }
    // Both sides are below 2^98. The unreduced sextic test could exceed u128.
    if 4 * scaled_square(rule.axis_mass, d) != scaled_square(rule.edge_mass, n) {
        return Err(OctahedralError::FourthMoment);
    }
    // Divide 8 A d³ = 13 B n³ by the common positive quartic value.
    if 13 * u128::from(n) != 2 * u128::from(d) {
        return Err(OctahedralError::SixthMoment);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{OctahedralError::*, OctahedralRule, verify_octahedral};

    fn check(a: u32, b: u32, n: u32, d: u32) -> Result<(), super::OctahedralError> {
        verify_octahedral(OctahedralRule {
            axis_mass: a,
            edge_mass: b,
            radius_sq_num: n,
            radius_sq_den: d,
        })
    }

    #[test]
    fn independent_scalings_and_extreme_products() {
        for a in [1, 31, u32::MAX / 169] {
            for k in [1, 17, u32::MAX / 13] {
                assert_eq!(check(a, 169 * a, 2 * k, 13 * k), Ok(()));
                assert_eq!(check(a, 169 * a - 1, 2 * k, 13 * k), Err(FourthMoment));
            }
        }
        let m = u32::MAX;
        assert_eq!(check(m, m, m - 1, m), Err(FourthMoment));
    }

    #[test]
    fn neither_equation_can_be_dropped() {
        assert_eq!(check(1, 16, 1, 2), Err(SixthMoment));
        assert_eq!(check(1, 168, 2, 13), Err(FourthMoment));
    }

    #[test]
    fn agrees_with_both_unreduced_moments() {
        for a in 0..=4_u32 {
            for b in 0..=200_u32 {
                for n in 0..=13_u32 {
                    for d in 0..=13_u32 {
                        let expected = if a == 0 || b == 0 {
                            Err(ZeroMass)
                        } else if n == 0 || n >= d {
                            Err(InvalidRadius)
                        } else if 4 * a * d.pow(2) != b * n.pow(2) {
                            Err(FourthMoment)
                        } else if 8 * a * d.pow(3) != 13 * b * n.pow(3) {
                            Err(SixthMoment)
                        } else {
                            Ok(())
                        };
                        assert_eq!(check(a, b, n, d), expected, "{a} {b} {n}/{d}");
                    }
                }
            }
        }
    }
}
