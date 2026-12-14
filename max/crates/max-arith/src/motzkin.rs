//! A one-sided test for positive representation of sextic moments.

/// Four even moments in any common positive unit, in one coordinate frame.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MotzkinMoments {
    /// Integral of x⁴y².
    pub x4_y2: u32,
    /// Integral of x²y⁴.
    pub x2_y4: u32,
    /// Integral of z⁶.
    pub z6: u32,
    /// Integral of x²y²z².
    pub x2_y2_z2: u32,
}

/// What these four moments establish about a positive representing measure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[must_use]
pub enum MotzkinVerdict {
    /// No positive measure on real triples has these moments.
    Excluded,
    /// The inequality holds. Other moment constraints may still fail.
    Inconclusive,
}

fn product(a: u32, b: u32, c: u32) -> u128 {
    u128::from(a) * u128::from(b) * u128::from(c)
}

impl MotzkinMoments {
    /// Test all positive diagonal scalings of the Motzkin inequality at once.
    ///
    /// Hölder bounds the cube of the mixed moment by the product of the
    /// other three. Both products are below 2⁹⁶, even before cancellation.
    pub fn test(self) -> MotzkinVerdict {
        let d = self.x2_y2_z2;
        if product(self.x4_y2, self.x2_y4, self.z6) < product(d, d, d) {
            MotzkinVerdict::Excluded
        } else {
            MotzkinVerdict::Inconclusive
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{MotzkinMoments, MotzkinVerdict, MotzkinVerdict::*};

    fn test(a: u32, b: u32, c: u32, d: u32) -> MotzkinVerdict {
        MotzkinMoments {
            x4_y2: a,
            x2_y4: b,
            z6: c,
            x2_y2_z2: d,
        }
        .test()
    }

    #[test]
    fn square_positive_residual_and_rescalings() {
        //, in units of 1/1017. The second tuple scales x by 2,
        // making the unscaled Motzkin value positive (32 + 8 + 1 > 24).
        for k in [1, 1017, u32::MAX / 32] {
            assert_eq!(test(2 * k, 2 * k, k, 2 * k), Excluded);
            assert_eq!(test(32 * k, 8 * k, k, 8 * k), Excluded);
        }
    }

    #[test]
    fn strict_at_the_full_word_boundary() {
        let m = u32::MAX;
        assert_eq!(test(m, m, m, m), Inconclusive);
        assert_eq!(test(m, m, m, m - 1), Inconclusive);
        assert_eq!(test(m, m - 1, m, m), Excluded);
        assert_eq!(test(0, m, m, 1), Excluded);
        assert_eq!(test(0, 0, 0, 0), Inconclusive);
    }

    #[test]
    fn every_pair_of_small_atoms_survives() {
        let mut atoms = [[0; 4]; 64];
        for (i, atom) in (0..64_u32).zip(&mut atoms) {
            let (x, y, z) = ((i % 4).pow(2), (i / 4 % 4).pow(2), (i / 16).pow(2));
            *atom = [x * x * y, x * y * y, z * z * z, x * y * z];
        }
        for [a, b, c, d] in atoms {
            for [e, f, g, h] in atoms {
                assert_eq!(test(a + e, b + f, c + g, d + h), Inconclusive);
            }
        }
    }
}
