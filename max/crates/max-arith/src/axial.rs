//! Axial Coulomb brackets on an integer grid.
//!
//! The caller supplies outward enclosures for a fixed configuration and a
//! pole-free bracket. The check only verifies the cover and strict signs.
//! Binding each enclosure to the field or Jacobian is a separate obligation.

/// Closed interval in integer ticks. Each quantity may use its own positive unit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AxialRange {
    /// Inclusive lower bound.
    pub lo: i64,
    /// Inclusive upper bound.
    pub hi: i64,
}

impl AxialRange {
    fn has_sign(self, positive: bool) -> bool {
        self.lo <= self.hi && if positive { self.lo > 0 } else { self.hi < 0 }
    }
}

/// Enclosures of the three diagonal Jacobian entries over one closed cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AxialCell {
    /// Coordinate interval in the bracket's grid.
    pub span: AxialRange,
    /// First transverse entry.
    pub x: AxialRange,
    /// Second transverse entry, positive in the planar shell geometry.
    pub y: AxialRange,
    /// Spatial derivative along the axis with strengths held fixed.
    pub z: AxialRange,
}

/// Endpoint data for one proposed rising or falling crossing.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AxialBracket {
    /// Coordinate interval.
    pub span: AxialRange,
    /// Field enclosure at the lower endpoint.
    pub left: AxialRange,
    /// Field enclosure at the upper endpoint.
    pub right: AxialRange,
}

/// First failed obligation in an axial bracket.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AxialError {
    /// Empty or reversed bracket, or cells fail to partition it in order.
    Cover,
    /// Endpoint enclosures fail to establish opposite strict signs.
    Crossing,
    /// A cell fails to establish the required three strict signs.
    Jacobian,
}

impl AxialBracket {
    /// Check the sign pattern on a gap-free cover in one forward pass.
    ///
    /// A rise requires (-,+,+) and a fall requires (+,+,-). A failed check
    /// leaves the physical question open.
    pub fn verify(&self, cells: &[AxialCell]) -> Result<(), AxialError> {
        if self.span.lo >= self.span.hi {
            return Err(AxialError::Cover);
        }
        let rising = self.left.hi < 0;
        if !self.left.has_sign(!rising) || !self.right.has_sign(rising) {
            return Err(AxialError::Crossing);
        }
        let mut cursor = self.span.lo;
        let mut i = 0;
        loop {
            if i == cells.len() {
                return if cursor == self.span.hi {
                    Ok(())
                } else {
                    Err(AxialError::Cover)
                };
            }
            let cell = &cells[i];
            if cell.span.lo != cursor || cell.span.hi <= cursor || cell.span.hi > self.span.hi {
                return Err(AxialError::Cover);
            }
            if !cell.x.has_sign(!rising) || !cell.y.has_sign(true) || !cell.z.has_sign(rising) {
                return Err(AxialError::Jacobian);
            }
            cursor = cell.span.hi;
            i += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{AxialBracket, AxialCell, AxialError, AxialRange};

    const fn range(lo: i64, hi: i64) -> AxialRange {
        AxialRange { lo, hi }
    }

    const POS: AxialRange = range(1, i64::MAX);
    const NEG: AxialRange = range(i64::MIN, -1);
    const FALL: AxialBracket = AxialBracket {
        span: range(-1, 1),
        left: POS,
        right: NEG,
    };
    const CELL: AxialCell = AxialCell {
        span: FALL.span,
        x: POS,
        y: POS,
        z: NEG,
    };

    #[test]
    fn uniform_two_shell_rise() {
        // Inner shell r1 = (d/100)/512², d=1/4, u in [19/80,101/400].
        // Physical units are r1/32, d/2^48 and d/(r1·2^48), respectively.
        let bracket = AxialBracket {
            span: range(1, 4),
            left: range(-143757601094015, -126869102501441),
            right: range(265721312324268, 282609810886643),
        };
        let cell = AxialCell {
            span: bracket.span,
            x: range(-8980893557537224, -8597096192574564),
            y: range(4400088366707161, 4497028068731913),
            z: range(4197007561465165, 4483865753207549),
        };
        assert_eq!(bracket.verify(&[cell]), Ok(()));
        assert_eq!(
            bracket.verify(&[AxialCell { z: NEG, ..cell }]),
            Err(AxialError::Jacobian)
        );
    }

    #[test]
    fn cubic_crossing_and_singular_transverse_entry() {
        assert_eq!(FALL.verify(&[CELL]), Ok(()));
        for bad in [range(0, 0), range(-1, 1), range(2, 1), range(-1, -2)] {
            for cell in [
                AxialCell { x: bad, ..CELL },
                AxialCell { y: bad, ..CELL },
                AxialCell { z: bad, ..CELL },
            ] {
                assert_eq!(FALL.verify(&[cell]), Err(AxialError::Jacobian));
            }
            for bracket in [
                AxialBracket { left: bad, ..FALL },
                AxialBracket { right: bad, ..FALL },
            ] {
                assert_eq!(bracket.verify(&[CELL]), Err(AxialError::Crossing));
            }
        }
    }

    #[test]
    fn first_failure_follows_the_scan() {
        let bad_endpoints = AxialBracket { right: POS, ..FALL };
        let bad_span = AxialBracket {
            span: range(0, 0),
            ..bad_endpoints
        };
        let singular = AxialCell {
            span: range(-1, 0),
            x: range(0, 0),
            ..CELL
        };
        let gap_and_singular = AxialCell {
            span: range(0, 1),
            ..singular
        };
        assert_eq!(bad_span.verify(&[]), Err(AxialError::Cover));
        assert_eq!(bad_endpoints.verify(&[]), Err(AxialError::Crossing));
        assert_eq!(FALL.verify(&[gap_and_singular]), Err(AxialError::Cover));
        assert_eq!(FALL.verify(&[singular]), Err(AxialError::Jacobian));
        assert_eq!(FALL.verify(&[singular, CELL]), Err(AxialError::Jacobian));
    }

    #[test]
    fn exactly_one_ordered_partition_point() {
        assert_eq!(FALL.verify(&[]), Err(AxialError::Cover));
        for a in -2..=2 {
            for b in -2..=2 {
                for c in -2..=2 {
                    for d in -2..=2 {
                        let cells = [
                            AxialCell {
                                span: range(a, b),
                                ..CELL
                            },
                            AxialCell {
                                span: range(c, d),
                                ..CELL
                            },
                        ];
                        let expected = if (a, b, c, d) == (-1, 0, 0, 1) {
                            Ok(())
                        } else {
                            Err(AxialError::Cover)
                        };
                        assert_eq!(FALL.verify(&cells), expected);
                    }
                }
            }
        }
    }
}
