//! Deterministic verifier for denominator-cleared modular residue invariants.
//!
//! For two symbolic positive-integer power sequences `X_a = anchor_x * step_x^a`
//! and `Y_b = anchor_y * step_y^b` (`a, b >= 0`), this verifier tracks their
//! exact reachable residue classes modulo a finite `modulus >= 2` without ever
//! materializing the unbounded integers `X_a` or `Y_b`.
//!
//! If every reachable residue pair `(rx, ry)` keeps
//! `coeff_x * rx + coeff_y * ry (mod modulus)` at distance at least `min_gap`
//! from `0 (mod modulus)`, then `|coeff_x * X_a + coeff_y * Y_b| >= min_gap`
//! for all `a, b >= 0`, certifying a uniform integer lower bound
//! `(coeff_x * X_a + coeff_y * Y_b)^2 >= min_gap^2` after clearing denominators.

use core::fmt;

use crate::rational::Rational;

/// Maximum modulus allowed for bounded pure-`core` residue orbit enumeration.
///
/// Bounding the modulus guarantees deterministic `O(modulus^2)` worst-case work
/// without heap allocation.
pub const MAX_MODULUS: u64 = 256;

/// Typed specification for a two-sequence modular residue gap check.
///
/// Represents `X_a = anchor_x * step_x^a` and `Y_b = anchor_y * step_y^b`
/// (`a, b >= 0`) evaluated through `coeff_x * X_a + coeff_y * Y_b (mod modulus)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModularGapSpec {
    /// Positive modulus (`2 <= modulus <= MAX_MODULUS`).
    pub modulus: u64,
    /// Positive initial value of `X_0`.
    pub anchor_x: u64,
    /// Positive multiplicative step `X_{a+1} = step_x * X_a`.
    pub step_x: u64,
    /// Positive initial value of `Y_0`.
    pub anchor_y: u64,
    /// Positive multiplicative step `Y_{b+1} = step_y * Y_b`.
    pub step_y: u64,
    /// Signed integer coefficient multiplying `X_a`.
    pub coeff_x: i64,
    /// Signed integer coefficient multiplying `Y_b`.
    pub coeff_y: i64,
    /// Required minimum circular distance from `0 (mod modulus)` (`1 <= 2 * min_gap <= modulus`).
    pub min_gap: u64,
}

/// Proof-carrying summary returned when every reachable residue pair satisfies
/// the minimum nonzero distance floor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedModularGap {
    spec: ModularGapSpec,
    orbit_x_len: usize,
    orbit_y_len: usize,
}

impl VerifiedModularGap {
    /// Checked specification covered by this certificate.
    #[must_use]
    pub const fn spec(self) -> ModularGapSpec {
        self.spec
    }

    /// Checked modulus (`2 <= modulus <= MAX_MODULUS`).
    #[must_use]
    pub const fn modulus(self) -> u64 {
        self.spec.modulus
    }

    /// Certified minimum distance to `0 (mod modulus)` (`>= 1`).
    #[must_use]
    pub const fn min_gap(self) -> u64 {
        self.spec.min_gap
    }

    /// Number of distinct reachable residues for `X` modulo `modulus`.
    #[must_use]
    pub const fn orbit_x_len(self) -> usize {
        self.orbit_x_len
    }

    /// Number of distinct reachable residues for `Y` modulo `modulus`.
    #[must_use]
    pub const fn orbit_y_len(self) -> usize {
        self.orbit_y_len
    }
}

/// Deterministic failure reason from modular residue or cleared-square checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModularResidueError {
    /// Modulus must satisfy `2 <= modulus <= MAX_MODULUS`.
    InvalidModulus,
    /// `min_gap` must satisfy `1 <= min_gap` and `2 * min_gap <= modulus`.
    InvalidGap,
    /// Anchors and multiplicative steps must be strictly positive.
    NonPositiveGenerator,
    /// A reachable residue pair `(rx, ry)` violated the minimum distance bound.
    GapViolated {
        /// Reachable residue of `X` modulo `modulus`.
        rx: u64,
        /// Reachable residue of `Y` modulo `modulus`.
        ry: u64,
        /// Exact circular distance from `0 (mod modulus)`.
        distance: u64,
    },
    /// Cleared square lower bound `square_coeff * min_gap^2 - subtract_bound >= margin` failed.
    ClearedBoundFailed,
    /// Bounded integer arithmetic overflowed.
    Overflow,
}

impl fmt::Display for ModularResidueError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidModulus => {
                write!(f, "modulus must satisfy 2 <= modulus <= {MAX_MODULUS}")
            }
            Self::InvalidGap => write!(f, "min_gap must satisfy 1 <= 2 * min_gap <= modulus"),
            Self::NonPositiveGenerator => {
                write!(f, "symbolic integer anchors and steps must be positive")
            }
            Self::GapViolated { rx, ry, distance } => write!(
                f,
                "reachable residue pair ({rx}, {ry}) has modular distance {distance} below min_gap"
            ),
            Self::ClearedBoundFailed => {
                write!(
                    f,
                    "cleared square lower bound does not meet required margin"
                )
            }
            Self::Overflow => write!(f, "exact bounded arithmetic overflowed"),
        }
    }
}

/// Exact circular distance of `residue (mod modulus)` from `0 (mod modulus)`.
///
/// Returns `None` when `modulus == 0`.
#[must_use]
pub const fn residue_distance(residue: u64, modulus: u64) -> Option<u64> {
    if modulus == 0 {
        return None;
    }
    let reduced = residue % modulus;
    let complement = modulus - reduced;
    if reduced <= complement {
        Some(reduced)
    } else {
        Some(complement)
    }
}

const fn reduce_signed_mod(value: i128, modulus: u64) -> u64 {
    let m = modulus as i128;
    let rem = value % m;
    if rem < 0 {
        (rem + m) as u64
    } else {
        rem as u64
    }
}

const fn contains_residue(buf: &[u64; MAX_MODULUS as usize], len: usize, target: u64) -> bool {
    let mut i = 0;
    while i < len {
        if buf[i] == target {
            return true;
        }
        i += 1;
    }
    false
}

fn collect_residue_orbit(
    anchor: u64,
    step: u64,
    modulus: u64,
) -> ([u64; MAX_MODULUS as usize], usize) {
    let mut orbit = [0_u64; MAX_MODULUS as usize];
    let mut len = 0;
    let step_mod = (step % modulus) as u128;
    let m = modulus as u128;
    let mut cur = anchor % modulus;
    // The pigeonhole principle guarantees a repeat within `modulus` steps.
    let limit = modulus as usize;
    while len < limit {
        if contains_residue(&orbit, len, cur) {
            return (orbit, len);
        }
        orbit[len] = cur;
        len += 1;
        cur = (((cur as u128) * step_mod) % m) as u64;
    }
    (orbit, len)
}

fn check_row_against_y_orbit(
    rx: u64,
    orbit_y: &[u64; MAX_MODULUS as usize],
    len_y: usize,
    spec: ModularGapSpec,
) -> Result<(), ModularResidueError> {
    let term_x = (spec.coeff_x as i128) * (rx as i128);
    let mut j = 0;
    while j < len_y {
        let ry = orbit_y[j];
        let term_y = (spec.coeff_y as i128) * (ry as i128);
        let Some(sum) = term_x.checked_add(term_y) else {
            return Err(ModularResidueError::Overflow);
        };
        let rem = reduce_signed_mod(sum, spec.modulus);
        let Some(dist) = residue_distance(rem, spec.modulus) else {
            return Err(ModularResidueError::InvalidModulus);
        };
        if dist < spec.min_gap {
            return Err(ModularResidueError::GapViolated {
                rx,
                ry,
                distance: dist,
            });
        }
        j += 1;
    }
    Ok(())
}

fn check_all_residue_pairs(
    orbit_x: &[u64; MAX_MODULUS as usize],
    len_x: usize,
    orbit_y: &[u64; MAX_MODULUS as usize],
    len_y: usize,
    spec: ModularGapSpec,
) -> Result<(), ModularResidueError> {
    let mut i = 0;
    while i < len_x {
        check_row_against_y_orbit(orbit_x[i], orbit_y, len_y, spec)?;
        i += 1;
    }
    Ok(())
}

/// Deterministically verify that `|coeff_x * X_a + coeff_y * Y_b| >= min_gap`
/// for all `a, b >= 0` by checking every reachable pair in the finite residue
/// orbits of `X_a = anchor_x * step_x^a` and `Y_b = anchor_y * step_y^b` modulo
/// `modulus`.
pub fn verify_modular_gap(spec: ModularGapSpec) -> Result<VerifiedModularGap, ModularResidueError> {
    if spec.modulus < 2 || spec.modulus > MAX_MODULUS {
        return Err(ModularResidueError::InvalidModulus);
    }
    if spec.min_gap == 0 || spec.min_gap > spec.modulus / 2 {
        return Err(ModularResidueError::InvalidGap);
    }
    if spec.anchor_x == 0 || spec.step_x == 0 || spec.anchor_y == 0 || spec.step_y == 0 {
        return Err(ModularResidueError::NonPositiveGenerator);
    }
    let (orbit_x, len_x) = collect_residue_orbit(spec.anchor_x, spec.step_x, spec.modulus);
    let (orbit_y, len_y) = collect_residue_orbit(spec.anchor_y, spec.step_y, spec.modulus);
    check_all_residue_pairs(&orbit_x, len_x, &orbit_y, len_y, spec)?;
    Ok(VerifiedModularGap {
        spec,
        orbit_x_len: len_x,
        orbit_y_len: len_y,
    })
}

/// Verify that a certified modular gap `verified` implies the denominator-cleared
/// lower bound `square_coeff * min_gap^2 - subtract_bound >= margin` with
/// `square_coeff >= 0`.
pub const fn verify_cleared_square_bound(
    verified: VerifiedModularGap,
    square_coeff: Rational,
    subtract_bound: Rational,
    margin: Rational,
) -> Result<(), ModularResidueError> {
    if square_coeff.is_negative() {
        return Err(ModularResidueError::ClearedBoundFailed);
    }
    let gap = verified.spec.min_gap as i128;
    let Some(gap_sq_int) = gap.checked_mul(gap) else {
        return Err(ModularResidueError::Overflow);
    };
    let Some(gap_sq) = Rational::new(gap_sq_int, 1) else {
        return Err(ModularResidueError::Overflow);
    };
    let Some(scaled) = square_coeff.checked_mul(gap_sq) else {
        return Err(ModularResidueError::Overflow);
    };
    let Some(lower) = scaled.checked_sub(subtract_bound) else {
        return Err(ModularResidueError::Overflow);
    };
    let Some(ok) = lower.checked_ge(margin) else {
        return Err(ModularResidueError::Overflow);
    };
    if !ok {
        return Err(ModularResidueError::ClearedBoundFailed);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn benchmark_bprime_parity_certifies_all_depths() {
        // X = 3^a (anchor 1, step 3), Y = 5^b (anchor 1, step 5) for all a, b >= 0;
        // 10*Y - X mod 2 == 1.
        let spec = ModularGapSpec {
            modulus: 2,
            anchor_x: 1,
            step_x: 3,
            anchor_y: 1,
            step_y: 5,
            coeff_x: -1,
            coeff_y: 10,
            min_gap: 1,
        };
        let verified = verify_modular_gap(spec).unwrap();
        assert_eq!(verified.spec(), spec);
        assert_eq!(verified.modulus(), 2);
        assert_eq!(verified.min_gap(), 1);
        assert_eq!(verified.orbit_x_len(), 1);
        assert_eq!(verified.orbit_y_len(), 1);
        // 2 * 1^2 - 1 >= 1 certifies X^2 Y^2 R = 2(10Y - X)^2 - 1 >= 1.
        verify_cleared_square_bound(
            verified,
            Rational::from_int(2),
            Rational::ONE,
            Rational::ONE,
        )
        .unwrap();
        // Positive-depth anchors (3^1, 5^1) share the same odd residue class.
        let positive_depths = verify_modular_gap(ModularGapSpec {
            anchor_x: 3,
            anchor_y: 5,
            ..spec
        })
        .unwrap();
        assert_eq!(positive_depths.orbit_x_len(), 1);
        assert_eq!(positive_depths.orbit_y_len(), 1);
    }

    #[test]
    fn composite_modulus_certifies_stronger_gap() {
        // X = 7^a, Y = 7^b mod 8 stays in {1, 7}; 4*Y - X mod 8 is always in {3, 5} (distance 3).
        let verified = verify_modular_gap(ModularGapSpec {
            modulus: 8,
            anchor_x: 7,
            step_x: 7,
            anchor_y: 7,
            step_y: 7,
            coeff_x: -1,
            coeff_y: 4,
            min_gap: 3,
        })
        .unwrap();
        assert_eq!(verified.orbit_x_len(), 2);
        assert_eq!(verified.orbit_y_len(), 2);
        // 1 * 3^2 - 8 >= 1.
        verify_cleared_square_bound(
            verified,
            Rational::ONE,
            Rational::from_int(8),
            Rational::ONE,
        )
        .unwrap();
    }

    #[test]
    fn non_invertible_step_tracks_transient_residues_and_absorbing_zero() {
        // X_a = 2^a mod 8 visits transient residues {1, 2, 4} before absorbing at 0 (length 4).
        // Pairing with Y_b = 5^b (mod 8 in {1, 5}) via 2*X_a + Y_b keeps residues in {3, 7, 5, 1}
        // (all odd, distance >= 1 from 0 mod 8).
        let verified = verify_modular_gap(ModularGapSpec {
            modulus: 8,
            anchor_x: 1,
            step_x: 2,
            anchor_y: 1,
            step_y: 5,
            coeff_x: 2,
            coeff_y: 1,
            min_gap: 1,
        })
        .unwrap();
        assert_eq!(verified.orbit_x_len(), 4);
        assert_eq!(verified.orbit_y_len(), 2);
        // Dropping Y (coeff_y = 0) exposes the absorbing 0 residue of X_a = 2^a mod 8.
        assert_eq!(
            verify_modular_gap(ModularGapSpec {
                modulus: 8,
                anchor_x: 1,
                step_x: 2,
                anchor_y: 1,
                step_y: 5,
                coeff_x: 1,
                coeff_y: 0,
                min_gap: 1,
            }),
            Err(ModularResidueError::GapViolated {
                rx: 0,
                ry: 1,
                distance: 0,
            })
        );
    }

    #[test]
    fn detects_violating_residue_pair_and_invalid_inputs() {
        let bprime = ModularGapSpec {
            modulus: 2,
            anchor_x: 3,
            step_x: 3,
            anchor_y: 5,
            step_y: 5,
            coeff_x: -1,
            coeff_y: 10,
            min_gap: 1,
        };
        // 3^a - 5^b mod 2 hits 0 immediately at (1, 1).
        assert_eq!(
            verify_modular_gap(ModularGapSpec {
                coeff_x: 1,
                coeff_y: -1,
                ..bprime
            }),
            Err(ModularResidueError::GapViolated {
                rx: 1,
                ry: 1,
                distance: 0,
            })
        );
        assert_eq!(
            verify_modular_gap(ModularGapSpec {
                modulus: 1,
                ..bprime
            }),
            Err(ModularResidueError::InvalidModulus)
        );
        assert_eq!(
            verify_modular_gap(ModularGapSpec {
                modulus: MAX_MODULUS + 1,
                ..bprime
            }),
            Err(ModularResidueError::InvalidModulus)
        );
        assert_eq!(
            verify_modular_gap(ModularGapSpec {
                modulus: 4,
                min_gap: 3,
                ..bprime
            }),
            Err(ModularResidueError::InvalidGap)
        );
        assert_eq!(
            verify_modular_gap(ModularGapSpec {
                anchor_x: 0,
                ..bprime
            }),
            Err(ModularResidueError::NonPositiveGenerator)
        );
        let verified = verify_modular_gap(bprime).unwrap();
        assert_eq!(
            verify_cleared_square_bound(
                verified,
                Rational::from_int(2),
                Rational::from_int(3),
                Rational::ONE
            ),
            Err(ModularResidueError::ClearedBoundFailed)
        );
        assert_eq!(
            verify_cleared_square_bound(
                verified,
                Rational::from_int(-1),
                Rational::from_int(-10),
                Rational::ONE
            ),
            Err(ModularResidueError::ClearedBoundFailed)
        );
        assert_eq!(
            verify_modular_gap(ModularGapSpec {
                min_gap: 0,
                ..bprime
            }),
            Err(ModularResidueError::InvalidGap)
        );
        assert_eq!(
            verify_modular_gap(ModularGapSpec {
                step_y: 0,
                ..bprime
            }),
            Err(ModularResidueError::NonPositiveGenerator)
        );
        // Edge cases on public `residue_distance` never panic or underflow.
        assert_eq!(residue_distance(3, 0), None);
        assert_eq!(residue_distance(0, 8), Some(0));
        assert_eq!(residue_distance(11, 8), Some(3));
        assert_eq!(residue_distance(5, 8), Some(3));
        // Extreme signed coefficient `i64::MIN` stays exact in `i128`.
        assert!(
            verify_modular_gap(ModularGapSpec {
                modulus: 2,
                anchor_x: 3,
                step_x: 3,
                anchor_y: 5,
                step_y: 5,
                coeff_x: i64::MIN,
                coeff_y: 1,
                min_gap: 1,
            })
            .is_ok()
        );
        // Overflow check in `verify_cleared_square_bound`.
        let gap2 = verify_modular_gap(ModularGapSpec {
            modulus: 8,
            anchor_x: 7,
            step_x: 7,
            anchor_y: 7,
            step_y: 7,
            coeff_x: -1,
            coeff_y: 4,
            min_gap: 3,
        })
        .unwrap();
        assert_eq!(
            verify_cleared_square_bound(
                gap2,
                Rational::new(i128::MAX, 1).unwrap(),
                Rational::ZERO,
                Rational::ONE
            ),
            Err(ModularResidueError::Overflow)
        );
    }
}
