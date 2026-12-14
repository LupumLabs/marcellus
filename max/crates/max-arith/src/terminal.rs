//! Exact common denominators for integer systems of cleared terminal equations.
//!
//! A primal solution exhibits one feasible scale. A modular row gives a
//! matching lower bound under divisibility, even for a singular matrix.

use crate::CertVerdict;
use crate::diophantine_reduce::{abs_i128_u128, gcd_u128};
use crate::quadratic::checked_dot_i64;

/// Candidate solution and modular row for a square system of order `N`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalWitness<const N: usize> {
    /// Numerators of a solution at the least positive scale.
    pub numerator: [i64; N],
    /// Left annihilator of the matrix modulo `modulus`.
    pub row: [i64; N],
    /// Positive modulus. It may exceed the least denominator.
    pub modulus: u64,
}

/// Evidence bound to the exact equations and witness used for verification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedTerminalDenominator<'a, const N: usize> {
    matrix: &'a [[i64; N]; N],
    rhs: &'a [i64; N],
    witness: &'a TerminalWitness<N>,
    denominator: u64,
}

impl<'a, const N: usize> VerifiedTerminalDenominator<'a, N> {
    /// Cleared equation matrix, in row order.
    pub const fn matrix(&self) -> &'a [[i64; N]; N] {
        self.matrix
    }

    /// Right-hand side in the same row order.
    pub const fn rhs(&self) -> &'a [i64; N] {
        self.rhs
    }

    /// Numerator and modular row certified against this system.
    pub const fn witness(&self) -> &'a TerminalWitness<N> {
        self.witness
    }

    /// Least positive scale. All feasible integer scales are its multiples.
    pub const fn denominator(&self) -> u64 {
        self.denominator
    }

    /// Least binary fractional precision, or `None` if no dyadic solution exists.
    pub const fn dyadic_precision(&self) -> Option<u32> {
        binary_exponent(self.denominator)
    }
}

const fn binary_exponent(mut d: u64) -> Option<u32> {
    let mut bits = 0;
    while d > 1 && d.is_multiple_of(2) {
        d /= 2;
        bits += 1;
    }
    if d == 1 { Some(bits) } else { None }
}

const fn column_product<const N: usize>(
    matrix: &[[i64; N]; N],
    row: &[i64; N],
    column: usize,
) -> Option<i128> {
    let mut sum = 0i128;
    let mut i = 0;
    while i < N {
        let term = (row[i] as i128) * (matrix[i][column] as i128);
        let Some(next) = sum.checked_add(term) else {
            return None;
        };
        sum = next;
        i += 1;
    }
    Some(sum)
}

const fn equations<const N: usize>(
    matrix: &[[i64; N]; N],
    rhs: &[i64; N],
    witness: &TerminalWitness<N>,
    denominator: u64,
) -> Option<bool> {
    let mut i = 0;
    while i < N {
        let Some(value) = checked_dot_i64(&matrix[i], &witness.numerator) else {
            return None;
        };
        // A u64 times an i64 always fits i128.
        if value != (denominator as i128) * (rhs[i] as i128) {
            return Some(false);
        }
        let Some(residue) = column_product(matrix, &witness.row, i) else {
            return None;
        };
        if residue % (witness.modulus as i128) != 0 {
            return Some(false);
        }
        i += 1;
    }
    Some(true)
}

/// Verify the exact least positive `d` for which `A u = d b` has an integer solution.
///
/// The row must annihilate every column modulo `m`. Then `d = m / gcd(m, row · b)`
/// divides every feasible scale. Replaying the numerator at `d` proves attainability.
/// Rejection concerns this witness alone. A dot-product accumulator outside
/// `i128` gives `Overflow`. The check takes quadratic time and constant extra space.
#[must_use]
pub const fn verify_terminal_denominator<'a, const N: usize>(
    matrix: &'a [[i64; N]; N],
    rhs: &'a [i64; N],
    witness: &'a TerminalWitness<N>,
) -> CertVerdict<VerifiedTerminalDenominator<'a, N>> {
    if witness.modulus == 0 {
        return CertVerdict::Reject;
    }
    let Some(pairing) = checked_dot_i64(&witness.row, rhs) else {
        return CertVerdict::Overflow;
    };
    let m = witness.modulus as u128;
    // The gcd is a positive divisor of m, so the order fits u64.
    let denominator = (m / gcd_u128(m, abs_i128_u128(pairing))) as u64;
    match equations(matrix, rhs, witness, denominator) {
        None => return CertVerdict::Overflow,
        Some(false) => return CertVerdict::Reject,
        Some(true) => {}
    }
    CertVerdict::Accept(VerifiedTerminalDenominator {
        matrix,
        rhs,
        witness,
        denominator,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use CertVerdict::{Accept, Overflow, Reject};

    fn check<const N: usize>(
        matrix: [[i64; N]; N],
        rhs: [i64; N],
        witness: TerminalWitness<N>,
        denominator: u64,
        precision: Option<u32>,
    ) {
        let Accept(result) = verify_terminal_denominator(&matrix, &rhs, &witness) else {
            panic!("no certificate for {matrix:?}, {rhs:?}, {witness:?}");
        };
        assert_eq!(result.matrix(), &matrix);
        assert_eq!(result.rhs(), &rhs);
        assert_eq!(result.witness(), &witness);
        assert_eq!(result.denominator(), denominator);
        assert_eq!(result.dyadic_precision(), precision);
    }

    #[test]
    fn equal_heat_does_not_determine_dyadic_replay() {
        // The 5 W controls in HarmonicLiftSeparation.
        check(
            [[25, -5], [-5, 9]],
            [5, 3],
            TerminalWitness {
                numerator: [3, 5],
                row: [9, 5],
                modulus: 200,
            },
            10,
            None,
        );
        check(
            [[25, -15], [-15, 17]],
            [5, 1],
            TerminalWitness {
                numerator: [1, 1],
                row: [17, 15],
                modulus: 200,
            },
            2,
            Some(1),
        );
    }

    #[test]
    fn singular_and_empty_systems() {
        check(
            [[4, 8], [2, 4]],
            [2, 1],
            TerminalWitness {
                numerator: [-1, 1],
                row: [0, -1],
                modulus: 2,
            },
            2,
            Some(1),
        );
        check(
            [],
            [],
            TerminalWitness {
                numerator: [],
                row: [],
                modulus: 7,
            },
            1,
            Some(0),
        );
    }

    #[test]
    fn modulus_can_exceed_order_and_both_equations_matter() {
        let witness = TerminalWitness {
            numerator: [1],
            row: [1],
            modulus: 4,
        };
        check([[4]], [2], witness, 2, Some(1));
        for modulus in [0, 2] {
            let bad = TerminalWitness { modulus, ..witness };
            assert_eq!(verify_terminal_denominator(&[[4]], &[2], &bad), Reject);
        }
        // Primal holds at order four, but the row does not kill the matrix modulo eight.
        let bad = TerminalWitness {
            numerator: [2],
            modulus: 8,
            ..witness
        };
        assert_eq!(verify_terminal_denominator(&[[4]], &[2], &bad), Reject);
        let bad = TerminalWitness {
            numerator: [-1],
            ..witness
        };
        assert_eq!(verify_terminal_denominator(&[[4]], &[2], &bad), Reject);
    }

    #[test]
    fn full_width_orders_and_minimum_signed_pairing() {
        check(
            [[i64::MIN]],
            [1],
            TerminalWitness {
                numerator: [-1],
                row: [1],
                modulus: 1 << 63,
            },
            1 << 63,
            Some(63),
        );
        let a = (1_i64 << 32) - 1;
        let b = a + 2;
        check(
            [[a, 0], [0, b]],
            [1, 1],
            TerminalWitness {
                numerator: [b, a],
                row: [b, a],
                modulus: u64::MAX,
            },
            u64::MAX,
            None,
        );
        let rhs = [i64::MAX, i64::MAX, 2];
        check(
            [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
            rhs,
            TerminalWitness {
                numerator: rhs,
                row: [i64::MIN; 3],
                modulus: 1 << 63,
            },
            1,
            Some(0),
        );
    }

    #[test]
    fn pairing_primal_and_dual_overflow_are_inconclusive() {
        let min = [i64::MIN; 2];
        let witness = TerminalWitness {
            numerator: [0; 2],
            row: min,
            modulus: 1,
        };
        assert_eq!(
            verify_terminal_denominator(&[[0; 2]; 2], &min, &witness),
            Overflow
        );
        assert_eq!(
            verify_terminal_denominator(&[min; 2], &[0; 2], &witness),
            Overflow
        );
        let primal = TerminalWitness {
            numerator: min,
            row: [0; 2],
            modulus: 1,
        };
        assert_eq!(
            verify_terminal_denominator(&[min; 2], &[0; 2], &primal),
            Overflow
        );
    }

    #[test]
    fn rejection_stops_before_later_overflow() {
        let min = [i64::MIN; 2];
        let witness = TerminalWitness {
            numerator: [0; 2],
            row: min,
            modulus: 0,
        };
        // A zero modulus rejects before the pairing.
        assert_eq!(
            verify_terminal_denominator(&[min; 2], &min, &witness),
            Reject
        );
        // A wrong first row rejects before its overflowing dual column.
        let witness = TerminalWitness {
            modulus: 1,
            ..witness
        };
        assert_eq!(
            verify_terminal_denominator(&[min; 2], &[1, 0], &witness),
            Reject
        );
        // A nonzero residue rejects before the overflowing second primal row.
        let witness = TerminalWitness {
            numerator: min,
            row: [1, 0],
            modulus: 3,
        };
        assert_eq!(
            verify_terminal_denominator(&[[1, -1], min], &[0; 2], &witness),
            Reject
        );
    }

    #[test]
    fn later_cancellation_cannot_repair_an_overflowing_prefix() {
        let identity = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
        let rhs = [i64::MIN, i64::MIN, i64::MAX];
        let witness = TerminalWitness {
            numerator: rhs,
            row: [i64::MIN; 3],
            modulus: 1,
        };
        assert_eq!(
            verify_terminal_denominator(&identity, &rhs, &witness),
            Overflow
        );

        // The same pairing fits after moving the cancelling term forward.
        let rhs = [i64::MIN, i64::MAX, i64::MIN];
        check(
            identity,
            rhs,
            TerminalWitness {
                numerator: rhs,
                ..witness
            },
            1,
            Some(0),
        );
    }

    #[test]
    fn least_scale_matches_exhaustive_cramer_search() {
        let pairs = || (-2_i64..=2).flat_map(|a| (-2..=2).map(move |b| [a, b]));
        for [a, b] in pairs() {
            for [c, d] in pairs() {
                let det = a * d - b * c;
                if det == 0 {
                    continue;
                }
                let m = det.abs();
                for [x, y] in pairs() {
                    let p = d * x - b * y;
                    let q = a * y - c * x;
                    // Scan scales using integrality alone, independently of the modular row.
                    let k = (1..=m)
                        .find(|k| (k * p) % m == 0 && (k * q) % m == 0)
                        .unwrap();
                    let numerator = [k * p / det, k * q / det];
                    let matrix = [[a, b], [c, d]];
                    let rhs = [x, y];
                    let mut found = false;
                    for [s, t] in (0..m).flat_map(|s| (0..m).map(move |t| [s, t])) {
                        let row = [s * d - t * c, t * a - s * b];
                        let witness = TerminalWitness {
                            numerator,
                            row,
                            modulus: m as u64,
                        };
                        let order = (1..=m).find(|z| z * (s * p + t * q) % m == 0).unwrap();
                        match verify_terminal_denominator(&matrix, &rhs, &witness) {
                            Accept(result) => {
                                assert_eq!(order, k);
                                assert_eq!(result.denominator(), k as u64);
                                let precision = (0..=3).find(|e| 1 << e == k);
                                assert_eq!(result.dyadic_precision(), precision);
                                found = true;
                            }
                            Reject => assert_ne!(order, k),
                            Overflow => panic!("small system overflowed"),
                        }
                    }
                    assert!(found, "no separating row for {a} {b} {c} {d} and {x} {y}");
                }
            }
        }
    }
}
