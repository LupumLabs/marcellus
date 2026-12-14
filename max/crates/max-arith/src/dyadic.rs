//! Dyadic interpolation and row divisibility for finite evaluation grids.
//!
//! Each natural grid point (i, j, z) gives x = i - rz, y = j + kz and Y = A^i B^j C^z.
//! The six-row family uses (1, x, y, Y, xY, yY). Larger families have
//! three ordinate powers and complete linear or quadratic polynomial rows.

use crate::CertVerdict;

/// Bases, projection and required common base depth for one determinant family.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DyadicProjection {
    /// First base, congruent to one modulo 2^s.
    pub a: u128,
    /// Second base, congruent to one modulo 2^s.
    pub b: u128,
    /// Pivot base, constrained by the relation.
    pub c: u128,
    /// Multiple of the third coordinate subtracted from the first.
    pub r: u128,
    /// Multiple of the third coordinate added to the second.
    pub k: u128,
    /// Positive depth shared by the bases.
    pub s: u32,
}

/// Evidence for the full six-row determinant depth on the supplied projection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedDyadicProjection<'a> {
    projection: &'a DyadicProjection,
}

impl<'a> VerifiedDyadicProjection<'a> {
    /// Exact projection and bases used by the check.
    pub const fn projection(&self) -> &'a DyadicProjection {
        self.projection
    }

    /// Guaranteed divisibility by this power of two, even for repeated columns.
    pub const fn determinant_depth(&self) -> u32 {
        5 * self.projection.s
    }
}

// Work in Z/(2^128). Reduction to any shallower depth commutes with products.
const fn residue_power(mut base: u128, mut exponent: u128) -> u128 {
    let mut acc = 1u128;
    while exponent != 0 {
        if exponent & 1 != 0 {
            acc = acc.wrapping_mul(base);
        }
        exponent /= 2;
        base = base.wrapping_mul(base);
    }
    acc
}

/// Low 128 bits of the raw block entry `x^degree (g^x u^z)^branch`.
///
/// Use the same two bases for the entire block. A complete order-n block
/// has degrees below n and branches 0, 1 and 2. All exponents are exact,
/// including at zero where the zeroth power is one.
#[must_use]
pub const fn dyadic_block_entry(
    g: u128,
    u: u128,
    x: u128,
    z: u128,
    degree: u128,
    branch: u128,
) -> u128 {
    let ordinate = residue_power(g, x).wrapping_mul(residue_power(u, z));
    residue_power(x, degree).wrapping_mul(residue_power(ordinate, branch))
}

// Keep the low bits without constructing 2^128 at the largest depth.
const fn congruent(a: u128, b: u128, depth: u32) -> bool {
    let shift = u128::BITS - depth;
    a << shift == b << shift
}

// Both depths must be in 1..=128.
const fn projection_holds(p: &DyadicProjection, depth: u32) -> bool {
    if !congruent(p.a, 1, p.s) || !congruent(p.b, 1, p.s) {
        return false;
    }
    let left = residue_power(p.a, p.r).wrapping_mul(p.c);
    let right = residue_power(p.b, p.k);
    congruent(left, right, depth)
}

/// Check A, B ≡ 1 mod 2^s and A^r C ≡ B^k mod 2^(3s-1).
///
/// A positive depth above 43 needs more than 128 residue bits and returns
/// `Overflow`. Zero depth and failed congruences return `Reject`. Rejection
/// does not imply that any particular determinant misses the target.
#[must_use]
pub const fn verify_dyadic_projection(
    p: &DyadicProjection,
) -> CertVerdict<VerifiedDyadicProjection<'_>> {
    if p.s == 0 {
        return CertVerdict::Reject;
    }
    if p.s > 43 {
        return CertVerdict::Overflow;
    }
    if !projection_holds(p, 3 * p.s - 1) {
        return CertVerdict::Reject;
    }
    CertVerdict::Accept(VerifiedDyadicProjection { projection: p })
}

/// Complete polynomial rows, each multiplied by all of `1, Y, Y²`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DyadicRows {
    /// The three monomials `1, x, y` at each ordinate power.
    Nine,
    /// The six monomials `1, x, y, x², xy, y²` at each ordinate power.
    Eighteen,
}

/// A projection satisfying the relation depth for a specific row family.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedDyadicThreshold<'a> {
    projection: &'a DyadicProjection,
    rows: DyadicRows,
}

impl<'a> VerifiedDyadicThreshold<'a> {
    /// The checked bases and coordinate change.
    pub const fn projection(&self) -> &'a DyadicProjection {
        self.projection
    }

    /// Which complete row family the bound covers.
    pub const fn rows(&self) -> DyadicRows {
        self.rows
    }

    /// Guaranteed power of two dividing every determinant of this family.
    pub const fn determinant_depth(&self) -> u32 {
        match self.rows {
            DyadicRows::Nine => 45,
            DyadicRows::Eighteen => 127,
        }
    }
}

/// Check the common projection for nine or eighteen columns at base depth at least three.
///
/// Requires `A^r C ≡ B^k` at depth 11 or 15 respectively. Stronger requested
/// base depths still apply to A and B. Depths above 128 return `Overflow`.
/// A failed congruence cannot rule out divisibility on a particular grid.
#[must_use]
pub const fn verify_dyadic_threshold(
    p: &DyadicProjection,
    rows: DyadicRows,
) -> CertVerdict<VerifiedDyadicThreshold<'_>> {
    if p.s < 3 {
        return CertVerdict::Reject;
    }
    if p.s > u128::BITS {
        return CertVerdict::Overflow;
    }
    let depth = match rows {
        DyadicRows::Nine => 11,
        DyadicRows::Eighteen => 15,
    };
    if !projection_holds(p, depth) {
        return CertVerdict::Reject;
    }
    CertVerdict::Accept(VerifiedDyadicThreshold {
        projection: p,
        rows,
    })
}

// Both callers check the lengths before entering the wrapping ring.
const fn row_sum(coefficients: &[u128], column: &[u128]) -> u128 {
    let mut sum = 0u128;
    let mut i = 0;
    while i < coefficients.len() {
        sum = sum.wrapping_add(coefficients[i].wrapping_mul(column[i]));
        i += 1;
    }
    sum
}

/// Check one entry of a transformed evaluation matrix modulo `2^depth`.
///
/// The slices give a transform row and a generator column, in matching order.
/// Supply signed entries as low 128 bits. Depth zero imposes no divisibility
/// condition. Mismatched or empty slices are rejected. More than 18 rows or
/// 128 bits exceeds this kernel's capacity.
///
/// A determinant bound also requires an odd transform determinant and checks
/// for every row and every generator of the same evaluation module.
#[must_use]
pub const fn verify_dyadic_row(
    coefficients: &[u128],
    column: &[u128],
    depth: u32,
) -> CertVerdict<()> {
    if coefficients.is_empty() || coefficients.len() != column.len() {
        return CertVerdict::Reject;
    }
    if coefficients.len() > 18 || depth > u128::BITS {
        return CertVerdict::Overflow;
    }
    let sum = row_sum(coefficients, column);
    if depth == 0 || congruent(sum, 0, depth) {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

/// Check divisibility by `2^depth` and return the parity of the quotient.
///
/// Both slices encode signed entries by their low 128 bits. Empty or unequal
/// lengths and nondivisible entries yield `Reject`. The normalized bit needs
/// one extra bit of precision, so depth 128 or more than 30 entries yields
/// `Overflow`. Both parities are successful checks.
///
/// A sharp determinant bound requires an odd normalized minor, an odd row
/// transform and divisibility on every generator of the same class.
#[must_use]
pub const fn verify_dyadic_row_parity(
    coefficients: &[u128],
    column: &[u128],
    depth: u32,
) -> CertVerdict<bool> {
    if coefficients.is_empty() || coefficients.len() != column.len() {
        return CertVerdict::Reject;
    }
    if coefficients.len() > 30 || depth >= u128::BITS {
        return CertVerdict::Overflow;
    }
    let sum = row_sum(coefficients, column);
    if depth != 0 && !congruent(sum, 0, depth) {
        return CertVerdict::Reject;
    }
    CertVerdict::Accept(!congruent(sum, 0, depth + 1))
}

/// Inner product over the binary field. Bit zero is coordinate zero.
///
/// All 128 coordinates participate. For a shorter vector, zero the unused
/// coordinates before packing. A false result is an exact zero, not a refusal.
#[must_use]
pub const fn binary_dot(left: u128, right: u128) -> bool {
    let mut x = left & right;
    x ^= x >> 64;
    x ^= x >> 32;
    x ^= x >> 16;
    x ^= x >> 8;
    x ^= x >> 4;
    x ^= x >> 2;
    x ^= x >> 1;
    x & 1 != 0
}

const fn inverse_row(row: u128, columns: &[u128], i: usize) -> bool {
    let mut valid = true;
    let mut j = 0;
    while j < columns.len() {
        valid &= binary_dot(row, columns[j]) == (i == j);
        j += 1;
    }
    valid
}

const fn fits_width(bits: u128, n: usize) -> bool {
    n == 128 || bits >> n == 0
}

/// Check a square binary matrix against proposed inverse columns.
///
/// Bit zero is coordinate zero. Unequal or empty slices and nonzero padding
/// on either side yield `Reject`. Dimensions above 128 yield `Overflow`.
/// A bad inverse alone gives no evidence that the matrix is singular.
#[must_use]
pub const fn verify_binary_inverse(rows: &[u128], columns: &[u128]) -> CertVerdict<()> {
    let n = rows.len();
    if n == 0 || n != columns.len() {
        return CertVerdict::Reject;
    }
    if n > 128 {
        return CertVerdict::Overflow;
    }
    let mut valid = true;
    let mut i = 0;
    while i < n {
        valid &= fits_width(rows[i] | columns[i], n);
        valid &= inverse_row(rows[i], columns, i);
        i += 1;
    }
    if valid {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

/// Least `V >= 3` where the minimum determinant valuation equals that at `z = 0`.
///
/// Take `3n` columns indexed by nonnegative `x, z`, with entries `x^i (9^x U^z)^l`
/// for `0 <= i < n`, `l = 0, 1, 2` and common `U` with `v2(U - 1) = V`.
/// Returns `None` for order zero.
///
/// ```
/// use max_arith::dyadic_jet_onset;
/// assert_eq!(dyadic_jet_onset(3), Some(25));
/// ```
#[must_use]
pub fn dyadic_jet_onset(order: u64) -> Option<u128> {
    if order == 0 {
        return None;
    }
    if order == 1 {
        return Some(3);
    }

    // The pinned Aeneas backend leaves count_ones opaque. Capture all 64 bits.
    let mut remaining = order - 1;
    let mut ones = 0_u64;
    while remaining != 0 {
        ones += remaining % 2;
        remaining /= 2;
    }
    let n = u128::from(order);
    Some(11 * n - 5 - u128::from(ones) - 2 * (n % 2))
}

#[cfg(test)]
mod tests {
    use super::*;
    use CertVerdict::{Accept, Overflow, Reject};

    #[test]
    fn jet_onset_handles_the_coupled_base_case_and_odd_cancellation() {
        assert_eq!(dyadic_jet_onset(0), None);
        for (n, onset) in [
            (1, 3),
            (2, 16),
            (3, 25),
            (4, 37),
            (129, 1411),
            (1025, 11267),
        ] {
            assert_eq!(dyadic_jet_onset(n), Some(onset));
        }
    }

    #[test]
    fn jet_onset_matches_all_small_reciprocal_denominators() {
        // Logarithmic derivative of (1 - 19z + 90z²)^(-n). At order 21
        // even the intermediate products still fit in u128.
        for order in 2..=21_u64 {
            let n = u128::from(order);
            let (mut prev, mut current) = (0_u128, 1_u128);
            let mut largest = 7 * n;
            for j in 1..n {
                let next = 19 * (n + j - 1) * current - 90 * (2 * n + j - 2) * prev;
                assert_eq!(next % j, 0);
                (prev, current) = (current, next / j);
                largest = largest.max(7 * n + 4 * j - u128::from(current.trailing_zeros()));
            }
            assert_eq!(dyadic_jet_onset(order), Some(largest - 1));
        }
    }

    #[test]
    fn jet_onset_preserves_long_carries_and_widens_before_multiplying() {
        for bit in 1..64 {
            let power = 1_u64 << bit;
            for n in [power - 1, power, power + 1, u64::MAX - power, u64::MAX] {
                if n > 1 {
                    let expected = 11 * u128::from(n)
                        - 5
                        - u128::from((n - 1).count_ones())
                        - 2 * u128::from(n & 1);
                    assert_eq!(dyadic_jet_onset(n), Some(expected));
                }
            }
        }
    }

    #[test]
    fn packed_identity_and_cancellation() {
        for i in 0..128 {
            for j in 0..128 {
                assert_eq!(binary_dot(1 << i, 1 << j), i == j);
            }
        }
        assert!(!binary_dot(u128::MAX, u128::MAX));
        assert!(binary_dot(u128::MAX, u128::MAX >> 1));
    }

    #[test]
    fn packed_product_agrees_with_signed_row_parity() {
        let a = [u128::MAX, 2, 3, 1 << 127, 5, 0, 1];
        let pack = |words: &[u128]| {
            words
                .iter()
                .enumerate()
                .fold(0, |acc, (i, x)| acc | ((x & 1) << i))
        };
        for mask in 0..1u128 << a.len() {
            let b: [u128; 7] = core::array::from_fn(|i| (mask >> i) & 1);
            assert_eq!(
                verify_dyadic_row_parity(&a, &b, 0),
                Accept(binary_dot(pack(&a), mask))
            );
        }
    }

    #[test]
    fn inverse_shape_padding_and_orientation() {
        assert_eq!(verify_binary_inverse(&[], &[]), Reject);
        assert_eq!(verify_binary_inverse(&[1], &[]), Reject);
        assert_eq!(verify_binary_inverse(&[1; 129], &[1; 128]), Reject);
        assert_eq!(verify_binary_inverse(&[1; 129], &[1; 129]), Overflow);
        assert_eq!(verify_binary_inverse(&[3], &[1]), Reject);
        assert_eq!(verify_binary_inverse(&[1], &[3]), Reject);
        assert_eq!(verify_binary_inverse(&[2], &[2]), Reject);
        assert_eq!(verify_binary_inverse(&[1], &[1]), Accept(()));
        assert_eq!(verify_binary_inverse(&[3, 2], &[1, 3]), Accept(()));
        assert_eq!(verify_binary_inverse(&[3, 2], &[3, 2]), Reject);
        let mut rows: [u128; 128] = core::array::from_fn(|i| 1 << i);
        assert_eq!(verify_binary_inverse(&rows, &rows), Accept(()));
        rows[127] = 0;
        assert_eq!(verify_binary_inverse(&rows, &rows), Reject);
    }

    #[test]
    fn raw_block_residues() {
        for (g, u) in [
            (0_u128, 0_u128),
            (9, 4097),
            (81, 4097),
            (u128::MAX, 1 << 127),
        ] {
            for x in 0_u32..30 {
                for z in 0..3 {
                    for degree in 0..10 {
                        for branch in 0..3 {
                            let expected = u128::from(x)
                                .wrapping_pow(degree)
                                .wrapping_mul(g.wrapping_pow(x * branch))
                                .wrapping_mul(u.wrapping_pow(z * branch));
                            assert_eq!(
                                dyadic_block_entry(
                                    g,
                                    u,
                                    x.into(),
                                    z.into(),
                                    degree.into(),
                                    branch.into()
                                ),
                                expected
                            );
                        }
                    }
                }
            }
        }
        // Truncating a coordinate or exponent to u32 changes these residues.
        assert_eq!(dyadic_block_entry(2, 1, 1 << 64, 0, 0, 1), 0);
        assert_eq!(dyadic_block_entry(1, 2, 0, 1 << 64, 0, 1), 0);
        assert_eq!(dyadic_block_entry(1, 1, 2, 0, 1 << 64, 0), 0);
        assert_eq!(dyadic_block_entry(2, 1, 1, 0, 0, 1 << 64), 0);
    }

    // Same row order, odd transform and nine witnesses as DyadicIndexThree.raw_sharp.
    #[test]
    fn order_three_depth_four_replay() {
        let transform = [
            [1, 0, 0, 0, 0, 0, 0, 0, 0],
            [0, 1, 0, 0, 0, 0, 0, 0, 0],
            [0, -1, 1, 0, 0, 0, 0, 0, 0],
            [-1, -8, 0, 1, 0, 0, 0, 0, 0],
            [0, -1, -8, 0, 1, 0, 0, 0, 0],
            [0, -15, 15, 0, -1, 1, 0, 0, 0],
            [0, 217, 136, 0, -218, 56, 1, 0, 0],
            [17, 200, -512, -18, 320, -448, 120, 1, 0],
            [0, 138, 289, 0, 364, -354, -374, 0, 1],
        ]
        .map(|row| row.map(|x: i128| x as u128));
        let scales = [0, 0, 1, 4, 4, 4, 8, 9, 9];
        assert_eq!(scales.iter().sum::<u32>(), 39);
        let rows = transform.map(|r| r.iter().rev().fold(0, |a, x| 2 * a + (x & 1)));
        let inverse = [137, 374, 292, 8, 48, 32, 64, 128, 256];
        assert_eq!(verify_binary_inverse(&rows, &inverse), Accept(()));
        let mut minor = [0; 9];
        let selected = [0, 1, 2, 9, 10, 7, 11, 18, 3];
        for j in 0..27 {
            let column = [
                (0, 0),
                (1, 0),
                (2, 0),
                (0, 1),
                (1, 1),
                (2, 1),
                (1, 2),
                (0, 2),
                (2, 2),
            ]
            .map(|(degree, branch)| dyadic_block_entry(9, 17, j % 9, j / 9, degree, branch));
            for i in 0..9 {
                let Accept(bit) = verify_dyadic_row_parity(&transform[i], &column, scales[i])
                else {
                    panic!("failed at row {i}, column {j}");
                };
                if let Some(k) = selected.iter().position(|&v| v == j) {
                    minor[i] |= u128::from(bit) << k;
                }
            }
        }
        let witness = [1, 3, 5, 9, 27, 39, 77, 129, 288];
        assert_eq!(verify_binary_inverse(&minor, &witness), Accept(()));
        minor[8] ^= 1 << 8;
        assert_eq!(verify_binary_inverse(&minor, &witness), Reject);
    }

    const GRID: DyadicProjection = DyadicProjection {
        a: 9,
        b: 25,
        c: 257 * 257,
        r: 1,
        k: 3,
        s: 3,
    };

    #[test]
    fn sharp_grid_seven_fails_eight_attains() {
        let shallow = DyadicProjection {
            c: 191 * 191,
            ..GRID
        };
        assert_eq!(verify_dyadic_projection(&shallow), Reject);
        let Accept(v) = verify_dyadic_projection(&GRID) else {
            panic!("depth eight suffices");
        };
        assert_eq!(v.projection(), &GRID);
        assert_eq!(v.determinant_depth(), 15);
        for changed in [
            DyadicProjection { r: 0, ..GRID },
            DyadicProjection { k: 2, ..GRID },
            DyadicProjection { s: 4, ..GRID },
        ] {
            assert_eq!(verify_dyadic_projection(&changed), Reject);
        }
    }

    #[test]
    fn full_word_checks_the_high_bit_and_bounds_the_work() {
        // Repeated squaring of an odd number gains at least one bit per step.
        // The exact left side is A^(2^128) even though r + 1 cannot fit.
        let a = 1 + (1 << 43);
        let p = DyadicProjection {
            a,
            b: 1,
            c: a,
            r: u128::MAX,
            k: 0,
            s: 43,
        };
        let Accept(v) = verify_dyadic_projection(&p) else {
            panic!("odd base raised to 2^128");
        };
        assert_eq!(v.determinant_depth(), 215);
        assert_eq!(
            verify_dyadic_projection(&DyadicProjection {
                c: a ^ (1 << 127),
                ..p
            }),
            Reject
        );
        for s in [44, u32::MAX] {
            assert_eq!(
                verify_dyadic_projection(&DyadicProjection { s, ..p }),
                Overflow
            );
        }
        assert_eq!(
            verify_dyadic_projection(&DyadicProjection { s: 0, ..p }),
            Reject
        );
    }

    #[test]
    fn small_projections_match_unreduced_integer_powers() {
        for s in 1..=4 {
            let base = 1u128 << s;
            let modulus = 1u128 << (3 * s - 1);
            for a in [0u128, 1, 3, 9, 17, 25] {
                for b in [1u128, 2, 5, 9, 17, 25] {
                    for r in 0..=5 {
                        for k in 0..=5 {
                            for c in 0..=33 {
                                let p = DyadicProjection {
                                    a,
                                    b,
                                    c,
                                    r: r.into(),
                                    k: k.into(),
                                    s,
                                };
                                let valid = a % base == 1
                                    && b % base == 1
                                    && a.pow(r) * c % modulus == b.pow(k) % modulus;
                                assert_eq!(
                                    matches!(verify_dyadic_projection(&p), Accept(_)),
                                    valid,
                                    "{p:?}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn odd_transform_for_the_three_row_block() {
        // Rows of H on raw x = 0, 1, 2 with (g,U) = (9,1).
        let h = [[1, 0, 0], [u128::MAX, 1, 0], [9, (-10i128) as u128, 1]];
        for x in 0..3 {
            let col = [1, 9u128.pow(x), 81u128.pow(x)];
            for (row, depth) in h.iter().zip([0, 3, 7]) {
                assert_eq!(verify_dyadic_row(row, &col, depth), Accept(()));
            }
        }
        assert_eq!(verify_dyadic_row(&h[2], &[1, 81, 6561], 8), Reject);
        assert_eq!(verify_dyadic_row(&h[2], &[1, 81, 6560], 7), Reject);
    }

    #[test]
    fn row_shape_and_full_word_boundary() {
        assert_eq!(verify_dyadic_row(&[], &[], 0), Reject);
        assert_eq!(verify_dyadic_row(&[1, 2], &[1], 0), Reject);
        assert_eq!(verify_dyadic_row(&[0; 19], &[0; 19], 1), Overflow);
        assert_eq!(verify_dyadic_row(&[0], &[0], 129), Overflow);
        assert_eq!(
            verify_dyadic_row(&[u128::MAX; 18], &[1 << 127; 18], 128),
            Accept(())
        );
        assert_eq!(verify_dyadic_row(&[u128::MAX], &[1 << 127], 128), Reject);
        assert_eq!(
            verify_dyadic_row(&[u128::MAX], &[1 << 127], 127),
            Accept(())
        );
        for d in 0..=128 {
            let col = [3, u128::MAX, 2, 1];
            let h = [u128::MAX, 1, 2, 0];
            assert_eq!(verify_dyadic_row(&h, &col, d), Accept(()));
            for bit in 0..128 {
                let perturbed = [h[0], h[1], h[2], 1 << bit];
                assert_eq!(
                    verify_dyadic_row(&perturbed, &col, d),
                    if bit >= d { Accept(()) } else { Reject }
                );
            }
        }
    }

    #[test]
    fn normalized_parity_reserves_one_bit_and_rejects_bad_shapes_first() {
        assert_eq!(verify_dyadic_row_parity(&[], &[], 128), Reject);
        assert_eq!(verify_dyadic_row_parity(&[0; 31], &[1], 0), Reject);
        assert_eq!(verify_dyadic_row_parity(&[0; 31], &[0; 31], 1), Overflow);
        assert_eq!(verify_dyadic_row_parity(&[0], &[0], 128), Overflow);
        assert_eq!(verify_dyadic_row_parity(&[1], &[1], u32::MAX), Overflow);
        let mut column = [1 << 127; 30];
        let check = |v: &[u128]| verify_dyadic_row_parity(&[u128::MAX; 30], v, 127);
        assert_eq!(check(&column), Accept(false));
        column[29] = 0;
        assert_eq!(check(&column), Accept(true));
        column[29] = 1;
        assert_eq!(check(&column), Reject);
    }

    #[test]
    fn normalized_parity_separates_the_first_nonzero_bit_after_cancellation() {
        for depth in 0..128 {
            for bit in 0..128 {
                let expected = if bit < depth {
                    Reject
                } else {
                    Accept(bit == depth)
                };
                let row = [u128::MAX, 1, 1 << bit];
                assert_eq!(
                    verify_dyadic_row_parity(&row, &[7, 7, u128::MAX], depth),
                    expected
                );
            }
        }
    }

    #[test]
    fn distinct_thresholds_bind_the_common_bases_and_rows() {
        for (rows, depth, target) in [(DyadicRows::Nine, 11, 45), (DyadicRows::Eighteen, 15, 127)] {
            // The exact failing determinants use (9, 1, 1 + 2^(depth-1)).
            let p = DyadicProjection {
                a: 9,
                b: 1,
                c: 1 + (1 << depth),
                r: 0,
                k: 0,
                s: 3,
            };
            for changed in [
                DyadicProjection {
                    c: 1 + (1 << (depth - 1)),
                    ..p
                },
                DyadicProjection { r: 1, ..p },
                DyadicProjection { s: 4, ..p },
                DyadicProjection { s: 2, ..p },
                DyadicProjection { b: 5, ..p },
            ] {
                assert_eq!(verify_dyadic_threshold(&changed, rows), Reject);
            }
            for good in [
                p,
                DyadicProjection {
                    a: 9,
                    b: 9,
                    r: u128::MAX,
                    k: u128::MAX,
                    ..p
                },
                DyadicProjection { a: 1, s: 128, ..p },
            ] {
                let Accept(proof) = verify_dyadic_threshold(&good, rows) else {
                    panic!("valid projection {good:?}");
                };
                assert_eq!(proof.rows(), rows);
                assert_eq!(proof.projection(), &good);
                assert_eq!(proof.determinant_depth(), target);
            }
            assert_eq!(
                verify_dyadic_threshold(&DyadicProjection { s: 129, ..p }, rows),
                Overflow
            );
        }
    }
}
