//! Homogeneous Bernstein arithmetic for the cleared B9 pencil products.

use super::{Cell, CoverError, GRID, Pencil, Row, Test, layout};
use num_bigint::{BigInt, Sign};
use std::array;
use std::ops::{Index, IndexMut};

#[derive(Clone, Copy)]
enum Factor {
    Unit,
    Speed,
    Ratio,
    Pivot,
}

use Factor::*;

#[derive(Clone, Copy)]
enum Coordinate {
    One,
    X,
    Y,
    Z,
    P,
    B,
    H,
    K,
}

use Coordinate::*;

// Each entry of 5L has at most three terms. Factors represent 1, rho, t and beta.
#[derive(Clone, Copy)]
struct Term(i64, Factor, Coordinate);

const ZERO: Term = Term(0, Unit, One);
type Entry = [Term; 3];

fn single(c: i64, f: Factor, x: Coordinate) -> Entry {
    [Term(c, f, x), ZERO, ZERO]
}

fn pencil(block: Pencil) -> [[Entry; 3]; 3] {
    let r = match block {
        Pencil::Lower14 | Pencil::Lower23 => Unit,
        Pencil::Upper14 | Pencil::Upper23 => Speed,
    };
    let (a, e, b, u) = match block {
        Pencil::Lower14 | Pencil::Upper14 => (
            [Term(20, r, Z), Term(-20, r, P), Term(-5, Unit, One)],
            single(10, r, H),
            [Term(7, Unit, One), Term(-20, r, B), ZERO],
            single(5, Unit, Z),
        ),
        Pencil::Lower23 | Pencil::Upper23 => (
            [Term(20, r, P), Term(-5, Unit, One), ZERO],
            single(10, r, K),
            [Term(7, Unit, One), Term(-20, r, Z), Term(20, r, B)],
            single(5, Ratio, Z),
        ),
    };
    let v = single(-5, Unit, Y);
    [[a, e, u], [e, b, v], [u, v, single(5, Pivot, One)]]
}

/// Signed 256-bit two's-complement stack integer (`|x| < 2^255`).
///
/// Holds all `Form` entries (`rows.len() <= 32`, `|entry| < 2^183`) and all
/// homogeneous Bernstein factor products (`|product| < 2^233`) without heap allocation.
#[derive(Clone, Copy, Default, Eq, PartialEq)]
struct I256([u64; 4]);

impl I256 {
    const ZERO: Self = Self([0; 4]);

    #[inline]
    const fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[inline]
    const fn is_negative(self) -> bool {
        (self.0[3] >> 63) != 0
    }

    #[inline]
    fn add_words(&mut self, rhs: [u64; 4]) {
        let mut carry = 0_u64;
        for (dst, r) in self.0.iter_mut().zip(rhs) {
            let (s0, c0) = (*dst).overflowing_add(r);
            let (s1, c1) = s0.overflowing_add(carry);
            *dst = s1;
            carry = u64::from(c0) + u64::from(c1);
        }
    }

    #[inline]
    fn sub_words(&mut self, rhs: [u64; 4]) {
        let mut borrow = 0_u64;
        for (dst, r) in self.0.iter_mut().zip(rhs) {
            let (d0, b0) = (*dst).overflowing_sub(r);
            let (d1, b1) = d0.overflowing_sub(borrow);
            *dst = d1;
            borrow = u64::from(b0) + u64::from(b1);
        }
    }

    /// Add `neg ? -(w * factor) : +(w * factor)` where `w: u128`, `factor: u64`.
    #[inline]
    fn add_signed_u128_u64(&mut self, neg: bool, w: u128, factor: u64) {
        if w == 0 || factor == 0 {
            return;
        }
        let w0 = w as u64;
        let w1 = (w >> 64) as u64;
        let f = u128::from(factor);
        let p0 = u128::from(w0) * f;
        let p1 = u128::from(w1) * f + (p0 >> 64);
        let prod = [p0 as u64, p1 as u64, (p1 >> 64) as u64, 0];
        if neg {
            self.sub_words(prod);
        } else {
            self.add_words(prod);
        }
    }

    /// Add `a * b` for signed `i128` operands into this 256-bit accumulator.
    #[inline]
    fn add_mul_i128(&mut self, a: i128, b: i128) {
        if a == 0 || b == 0 {
            return;
        }
        let neg = (a < 0) != (b < 0);
        let prod = mul_u128_wide(a.unsigned_abs(), b.unsigned_abs());
        if neg {
            self.sub_words(prod);
        } else {
            self.add_words(prod);
        }
    }

    #[inline]
    fn abs_words(self) -> (bool, [u64; 4]) {
        if !self.is_negative() {
            return (false, self.0);
        }
        let mut out = [0_u64; 4];
        let mut carry = 1_u64;
        for (dst, &w) in out.iter_mut().zip(&self.0) {
            let (s, c) = (!w).overflowing_add(carry);
            *dst = s;
            carry = u64::from(c);
        }
        (true, out)
    }

    #[cfg(test)]
    fn from_bigint(v: &BigInt) -> Self {
        let (sign, digits) = v.to_u64_digits();
        assert!(digits.len() <= 4, "I256 overflow from BigInt");
        let mut words = [0_u64; 4];
        words[..digits.len()].copy_from_slice(&digits);
        let mut out = Self::ZERO;
        if sign == Sign::Minus {
            out.sub_words(words);
        } else {
            out.add_words(words);
        }
        out
    }

    #[cfg(test)]
    fn add_signed_mul_i256_i128(&mut self, a: Self, b: i128) {
        if a.is_zero() || b == 0 {
            return;
        }
        let (a_neg, aw) = a.abs_words();
        let neg = a_neg != (b < 0);
        let bw = b.unsigned_abs();
        let b_limbs = [bw as u64, (bw >> 64) as u64];
        let mut prod = [0_u64; 4];
        for (i, &ai) in aw.iter().enumerate() {
            let ai = u128::from(ai);
            let mut carry = 0_u128;
            for (j, &bj) in b_limbs.iter().enumerate() {
                if i + j >= 4 {
                    break;
                }
                let sum = u128::from(prod[i + j]) + ai * u128::from(bj) + carry;
                prod[i + j] = sum as u64;
                carry = sum >> 64;
            }
            if i + 2 < 4 {
                prod[i + 2] = prod[i + 2].wrapping_add(carry as u64);
            }
        }
        if neg {
            self.sub_words(prod);
        } else {
            self.add_words(prod);
        }
    }
}

#[inline]
fn mul_u128_wide(a: u128, b: u128) -> [u64; 4] {
    let a0 = a as u64 as u128;
    let a1 = a >> 64;
    let b0 = b as u64 as u128;
    let b1 = b >> 64;
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid0 = (p00 >> 64) + (p01 as u64 as u128) + (p10 as u64 as u128);
    let mid1 = (mid0 >> 64) + (p01 >> 64) + (p10 >> 64) + (p11 as u64 as u128);
    let hi = (mid1 >> 64) + (p11 >> 64);
    [p00 as u64, mid0 as u64, mid1 as u64, hi as u64]
}

/// Signed 512-bit two's-complement stack integer (`|x| < 2^511`).
///
/// Holds any shifted Bernstein matrix entry (`<= 10 * 2^183 * 2^233 < 2^420`).
#[derive(Clone, Copy, Default)]
struct I512([u64; 8]);

impl I512 {
    const ZERO: Self = Self([0; 8]);

    #[inline]
    const fn is_negative(self) -> bool {
        (self.0[7] >> 63) != 0
    }

    #[inline]
    fn is_positive(self) -> bool {
        !self.is_negative() && self.0.iter().any(|&w| w != 0)
    }

    #[inline]
    fn add_mul_i256(&mut self, a: I256, b: I256) {
        if a.is_zero() || b.is_zero() {
            return;
        }
        let (a_neg, aw) = a.abs_words();
        let (b_neg, bw) = b.abs_words();
        let mut prod = [0_u64; 8];
        for (i, &ai) in aw.iter().enumerate() {
            if ai == 0 {
                continue;
            }
            let ai = u128::from(ai);
            let mut carry = 0_u128;
            for (j, &bj) in bw.iter().enumerate() {
                let sum = u128::from(prod[i + j]) + ai * u128::from(bj) + carry;
                prod[i + j] = sum as u64;
                carry = sum >> 64;
            }
            prod[i + 4] = prod[i + 4].wrapping_add(carry as u64);
        }
        if a_neg != b_neg {
            let mut borrow = 0_u64;
            for (dst, r) in self.0.iter_mut().zip(prod) {
                let (d0, b0) = (*dst).overflowing_sub(r);
                let (d1, b1) = d0.overflowing_sub(borrow);
                *dst = d1;
                borrow = u64::from(b0) + u64::from(b1);
            }
        } else {
            let mut carry = 0_u64;
            for (dst, r) in self.0.iter_mut().zip(prod) {
                let (s0, c0) = (*dst).overflowing_add(r);
                let (s1, c1) = s0.overflowing_add(carry);
                *dst = s1;
                carry = u64::from(c0) + u64::from(c1);
            }
        }
    }

    fn write_to_bigint(self, dst: &mut BigInt) {
        let neg = self.is_negative();
        let mut words = self.0;
        if neg {
            let mut carry = 1_u64;
            for w in &mut words {
                let (s, c) = (!*w).overflowing_add(carry);
                *w = s;
                carry = u64::from(c);
            }
        }
        let mut digits = [0_u32; 16];
        for (i, &w) in words.iter().enumerate() {
            digits[2 * i] = w as u32;
            digits[2 * i + 1] = (w >> 32) as u32;
        }
        let Some(top) = digits.iter().rposition(|&d| d != 0) else {
            dst.assign_from_slice(Sign::NoSign, &[]);
            return;
        };
        let sign = if neg { Sign::Minus } else { Sign::Plus };
        dst.assign_from_slice(sign, &digits[..=top]);
    }
}

/// One canonical entry for each unordered coordinate pair.
#[derive(Clone)]
struct Matrix([BigInt; 36]);

impl Default for Matrix {
    fn default() -> Self {
        Self(array::from_fn(|_| BigInt::ZERO))
    }
}

impl Index<(usize, usize)> for Matrix {
    type Output = BigInt;

    fn index(&self, (i, j): (usize, usize)) -> &Self::Output {
        &self.0[layout::coordinate(i, j)]
    }
}

impl IndexMut<(usize, usize)> for Matrix {
    fn index_mut(&mut self, (i, j): (usize, usize)) -> &mut Self::Output {
        &mut self.0[layout::coordinate(i, j)]
    }
}

// Ten unordered products of (1, rho, t, beta), each in upper-triangle order.
struct Form([[I256; 36]; 10]);

impl Default for Form {
    fn default() -> Self {
        Self([[I256::ZERO; 36]; 10])
    }
}

impl Form {
    #[inline]
    fn add_u128(&mut self, neg: bool, weight: u128, Term(a, f, x): Term, Term(b, g, y): Term) {
        let (i, j) = (x as usize, y as usize);
        let (k, l) = (f as usize, g as usize);
        // Store twice the symmetric matrix. Each cross term enters only once.
        let coeff = a * b * if i == j { 2 } else { 1 };
        let entry = &mut self.0[layout::factor(k, l)][layout::coordinate(i, j)];
        entry.add_signed_u128_u64(neg != (coeff < 0), weight, coeff.unsigned_abs());
    }

    fn contract_u128<const N: usize>(
        &mut self,
        neg: bool,
        weight: u128,
        v: &[i16],
        a: &[[Entry; N]; N],
        b: &[[Entry; 3]; 3],
    ) {
        for (i, &vi) in v.iter().enumerate() {
            if vi == 0 {
                continue;
            }
            for (j, &vj) in v.iter().enumerate() {
                if vj == 0 {
                    continue;
                }
                let vv = i64::from(vi) * i64::from(vj);
                for x in a[i / 3][j / 3] {
                    if x.0 != 0 {
                        for y in b[i % 3][j % 3] {
                            if y.0 != 0 {
                                let (ci, cj) = (x.2 as usize, y.2 as usize);
                                let (fk, fl) = (x.1 as usize, y.1 as usize);
                                let coeff = vv * x.0 * y.0 * if ci == cj { 2 } else { 1 };
                                let entry =
                                    &mut self.0[layout::factor(fk, fl)][layout::coordinate(ci, cj)];
                                entry.add_signed_u128_u64(
                                    neg != (coeff < 0),
                                    weight,
                                    coeff.unsigned_abs(),
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    #[cfg(test)]
    fn contract<const N: usize>(
        &mut self,
        weight: &BigInt,
        v: &[impl Copy + Into<i32>],
        a: &[[Entry; N]; N],
        b: &[[Entry; 3]; 3],
    ) {
        let w = I256::from_bigint(weight);
        for (i, &vi) in v.iter().enumerate() {
            let vi: i32 = vi.into();
            if vi == 0 {
                continue;
            }
            for (j, &vj) in v.iter().enumerate() {
                let vj: i32 = vj.into();
                if vj == 0 {
                    continue;
                }
                let vv = i128::from(vi) * i128::from(vj);
                for x in a[i / 3][j / 3] {
                    if x.0 != 0 {
                        for y in b[i % 3][j % 3] {
                            if y.0 != 0 {
                                let (ci, cj) = (x.2 as usize, y.2 as usize);
                                let (fk, fl) = (x.1 as usize, y.1 as usize);
                                let coeff = vv
                                    * i128::from(x.0)
                                    * i128::from(y.0)
                                    * if ci == cj { 2 } else { 1 };
                                let entry =
                                    &mut self.0[layout::factor(fk, fl)][layout::coordinate(ci, cj)];
                                entry.add_signed_mul_i256_i128(w, coeff);
                            }
                        }
                    }
                }
            }
        }
    }

    fn shifted(rows: &[Row], margin: u128) -> Self {
        debug_assert!(rows.len() <= 32);
        let mut form = Self::default();
        // -25 times the proposed nonnegative combination, less 25 epsilon I.
        for row in rows {
            match row.test {
                Test::MinusG1 | Test::G2 => {
                    let (neg, x, y, h, k, p) = match row.test {
                        Test::MinusG1 => (false, X, Y, H, K, P),
                        _ => (true, Y, X, K, H, B),
                    };
                    for term in [
                        Term(25, Unit, x),
                        Term(25, Unit, k),
                        Term(25, Ratio, y),
                        Term(25, Ratio, h),
                    ] {
                        form.add_u128(neg, row.weight, Term(1, Unit, x), term);
                    }
                    form.add_u128(neg, row.weight, Term(-25, Unit, Z), Term(1, Unit, p));
                    form.add_u128(neg, row.weight, Term(25, Ratio, Z), Term(1, Ratio, p));
                }
                Test::Square(block, v) => {
                    let a = pencil(block);
                    form.contract_u128(true, row.weight, &v, &a, &a);
                }
                Test::Mixed(v) => form.contract_u128(
                    true,
                    row.weight,
                    &v,
                    &pencil(Pencil::Lower14),
                    &pencil(Pencil::Lower23),
                ),
                Test::WithY(block, v) => form.contract_u128(
                    true,
                    row.weight,
                    &v,
                    &[[single(5, Unit, Y)]],
                    &pencil(block),
                ),
            }
        }
        let unit_slot = layout::factor(Unit as usize, Unit as usize);
        for i in 0..8 {
            form.0[unit_slot][layout::coordinate(i, i)].add_signed_u128_u64(true, margin, 50);
        }
        form
    }
}

// Coefficients of (1, rho, t, beta) times a common positive polynomial.
// For rho = X/R and t = V/T clear by 10^9 * 120 X(7R-5X) * R * T.
// The two barycentric weights on each axis are independent. Binomial
// normalizers are positive and need not be divided out for a sign test.
fn factors(cell: Cell) -> [[[i128; 2]; 4]; 4] {
    let grid = i128::from(GRID);
    let grid2 = grid * grid;
    let pivot_term = 229_268_907_503i128 * grid2 * grid2;
    let x = [i128::from(cell.rho.lo), i128::from(cell.rho.hi)];
    let t = [i128::from(cell.t.lo), i128::from(cell.t.hi)];
    let mut out = [[[0_i128; 2]; 4]; 4];
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                let d = 120_000_000_000i128 * x[i] * (7 * grid - 5 * x[j]);
                let n = i + j + k;
                let unit_v = d * grid2;
                let speed_v = d * x[k] * grid;
                for (l, &v) in t.iter().enumerate() {
                    out[Unit as usize][n][l] += unit_v;
                    out[Speed as usize][n][l] += speed_v;
                    out[Ratio as usize][n][l] += d * grid * v;
                    out[Pivot as usize][n][l] += pivot_term;
                }
            }
        }
    }
    out
}

/// Precompute all 10 unordered pairwise products of the 4 homogeneous basis factors in `I256`.
fn factor_products(cell: Cell) -> [[I256; 21]; 10] {
    let basis = factors(cell);
    let mut table = [[I256::ZERO; 21]; 10];
    for (k, a) in basis.iter().enumerate() {
        for (l, b) in basis.iter().enumerate().skip(k) {
            let slot = &mut table[layout::factor(k, l)];
            for (i, &u) in a.iter().flatten().enumerate() {
                for (j, &v) in b.iter().flatten().enumerate() {
                    slot[(i / 2 + j / 2) * 3 + i % 2 + j % 2].add_mul_i128(u, v);
                }
            }
        }
    }
    table
}

// Fraction-free symmetric elimination. Each divisor is the previous positive
// leading minor. Bareiss divisibility is exact, including at singular inputs.
fn positive_in_place(
    a: &mut Matrix,
    previous: &mut BigInt,
    cross: &mut BigInt,
) -> Result<(), usize> {
    previous.assign_from_slice(Sign::Plus, &[1]);
    for k in 0..8 {
        if a[(k, k)].sign() != Sign::Plus {
            return Err(k);
        }
        let pivot = std::mem::take(&mut a[(k, k)]);
        for i in k + 1..8 {
            let aki_slot = layout::coordinate(k, i);
            for j in i..8 {
                let akj_slot = layout::coordinate(k, j);
                let dst_slot = layout::coordinate(i, j);
                cross.clone_from(&a.0[aki_slot]);
                *cross *= &a.0[akj_slot];
                a.0[dst_slot] *= &pivot;
                a.0[dst_slot] -= &*cross;
                if k > 0 {
                    a.0[dst_slot] /= &*previous;
                }
            }
        }
        *previous = pivot;
    }
    Ok(())
}

#[cfg(test)]
fn positive(mut a: Matrix) -> Result<(), usize> {
    let mut previous = BigInt::ZERO;
    let mut cross = BigInt::ZERO;
    positive_in_place(&mut a, &mut previous, &mut cross)
}

#[cfg(test)]
fn coefficients(cell: Cell, rows: &[Row], margin: u128) -> Vec<Matrix> {
    expand(cell, &Form::shifted(rows, margin))
}

#[cfg(test)]
fn expand(cell: Cell, form: &Form) -> Vec<Matrix> {
    let table = factor_products(cell);
    let mut out = vec![Matrix::default(); 21];
    for (m, matrix) in out.iter_mut().enumerate() {
        fill_matrix(form, &table, m, matrix);
    }
    out
}

fn fill_matrix(form: &Form, table: &[[I256; 21]; 10], m: usize, dst: &mut Matrix) {
    for (slot, dst_entry) in dst.0.iter_mut().enumerate() {
        let mut acc = I512::ZERO;
        for (form_row, prod_row) in form.0.iter().zip(table) {
            acc.add_mul_i256(form_row[slot], prod_row[m]);
        }
        acc.write_to_bigint(dst_entry);
    }
}

pub(super) fn verify(
    cell: Cell,
    rows: &[Row],
    margin: u128,
    node: usize,
) -> Result<(), CoverError> {
    let form = Form::shifted(rows, margin);
    let table = factor_products(cell);
    let mut matrix = Matrix::default();
    let mut previous = BigInt::ZERO;
    let mut cross = BigInt::ZERO;
    let diag0 = layout::coordinate(0, 0);
    for m in 0..21 {
        // Fast reject on pivot 0 directly in stack I512 before populating the other 35 BigInts.
        let mut p0 = I512::ZERO;
        for (form_row, prod_row) in form.0.iter().zip(&table) {
            p0.add_mul_i256(form_row[diag0], prod_row[m]);
        }
        if !p0.is_positive() {
            return Err(CoverError::Inconclusive {
                node,
                rho: m / 3,
                t: m % 3,
                pivot: 0,
            });
        }
        fill_matrix(&form, &table, m, &mut matrix);
        positive_in_place(&mut matrix, &mut previous, &mut cross).map_err(|pivot| {
            CoverError::Inconclusive {
                node,
                rho: m / 3,
                t: m % 3,
                pivot,
            }
        })?;
    }
    Ok(())
}

#[cfg(test)]
fn quadratic(matrix: &Matrix, x: [i64; 8]) -> BigInt {
    let mut value = BigInt::ZERO;
    for i in 0..8 {
        for j in 0..8 {
            value += &matrix[(i, j)] * x[i] * x[j];
        }
    }
    value
}

#[cfg(test)]
mod separators;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certs::kyp_stein::rank_one::moment_cover::{Region, root};
    use proptest::prelude::*;

    #[test]
    fn positive_diagonals_can_hide_a_singular_or_indefinite_tail() {
        for last in [0, 1, 2] {
            let mut a = Matrix::default();
            for i in 0..8 {
                a[(i, i)] = BigInt::from(1);
            }
            a[(0, 7)] = BigInt::from(last);
            assert_eq!(positive(a), if last == 0 { Ok(()) } else { Err(7) });
        }
    }

    #[test]
    fn transposed_mixed_direction_is_negative_at_the_pilot_corner() {
        let (cell, mut rows) = super::super::fixture::first_pilot();
        let margin = 10u128.pow(17);
        verify(cell, &rows, margin, 0).unwrap();
        for row in &mut rows {
            if let Test::Mixed(v) = &mut row.test {
                for (i, j) in [(1, 3), (2, 6), (5, 7)] {
                    v.swap(i, j);
                }
            }
        }
        let matrices = coefficients(cell, &rows, margin);
        // At the lower corner only the constant Bernstein coefficient survives.
        let x = [62i64, -4, -29, 8, 72, -7, -6, 1];
        assert_eq!(quadratic(&matrices[0], x).sign(), Sign::Minus);
        for matrix in matrices {
            assert_eq!(positive(matrix), Err(3));
        }
    }

    // Evaluate at rho=(lo+a*hi)/(1+a), t=(lo+b*hi)/(1+b) in grid units.
    fn compare_product(a: u32, b: u32, v: [i16; 9], point: [i8; 7], test: Test) {
        let cell = root(Region::Fast);
        let rows = [Row { weight: 1, test }];
        let [x, y, z, p, c, h, k] = point.map(i64::from);
        let coords = [1, x, y, z, p, c, h, k];
        let mut actual = BigInt::ZERO;
        for (n, matrix) in coefficients(cell, &rows, 0).iter().enumerate() {
            let basis = i64::from(a).pow(n as u32 / 3) * i64::from(b).pow(n as u32 % 3);
            for i in 0..8 {
                for j in 0..8 {
                    actual += &matrix[(i, j)] * (basis * coords[i] * coords[j]);
                }
            }
        }
        let r = BigInt::from(cell.rho.lo + a * cell.rho.hi);
        let u = BigInt::from(GRID * (1 + a));
        let t = BigInt::from(cell.t.lo + b * cell.t.hi);
        let d = BigInt::from(GRID * (1 + b));
        let scale: BigInt = 120_000_000_000i64 * &r * (7i64 * &u - 5i64 * &r) * &u * &d;
        let pivot = 5i64 * 229_268_907_503i64 * u.pow(3) * &d;
        let tz = 5 * z * t * (&scale / d);
        let speed = if matches!(test, Test::Mixed(_)) {
            scale.clone()
        } else {
            &scale / u * r
        };
        let left = [
            [
                20 * (z - p) * &speed - 5 * &scale,
                10 * h * &speed,
                5 * z * &scale,
            ],
            [
                10 * h * &speed,
                7 * &scale - 20 * c * &speed,
                -5 * y * &scale,
            ],
            [5 * z * &scale, -5 * y * &scale, pivot.clone()],
        ];
        let right = [
            [20 * p * &speed - 5 * &scale, 10 * k * &speed, tz.clone()],
            [
                10 * k * &speed,
                7 * &scale - 20 * (z - c) * &speed,
                -5 * y * &scale,
            ],
            [tz, -5 * y * &scale, pivot],
        ];
        let (left, right) = match test {
            Test::Mixed(_) => (&left, &right),
            Test::Square(Pencil::Upper14, _) => (&left, &left),
            Test::Square(Pencil::Upper23, _) => (&right, &right),
            _ => unreachable!(),
        };
        let mut direct = BigInt::ZERO;
        for (i, &vi) in v.iter().enumerate() {
            for (j, &vj) in v.iter().enumerate() {
                direct += &left[i / 3][j / 3] * &right[i % 3][j % 3] * vi * vj;
            }
        }
        assert_eq!(actual, -2i64 * direct);
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(32))]
        #[test]
        fn tensors_match_direct_products(a in 0u32..8, b in 0u32..8, v: [i16; 9], point: [i8; 7]) {
            for test in [Test::Mixed(v), Test::Square(Pencil::Upper14, v), Test::Square(Pencil::Upper23, v)] {
                compare_product(a, b, v, point, test);
            }
        }

        #[test]
        fn stack_i256_and_i512_accumulators_match_bigint(
            w_pairs in prop::collection::vec((any::<bool>(), any::<u128>(), any::<u64>()), 1..12),
            m_pairs in prop::collection::vec((any::<i128>(), any::<i128>()), 1..6),
        ) {
            let mut acc_a = I256::ZERO;
            let mut big_a = BigInt::ZERO;
            for (neg, w, f) in w_pairs {
                acc_a.add_signed_u128_u64(neg, w, f);
                let term = BigInt::from(w) * BigInt::from(f);
                if neg {
                    big_a -= term;
                } else {
                    big_a += term;
                }
            }
            let mut acc_b = I256::ZERO;
            let mut big_b = BigInt::ZERO;
            for (u, v) in m_pairs {
                // Keep |u|, |v| <= 2^120 so 6 products stay strictly within I256.
                let u = u >> 8;
                let v = v >> 8;
                acc_b.add_mul_i128(u, v);
                big_b += BigInt::from(u) * BigInt::from(v);
            }
            let mut prod = I512::ZERO;
            let mut expected = BigInt::ZERO;
            let mut got = BigInt::ZERO;
            // Accumulate multiple signed I256 products plus exact cancellation across limbs.
            prod.add_mul_i256(acc_a, acc_b);
            expected += &big_a * &big_b;
            prod.add_mul_i256(acc_b, acc_a);
            expected += &big_b * &big_a;
            prod.write_to_bigint(&mut got);
            prop_assert_eq!(&got, &expected);
            prop_assert_eq!(prod.is_positive(), expected.sign() == Sign::Plus);
            let mut neg_b = I256::ZERO;
            neg_b.sub_words(acc_b.0);
            prod.add_mul_i256(acc_a, neg_b);
            expected -= &big_a * &big_b;
            prod.write_to_bigint(&mut got);
            prop_assert_eq!(&got, &expected);
            prop_assert_eq!(prod.is_positive(), expected.sign() == Sign::Plus);
        }
    }
}
