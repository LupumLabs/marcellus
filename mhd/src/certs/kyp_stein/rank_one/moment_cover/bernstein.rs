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
#[derive(Default)]
struct Form([Matrix; 10]);

impl Form {
    fn add(&mut self, weight: &BigInt, Term(a, f, x): Term, Term(b, g, y): Term) {
        let (i, j) = (x as usize, y as usize);
        let (k, l) = (f as usize, g as usize);
        // Store twice the symmetric matrix. Each cross term enters only once.
        self.0[layout::factor(k, l)][(i, j)] += weight * (a * b * if i == j { 2 } else { 1 });
    }

    fn contract<const N: usize>(
        &mut self,
        weight: &BigInt,
        v: &[impl Copy + Into<i32>],
        a: &[[Entry; N]; N],
        b: &[[Entry; 3]; 3],
    ) {
        for (i, &vi) in v.iter().enumerate() {
            let vi: i32 = vi.into();
            for (j, &vj) in v.iter().enumerate() {
                let vj: i32 = vj.into();
                if vi == 0 || vj == 0 {
                    continue;
                }
                let w = weight * (i64::from(vi) * i64::from(vj));
                for x in a[i / 3][j / 3] {
                    if x.0 != 0 {
                        for y in b[i % 3][j % 3] {
                            if y.0 != 0 {
                                self.add(&w, x, y);
                            }
                        }
                    }
                }
            }
        }
    }

    fn shifted(rows: &[Row], margin: u128) -> Self {
        let mut form = Self::default();
        // -25 times the proposed nonnegative combination, less 25 epsilon I.
        for row in rows {
            let w = -BigInt::from(row.weight);
            match row.test {
                Test::MinusG1 | Test::G2 => {
                    let (w, x, y, h, k, p) = match row.test {
                        Test::MinusG1 => (-w * 25, X, Y, H, K, P),
                        _ => (w * 25, Y, X, K, H, B),
                    };
                    for term in [
                        Term(1, Unit, x),
                        Term(1, Unit, k),
                        Term(1, Ratio, y),
                        Term(1, Ratio, h),
                    ] {
                        form.add(&w, Term(1, Unit, x), term);
                    }
                    form.add(&w, Term(-1, Unit, Z), Term(1, Unit, p));
                    form.add(&w, Term(1, Ratio, Z), Term(1, Ratio, p));
                }
                Test::Square(block, v) => {
                    let a = pencil(block);
                    form.contract(&w, &v, &a, &a);
                }
                Test::Mixed(v) => {
                    form.contract(&w, &v, &pencil(Pencil::Lower14), &pencil(Pencil::Lower23))
                }
                Test::WithY(block, v) => {
                    form.contract(&w, &v, &[[single(5, Unit, Y)]], &pencil(block))
                }
            }
        }
        let shift = BigInt::from(margin) * 50;
        for i in 0..8 {
            form.0[layout::factor(Unit as usize, Unit as usize)][(i, i)] -= &shift;
        }
        form
    }
}

// Coefficients of (1, rho, t, beta) times a common positive polynomial.
// For rho = X/R and t = V/T clear by 10^9 * 120 X(7R-5X) * R * T.
// The two barycentric weights on each axis are independent. Binomial
// normalizers are positive and need not be divided out for a sign test.
fn factors(cell: Cell) -> [[[BigInt; 2]; 4]; 4] {
    let grid = i128::from(GRID);
    let x = [i128::from(cell.rho.lo), i128::from(cell.rho.hi)];
    let mut out: [[[BigInt; 2]; 4]; 4] = Default::default();
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                let d = BigInt::from(120_000_000_000i128 * x[i] * (7 * grid - 5 * x[j]));
                for (l, v) in [cell.t.lo, cell.t.hi].into_iter().enumerate() {
                    let n = i + j + k;
                    out[Unit as usize][n][l] += &d * grid * grid;
                    out[Speed as usize][n][l] += &d * x[k] * grid;
                    out[Ratio as usize][n][l] += &d * grid * v;
                    out[Pivot as usize][n][l] += 229_268_907_503i128 * grid.pow(4);
                }
            }
        }
    }
    out
}

// Fraction-free symmetric elimination. Each divisor is the previous positive
// leading minor. Bareiss divisibility is exact, including at singular inputs.
fn positive(mut a: Matrix) -> Result<(), usize> {
    let mut previous = BigInt::from(1);
    for k in 0..8 {
        let pivot = &a[(k, k)];
        if pivot.sign() != Sign::Plus {
            return Err(k);
        }
        for i in k + 1..8 {
            for j in i..8 {
                a[(i, j)] = (&a[(i, j)] * &a[(k, k)] - &a[(k, i)] * &a[(k, j)]) / &previous;
            }
        }
        previous = std::mem::take(&mut a[(k, k)]);
    }
    Ok(())
}

fn coefficients(cell: Cell, rows: &[Row], margin: u128) -> Vec<Matrix> {
    expand(cell, &Form::shifted(rows, margin))
}

fn expand(cell: Cell, form: &Form) -> Vec<Matrix> {
    let basis = factors(cell);
    let mut coefficients = vec![Matrix::default(); 21];
    for (k, a) in basis.iter().enumerate() {
        for (l, b) in basis.iter().enumerate().skip(k) {
            let mut product: [BigInt; 21] = array::from_fn(|_| BigInt::ZERO);
            for (i, u) in a.iter().flatten().enumerate() {
                for (j, v) in b.iter().flatten().enumerate() {
                    product[(i / 2 + j / 2) * 3 + i % 2 + j % 2] += u * v;
                }
            }
            for (slot, value) in form.0[layout::factor(k, l)].0.iter().enumerate() {
                if value.sign() != Sign::NoSign {
                    for (matrix, factor) in coefficients.iter_mut().zip(&product) {
                        matrix.0[slot] += value * factor;
                    }
                }
            }
        }
    }
    coefficients
}

pub(super) fn verify(
    cell: Cell,
    rows: &[Row],
    margin: u128,
    node: usize,
) -> Result<(), CoverError> {
    for (i, matrix) in coefficients(cell, rows, margin).into_iter().enumerate() {
        positive(matrix).map_err(|pivot| CoverError::Inconclusive {
            node,
            rho: i / 3,
            t: i % 3,
            pivot,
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
    }
}
