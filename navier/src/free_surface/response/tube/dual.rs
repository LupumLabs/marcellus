//! Polynomial certificates for the dual norms of the defect functionals.
//!
//! For `phi in H_W`, polynomials `alpha`, `beta` with
//! `alpha' = beta'' + Q beta + F`, `alpha(1) = G_n + beta'(1)`, `beta(1) = G_s`
//! represent `res(phi) = int (alpha phi' + beta (phi'' + Q phi))`, so
//! `res(phi)^2 <= (h/mu)(||alpha||^2/4 + Q ||beta||^2) a(phi, phi)`. For
//! `psi in H_B`, `a(1) = G_t` and `b = a' - F_t` represent
//! `res_t(psi) = int (a psi' + b psi)`, so
//! `res_t(psi)^2 <= (h/(mu q^2))(||a||^2 + ||b||^2/Q) a_t(psi, psi)`.
//!
//! In `s = 1 - r` the free part is `sum_(j=1..K) c_j s^j`. Every `c` gives a
//! bound, evaluated exactly; the one used nearly minimises it, a linear map
//! of the data fixed per mode: the exact Gram system solved once in binary64.
//! Polynomials are dense in increasing powers.

use super::defect::{Poly1, Poly2};
use super::exact::{self, Capacity, Exact, Rational, is_zero, zero};
use crate::free_surface::response::MAX_VERTICAL;

/// Degree `K` of the free part of the certificate.
pub(super) const DUAL_DEGREE: usize = 12;

/// Powers of `F` in `r` (degree 9) and of `F_t` (degree 8).
const POLOIDAL_DATA: usize = MAX_VERTICAL + 2;
const TRANSVERSE_DATA: usize = MAX_VERTICAL + 1;

/// `c = M d` per mode: rows `j = 1..K`, columns the data `d`. Poloidal data
/// are the `s` coefficients of `F`, then `G_n`, `G_s`; transverse data those
/// of `F_t`, then `G_t`.
#[derive(Clone, Debug)]
pub(super) struct DualMap {
    poloidal: Vec<Vec<Rational>>,
    transverse: Vec<Vec<Rational>>,
}

fn ratio(
    exact: &mut Exact,
    numerator: &Rational,
    denominator: usize,
) -> Result<Rational, Capacity> {
    exact.div(numerator, &exact::integer(denominator as i64))
}

/// `<s^a, s^b> = 1/(a + b + 1)`.
fn moment(a: usize, b: usize) -> Rational {
    exact::ratio(1, (a + b + 1) as u64)
}

/// `<A_j, s^m>` with `A_j = -j s^(j-1) - Q s^(j+1)/(j+1)`.
fn poloidal_pairing(
    exact: &mut Exact,
    q: &Rational,
    j: usize,
    m: usize,
) -> Result<Rational, Capacity> {
    let first = exact::ratio(-(j as i64), (j + m) as u64);
    let second = exact::ratio(-1, ((j + 1) * (j + m + 2)) as u64);
    exact.fma(&first, q, &second)
}

/// One Gram system `(H, G)`: `H c = -G d` defines the minimising `c`.
type System = (Vec<Vec<Rational>>, Vec<Vec<Rational>>);

/// Solves `H X = -G` exactly by elimination; `H` is symmetric positive
/// definite, so no pivot vanishes. The reference for [`DualMap::new`].
#[cfg(test)]
pub(super) fn solve(
    exact: &mut Exact,
    (mut h, mut g): System,
) -> Result<Vec<Vec<Rational>>, Capacity> {
    let n = h.len();
    for pivot in 0..n {
        let inverse = exact.div(&exact::integer(1), &h[pivot][pivot])?;
        for row in 0..n {
            if row == pivot || is_zero(&h[row][pivot]) {
                continue;
            }
            let factor = -exact.mul(&h[row][pivot], &inverse)?;
            let (before, after) = h.split_at_mut(row.max(pivot));
            let (values, pivot_values) = if row < pivot {
                (&mut before[row], &after[0])
            } else {
                (&mut after[0], &before[pivot])
            };
            for (value, pivot_value) in values[pivot..n].iter_mut().zip(&pivot_values[pivot..n]) {
                *value = exact.fma(value, &factor, pivot_value)?;
            }
            for column in 0..g[row].len() {
                g[row][column] = exact.fma(&g[row][column], &factor, &g[pivot][column])?;
            }
        }
    }
    for (row, values) in g.iter_mut().enumerate() {
        let scale = exact.div(&exact::integer(-1), &h[row][row])?;
        for value in values.iter_mut() {
            *value = exact.mul(value, &scale)?;
        }
    }
    Ok(g)
}

/// Solves `H X = -G` in binary64 with partial pivoting and returns `X` as
/// exact words; a nonfinite entry becomes zero. Only tightness depends on it.
fn solve_binary64(exact: &mut Exact, (h, g): &System) -> Result<Vec<Vec<Rational>>, Capacity> {
    let n = h.len();
    let float = |values: &[Rational]| values.iter().map(exact::upper_f64).collect::<Vec<_>>();
    let mut rows: Vec<Vec<f64>> = h
        .iter()
        .zip(g)
        .map(|(h, g)| [float(h), float(g)].concat())
        .collect();
    for pivot in 0..n {
        let best = (pivot..n)
            .max_by(|&a, &b| rows[a][pivot].abs().total_cmp(&rows[b][pivot].abs()))
            .unwrap_or(pivot);
        rows.swap(pivot, best);
        for row in pivot + 1..n {
            let factor = rows[row][pivot] / rows[pivot][pivot];
            let (top, bottom) = rows.split_at_mut(row);
            for (value, above) in bottom[0].iter_mut().zip(&top[pivot]).skip(pivot) {
                *value -= factor * above;
            }
        }
    }
    let width = rows[0].len() - n;
    let mut x = vec![vec![0.0; width]; n];
    for row in (0..n).rev() {
        for column in 0..width {
            let mut value = -rows[row][n + column];
            for k in row + 1..n {
                value -= rows[row][k] * x[k][column];
            }
            x[row][column] = value / rows[row][row];
        }
    }
    let mut map = Vec::with_capacity(n);
    for row in x {
        let mut words = Vec::with_capacity(width);
        for value in row {
            let word = exact::word(value.to_bits()).unwrap_or_else(zero);
            words.push(exact.admitted(word)?);
        }
        map.push(words);
    }
    Ok(map)
}

impl DualMap {
    /// The maps of one mode of relative wavenumber `Q = q^2 h^2`: the exact
    /// Gram systems solved in binary64. Every map is admissible, so the
    /// rounding costs tightness only and keeps the entries short.
    pub(super) fn new(exact: &mut Exact, q: &Rational) -> Result<Self, Capacity> {
        let [poloidal, transverse] = systems(exact, q)?;
        Ok(Self {
            poloidal: solve_binary64(exact, &poloidal)?,
            transverse: solve_binary64(exact, &transverse)?,
        })
    }

    #[cfg(test)]
    pub(super) fn from_maps(poloidal: Vec<Vec<Rational>>, transverse: Vec<Vec<Rational>>) -> Self {
        Self {
            poloidal,
            transverse,
        }
    }
}

/// The exact poloidal and transverse Gram systems for `Q`.
pub(super) fn systems(exact: &mut Exact, q: &Rational) -> Result<[System; 2], Capacity> {
    let quarter = exact::ratio(1, 4);
    let free = 1..=DUAL_DEGREE;
    // Poloidal: H_jk = <A_j, A_k>/4 + Q <s^j, s^k>.
    let mut h = Vec::with_capacity(DUAL_DEGREE);
    let mut g = Vec::with_capacity(DUAL_DEGREE);
    for j in free.clone() {
        let mut row = Vec::with_capacity(DUAL_DEGREE);
        for k in free.clone() {
            let derivative = exact::ratio((j * k) as i64, (j + k - 1) as u64);
            let cross = exact::ratio(
                (j * (j + 1) + k * (k + 1)) as i64,
                ((j + 1) * (k + 1) * (j + k + 1)) as u64,
            );
            let lift = exact::ratio(1, ((j + 1) * (k + 1) * (j + k + 3)) as u64);
            let linear = exact.fma(&cross, q, &lift)?;
            let linear = exact.mul(&linear, q)?;
            let pairing = exact.add(&derivative, &linear)?;
            let mass = exact.mul(q, &moment(j, k))?;
            row.push(exact.fma(&mass, &quarter, &pairing)?);
        }
        h.push(row);
        // g_j = <A_j, alpha_0>/4 + Q G_s/(j + 1), alpha_0 = G_n - Q G_s s - int_0^s F.
        let mut data = Vec::with_capacity(POLOIDAL_DATA + 2);
        for a in 0..POLOIDAL_DATA {
            let pairing = poloidal_pairing(exact, q, j, a + 1)?;
            data.push(-ratio(exact, &pairing, 4 * (a + 1))?);
        }
        let normal = poloidal_pairing(exact, q, j, 0)?;
        data.push(exact.mul(&normal, &quarter)?);
        let slope = poloidal_pairing(exact, q, j, 1)?;
        let slope = exact.mul(&slope, q)?;
        let slope = exact.mul(&slope, &exact::ratio(-1, 4))?;
        let mass = ratio(exact, q, j + 1)?;
        data.push(exact.add(&slope, &mass)?);
        g.push(data);
    }
    let poloidal = (h, g);
    // Transverse: H_jk = <s^j, s^k> + j k <s^(j-1), s^(k-1)>/Q.
    let mut h = Vec::with_capacity(DUAL_DEGREE);
    let mut g = Vec::with_capacity(DUAL_DEGREE);
    for j in free.clone() {
        let mut row = Vec::with_capacity(DUAL_DEGREE);
        for k in free.clone() {
            let derivative = exact::ratio((j * k) as i64, (j + k - 1) as u64);
            let derivative = exact.div(&derivative, q)?;
            row.push(exact.add(&moment(j, k), &derivative)?);
        }
        h.push(row);
        // g_j = G_t/(j + 1) + (j/Q) sum_a f_a/(j + a).
        let mut data = Vec::with_capacity(TRANSVERSE_DATA + 1);
        for a in 0..TRANSVERSE_DATA {
            let pairing = exact::ratio(j as i64, (j + a) as u64);
            data.push(exact.div(&pairing, q)?);
        }
        data.push(moment(j, 0));
        g.push(data);
    }
    Ok([poloidal, (h, g)])
}

/// `p(1 - s)` in powers of `s`.
pub(super) fn reflect(exact: &mut Exact, poly: &[Rational]) -> Result<Poly1, Capacity> {
    let mut result = vec![zero(); poly.len()];
    let mut binomial: Vec<i64> = Vec::with_capacity(poly.len());
    for (k, coefficient) in poly.iter().enumerate() {
        // Row k of Pascal's triangle.
        binomial.push(1);
        for i in (1..k).rev() {
            binomial[i] += binomial[i - 1];
        }
        if is_zero(coefficient) {
            continue;
        }
        for (i, out) in result.iter_mut().enumerate().take(k + 1) {
            let signed = if i % 2 == 0 {
                binomial[i]
            } else {
                -binomial[i]
            };
            *out = exact.fma(out, coefficient, &exact::integer(signed))?;
        }
    }
    Ok(result)
}

fn row(poly: &Poly2, t: usize, width: usize) -> Poly1 {
    let mut row = poly.get(t).cloned().unwrap_or_default();
    row.resize(width, zero());
    row
}

fn entry(poly: &Poly1, t: usize) -> Rational {
    poly.get(t).cloned().unwrap_or_else(zero)
}

fn apply(exact: &mut Exact, map: &[Vec<Rational>], data: &[Rational]) -> Result<Poly1, Capacity> {
    let mut c = Vec::with_capacity(map.len());
    for weights in map {
        let mut value = zero();
        for (weight, datum) in weights.iter().zip(data) {
            if !is_zero(datum) {
                value = exact.fma(&value, weight, datum)?;
            }
        }
        c.push(value);
    }
    Ok(c)
}

/// The minimising `(alpha, beta)` of each `theta` row, `[theta power][s power]`.
pub(super) fn poloidal_pair(
    exact: &mut Exact,
    map: &DualMap,
    q: &Rational,
    vertical: &Poly2,
    normal: &Poly1,
    shear: &Poly1,
) -> Result<(Poly2, Poly2), Capacity> {
    let rows = vertical.len().max(normal.len()).max(shear.len());
    let width = (POLOIDAL_DATA + 1).max(DUAL_DEGREE + 2);
    let mut alpha = Vec::with_capacity(rows);
    let mut beta = Vec::with_capacity(rows);
    for t in 0..rows {
        let mut data = reflect(exact, &row(vertical, t, POLOIDAL_DATA))?;
        let (g_n, g_s) = (entry(normal, t), entry(shear, t));
        data.push(g_n.clone());
        data.push(g_s.clone());
        let c = apply(exact, &map.poloidal, &data)?;
        let mut a = vec![zero(); width];
        let mut b = vec![zero(); width];
        a[0] = g_n;
        a[1] = -exact.mul(q, &g_s)?;
        for (power, f) in data[..POLOIDAL_DATA].iter().enumerate() {
            let lifted = ratio(exact, f, power + 1)?;
            a[power + 1] = exact.sub(&a[power + 1], &lifted)?;
        }
        b[0] = g_s;
        for (index, c) in c.iter().enumerate() {
            let j = index + 1;
            let slope = exact.mul(c, &exact::integer(j as i64))?;
            a[j - 1] = exact.sub(&a[j - 1], &slope)?;
            let lift = exact.mul(q, c)?;
            let lift = ratio(exact, &lift, j + 1)?;
            a[j + 1] = exact.sub(&a[j + 1], &lift)?;
            b[j] = c.clone();
        }
        alpha.push(a);
        beta.push(b);
    }
    Ok((alpha, beta))
}

/// `(||alpha||^2/4 + Q ||beta||^2)` of the minimising certificate,
/// integrated over `theta` and `r`.
#[cfg(test)]
pub(super) fn poloidal(
    exact: &mut Exact,
    map: &DualMap,
    q: &Rational,
    vertical: &Poly2,
    normal: &Poly1,
    shear: &Poly1,
) -> Result<Rational, Capacity> {
    let (alpha, beta) = poloidal_pair(exact, map, q, vertical, normal, shear)?;
    poloidal_bound(exact, q, &alpha, &beta)
}

/// `(||alpha||^2/4 + Q ||beta||^2)` of a given pair, integrated over its rows.
pub(super) fn poloidal_bound(
    exact: &mut Exact,
    q: &Rational,
    alpha: &Poly2,
    beta: &Poly2,
) -> Result<Rational, Capacity> {
    let alpha = exact::square_integral2(exact, alpha)?;
    let beta = exact::square_integral2(exact, beta)?;
    let alpha = exact.div(&alpha, &exact::integer(4))?;
    exact.fma(&alpha, q, &beta)
}

/// The minimising `(a, b)` of each `theta` row, `[theta power][s power]`.
pub(super) fn transverse_pair(
    exact: &mut Exact,
    map: &DualMap,
    vertical: &Poly2,
    shear: &Poly1,
) -> Result<(Poly2, Poly2), Capacity> {
    let rows = vertical.len().max(shear.len());
    let width = TRANSVERSE_DATA.max(DUAL_DEGREE + 1);
    let mut value = Vec::with_capacity(rows);
    let mut slope = Vec::with_capacity(rows);
    for t in 0..rows {
        let mut data = reflect(exact, &row(vertical, t, TRANSVERSE_DATA))?;
        let g_t = entry(shear, t);
        data.push(g_t.clone());
        let c = apply(exact, &map.transverse, &data)?;
        let mut a = vec![zero(); width];
        let mut b = vec![zero(); width];
        a[0] = g_t;
        for (power, f) in data[..TRANSVERSE_DATA].iter().enumerate() {
            b[power] = -f.clone();
        }
        for (index, c) in c.iter().enumerate() {
            let j = index + 1;
            a[j] = c.clone();
            let derivative = exact.mul(c, &exact::integer(j as i64))?;
            b[j - 1] = exact.sub(&b[j - 1], &derivative)?;
        }
        value.push(a);
        slope.push(b);
    }
    Ok((value, slope))
}

/// `(||a||^2 + ||b||^2/Q)` of the minimising certificate, integrated over
/// `theta` and `r`.
pub(super) fn transverse(
    exact: &mut Exact,
    map: &DualMap,
    q: &Rational,
    vertical: &Poly2,
    shear: &Poly1,
) -> Result<Rational, Capacity> {
    let (value, slope) = transverse_pair(exact, map, vertical, shear)?;
    let value = exact::square_integral2(exact, &value)?;
    let slope = exact::square_integral2(exact, &slope)?;
    let slope = exact.div(&slope, q)?;
    exact.add(&value, &slope)
}
