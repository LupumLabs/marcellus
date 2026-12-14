//! Exact signed Gram and scalar tests for Fourier Schur estimates.
//!
//! The caller binds each cap to the same operator, metric and positive grid.
//! Round upper bounds up and floors and allowances down. The caller supplies
//! the stencil and must include every outgoing coordinate in the residual.

use core::num::NonZeroU64;

use super::HomStatus;

fn dot_range(entries: &[i64], rows: usize, i: usize, j: usize, mut k: usize, end: usize) -> i128 {
    let mut sum = 0;
    while k < end {
        sum += (entries[i * rows + k] as i128) * (entries[j * rows + k] as i128);
        k += 1;
    }
    sum
}

fn dot(entries: &[i64], rows: usize, i: usize, j: usize) -> i128 {
    dot_range(entries, rows, i, j, 0, rows)
}

fn row_fits(entries: &[i64], rows: usize, cols: usize, i: usize, budget: u128) -> bool {
    let mut total = 0;
    let mut j = 0;
    while j < cols {
        let signed = dot(entries, rows, i, j);
        let magnitude = if signed < 0 { -signed } else { signed };
        total += magnitude as u128;
        if total > budget {
            return false;
        }
        j += 1;
    }
    true
}

// Each partial dot is bounded by 2^116 and each row by 2^125.
fn entries_fit(entries: &[i64]) -> bool {
    const LIMIT: i64 = 1 << 52;
    let mut k = 0;
    while k < entries.len() {
        if entries[k] < -LIMIT || entries[k] > LIMIT {
            return false;
        }
        k += 1;
    }
    true
}

/// Check the Euclidean operator cap by absolute row sums of the signed Gram.
///
/// Supply a nonempty column-major matrix of at most 4096 rows and 512 columns.
/// Each entry has magnitude at most 2^52 on the same grid as `cap`. Cancel
/// within each inner product before taking its absolute value. No workspace
/// allocation is required.
#[must_use]
pub fn check_gram(entries: &[i64], rows: usize, cols: usize, cap: u64) -> HomStatus {
    let Some(len) = rows.checked_mul(cols) else {
        return HomStatus::InvalidScale;
    };
    if rows == 0 || rows > 4096 || cols == 0 || cols > 512 || entries.len() != len {
        return HomStatus::InvalidScale;
    }
    if !entries_fit(entries) {
        return HomStatus::WidthLimit;
    }
    let budget = (cap as u128) * (cap as u128);
    let mut i = 0;
    while i < cols {
        if !row_fits(entries, rows, cols, i, budget) {
            return HomStatus::BracketFailed;
        }
        i += 1;
    }
    HomStatus::Ok
}

// Scan both sides of the diagonal. A single remote coefficient widens the band.
fn factor_band(factor: &[i64], n: usize) -> (usize, usize) {
    let mut band = (0, 0);
    let mut i = 0;
    while i < n {
        let mut k = 0;
        while k < n {
            if factor[i * n + k] != 0 {
                let lower = i.saturating_sub(k);
                let upper = k.saturating_sub(i);
                if lower > band.0 {
                    band.0 = lower;
                }
                if upper > band.1 {
                    band.1 = upper;
                }
            }
            k += 1;
        }
        i += 1;
    }
    band
}

fn overlap_dot(factor: &[i64], n: usize, i: usize, j: usize, band: (usize, usize)) -> i128 {
    let (first, last) = if i < j { (i, j) } else { (j, i) };
    let start = last.saturating_sub(band.0);
    let end = n.min(first + band.1 + 1);
    dot_range(factor, n, i, j, start, end)
}

// For n <= 2048 each signed dot costs at most 2^115. The untruncated
// absolute row sum, including all matrix words and charges, stays below 2^127.
fn direct_row_fits(
    matrix: &[i64],
    factor: &[i64],
    n: usize,
    row: usize,
    i: usize,
    band: (usize, usize),
) -> bool {
    let mut total = (n as i128) * 2_147_483_648;
    let mut j = 0;
    while j < n {
        let entry = (matrix[row * n + j] as i128) * 4_294_967_296;
        let reserve = if i == j { 1i128 << 56 } else { 0 };
        let residual = entry - overlap_dot(factor, n, i, j, band) - reserve;
        total += if residual < 0 { -residual } else { residual };
        if total > 1i128 << 56 {
            return false;
        }
        j += 1;
    }
    true
}

/// Certify positive semidefiniteness of a symmetric real matrix by a Gram residual.
///
/// Supply two row-major `n × n` arrays with `1 <= n <= 512`. The caller must
/// enclose each true entry within half a unit of `matrix` on the 2⁻⁴⁸ grid,
/// including the Schur boundary correction. The proposed `factor` uses 2⁻⁴⁰
/// units and entries of magnitude at most 2⁵². It need not be triangular.
/// Only the dot products are restricted to overlapping factor bands. Every
/// matrix entry is charged, including zeros and pairs with disjoint bands.
///
/// The test reserves 2⁻²⁴ on the diagonal for the residual and rounding.
/// A dimension error returns [`HomStatus::InvalidScale`], oversized factors
/// [`HomStatus::WidthLimit`] and excess residual [`HomStatus::BracketFailed`].
#[must_use]
pub fn check_direct_gram(matrix: &[i64], factor: &[i64], n: usize) -> HomStatus {
    check_direct_gram_panel(matrix, factor, n, 0, n)
}

/// Check `count` consecutive full rows of the direct Gram residual.
///
/// `matrix` stores only rows `first..first + count`, each with all `n` columns.
/// `factor` stores the entire `n × n` factor. Both use the row-major grids of
/// [`check_direct_gram`]. The bounds are `1..=2048` for `n` and `1..=512`
/// for `count`. Invalid shapes or row ranges return [`HomStatus::InvalidScale`].
///
/// Success applies only to these rows. To certify a symmetric matrix, cover
/// every row with the same factor and enclose every entry on the same grid.
#[must_use]
pub fn check_direct_gram_panel(
    matrix: &[i64],
    factor: &[i64],
    n: usize,
    first: usize,
    count: usize,
) -> HomStatus {
    let Some(len) = n.checked_mul(n) else {
        return HomStatus::InvalidScale;
    };
    if n == 0 || n > 2048 || count == 0 || count > 512 || first > n || count > n - first {
        return HomStatus::InvalidScale;
    }
    if matrix.len() != count * n || factor.len() != len {
        return HomStatus::InvalidScale;
    }
    if !entries_fit(factor) {
        return HomStatus::WidthLimit;
    }
    let band = factor_band(factor, n);
    let mut row = 0;
    while row < count {
        if !direct_row_fits(matrix, factor, n, row, first + row, band) {
            return HomStatus::BracketFailed;
        }
        row += 1;
    }
    HomStatus::Ok
}

// A 128 by 64 bit product, most significant part first. The carry is
// at most 2^64 − 2, so even the largest high product plus carry fits.
fn product(a: u128, b: u64) -> (u128, u64) {
    let low = (a as u64 as u128) * (b as u128);
    let high = (a >> 64) * (b as u128) + (low >> 64);
    (high, low as u64)
}

/// Strong operator norm caps for a zero-extended trial W.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DiskCaps {
    /// Signed finite defect I − A(D + BW).
    pub finite: u64,
    /// Observation row P = AB.
    pub row: u64,
    /// Full residual R = C + HW, including exterior leakage.
    pub residual: u64,
    /// Restricted residual JR, with PJ = P.
    pub port_residual: u64,
}

impl DiskCaps {
    /// Test the strict defect target using a full-tail real-part floor.
    ///
    /// All six operands share a grid. The whole inverse requires a separate
    /// recovery bound for arbitrary forcing, with no halving of its tail cap.
    #[must_use]
    pub fn check_defect(self, floor: NonZeroU64, target: u64) -> HomStatus {
        defect(self, floor.get(), target)
    }
}

fn defect(caps: DiskCaps, floor: u64, target: u64) -> HomStatus {
    if caps.finite >= target {
        return HomStatus::BracketFailed;
    }
    let total = (caps.residual as u128) + (caps.port_residual as u128);
    let (lh, ll) = product(total, caps.row);
    let (rh, rl) = product((floor as u128) * 2, target - caps.finite);
    if lh < rh || (lh == rh && ll < rl) {
        HomStatus::Ok
    } else {
        HomStatus::BracketFailed
    }
}

/// Squared residual bounds in the weak Gram and its dual for one mixed entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MixedResidualSquares {
    /// Squared norm of C − HX, including the outgoing halo.
    pub primal: u64,
    /// Squared dual norm of B − KH, including the incoming halo.
    pub dual: u64,
}

impl MixedResidualSquares {
    /// Test gain times the error around (BX + K(C − HX)) / sqrt(port_mass)
    /// against an inclusive tolerance. Zero gain accepts any residuals and
    /// gives no bound on the unamplified error.
    ///
    /// Residual squares, squared floor and squared tolerance share one grid.
    /// The boundary mass and gain are unscaled integers. The floor bounds
    /// the reciprocal inverse norm from below.
    #[must_use]
    pub fn check_radius(
        self,
        port_mass: NonZeroU64,
        gain: u32,
        floor_squared: NonZeroU64,
        tolerance_squared: u64,
    ) -> HomStatus {
        radius(
            self,
            port_mass.get(),
            gain,
            floor_squared.get(),
            tolerance_squared,
        )
    }
}

fn radius(
    bounds: MixedResidualSquares,
    mass: u64,
    gain: u32,
    floor_squared: u64,
    tolerance_squared: u64,
) -> HomStatus {
    let gain_squared = (gain as u128) * (gain as u128);
    let weight = (mass as u128) * (floor_squared as u128);
    let (lh, ll) = product(gain_squared * (bounds.dual as u128), bounds.primal);
    let (rh, rl) = product(weight, tolerance_squared);
    if lh < rh || (lh == rh && ll <= rl) {
        HomStatus::Ok
    } else {
        HomStatus::BracketFailed
    }
}

/// One upper-triangle entry after subtracting the truncated rank-one term.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[must_use]
pub struct SchurUpdate {
    /// Updated entry before any rounding charges.
    pub entry: i64,
    /// Debit one tick from each distinct incident diagonal when set.
    pub inexact: bool,
}

/// Compute `old - trunc(x * y / pivot)` and the required rounding charge.
///
/// Reject a nonpositive pivot or an unrepresentable quotient or difference.
/// Widening before multiplication covers every pair of signed words.
pub fn checked_schur_update(pivot: i64, x: i64, y: i64, old: i64) -> Option<SchurUpdate> {
    if pivot <= 0 {
        return None;
    }
    let pivot = i128::from(pivot);
    let product = i128::from(x) * i128::from(y);
    let debit = product / pivot;
    if debit < i128::from(i64::MIN) || debit > i128::from(i64::MAX) {
        return None;
    }
    #[expect(clippy::manual_map, reason = "keep both branches explicit in Aeneas")]
    match old.checked_sub(debit as i64) {
        Some(entry) => Some(SchurUpdate {
            entry,
            inexact: product % pivot != 0,
        }),
        None => None,
    }
}
