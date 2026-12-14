/// Maximum matrix dimension supported by the fixed-width polynomial-matrix factor/DD kernel.
pub const HOM_MAT_MAX_DIM: usize = 8;

/// Number of upper-triangle slots in an `8 x 8` symmetric matrix (`8 * 9 / 2 = 36`).
pub const HOM_MAT_TRI: usize = (HOM_MAT_MAX_DIM * (HOM_MAT_MAX_DIM + 1)) / 2;

/// Maximum polynomial degree supported by the fixed-width polynomial-matrix kernel.
pub const HOM_MAT_MAX_DEG: usize = 16;

/// Number of degree slices in a degree-16 homogeneous matrix polynomial (`17`).
pub const HOM_MAT_SLOTS: usize = HOM_MAT_MAX_DEG + 1;

/// Total flat entry count for a target upper-triangle polynomial (`17 * 36 = 612`).
pub const HOM_MAT_TOTAL: usize = HOM_MAT_SLOTS * HOM_MAT_TRI;

/// Maximum factor-row polynomial degree (`HOM_MAT_MAX_DEG / 2 = 8`).
pub const HOM_MAT_ROW_DEG: usize = HOM_MAT_MAX_DEG / 2;

/// Number of homogeneous coefficient slots per factor row (`9`).
pub const HOM_MAT_ROW_SLOTS: usize = HOM_MAT_ROW_DEG + 1;

/// Total flat entry count for one factor row (`9 * 8 = 72`).
pub const HOM_MAT_ROW_TOTAL: usize = HOM_MAT_ROW_SLOTS * HOM_MAT_MAX_DIM;

/// Maximum total number of factor rows accepted by [`check_hom_matrix_factor_dd`] (`72`),
/// capping the combined row count across all weight blocks `(a_r, b_r)` to bound replay work
/// (which can exclude valid full-rank decompositions whose combined block rank exceeds `72`,
/// such as an `8 x 8` degree-16 even Markov-Lukacs witness requiring up to `72 + 64 = 136` rows).
pub const HOM_MAT_MAX_ROWS: usize = HOM_MAT_ROW_TOTAL;

/// Column-major upper-triangle slot index `b * (b + 1) / 2 + a` for validated `a <= b < HOM_MAT_MAX_DIM`.
fn hom_mat_upper_slot(a: usize, b: usize) -> usize {
    (b * (b + 1)) / 2 + a
}

/// Symmetric entry slot index for any validated `(a, b)` pair (`a, b < HOM_MAT_MAX_DIM`).
fn hom_mat_sym_slot(a: usize, b: usize) -> usize {
    if a <= b {
        hom_mat_upper_slot(a, b)
    } else {
        hom_mat_upper_slot(b, a)
    }
}

/// Flat index into a [`HomMatrixFactorRow::coeffs`] array for validated `(coeff_idx, col)`.
fn hom_mat_row_index(coeff_idx: usize, col: usize) -> usize {
    coeff_idx * HOM_MAT_MAX_DIM + col
}

/// Checked column-major upper-triangle slot index for symmetric coordinates `(row, col)`
/// in a `dim x dim` matrix (`1 <= dim <= HOM_MAT_MAX_DIM`, `row < dim`, `col < dim`).
/// Returns `None` on any out-of-range input without aliasing or overflowing.
pub const fn hom_mat_upper_slot_checked(dim: usize, row: usize, col: usize) -> Option<usize> {
    if dim == 0 || dim > HOM_MAT_MAX_DIM || row >= dim || col >= dim {
        return None;
    }
    let (a, b) = if row <= col { (row, col) } else { (col, row) };
    Some((b * (b + 1)) / 2 + a)
}

/// Checked flat index into a target upper-triangle polynomial array `[I256; HOM_MAT_TOTAL]`
/// for `(dim, degree, slice, row, col)`. Rejects out-of-range dimensions, degrees, slices,
/// rows, or columns so invalid coordinates can never alias valid slots or overflow.
pub const fn hom_mat_entry_index_checked(
    dim: usize,
    degree: usize,
    slice: usize,
    row: usize,
    col: usize,
) -> Option<usize> {
    if degree > HOM_MAT_MAX_DEG || slice > degree {
        return None;
    }
    match hom_mat_upper_slot_checked(dim, row, col) {
        Some(slot) => Some(slice * HOM_MAT_TRI + slot),
        None => None,
    }
}

/// Checked flat index into [`HomMatrixFactorRow::coeffs`] (`[I256; HOM_MAT_ROW_TOTAL]`)
/// for `(dim, row_degree, coeff_idx, col)`. Rejects out-of-range dimensions, degrees,
/// slice indices, or columns without aliasing or overflowing.
pub const fn hom_mat_row_index_checked(
    dim: usize,
    row_degree: usize,
    coeff_idx: usize,
    col: usize,
) -> Option<usize> {
    if dim == 0 || dim > HOM_MAT_MAX_DIM || row_degree > HOM_MAT_ROW_DEG {
        return None;
    }
    if coeff_idx > row_degree || col >= dim {
        return None;
    }
    Some(coeff_idx * HOM_MAT_MAX_DIM + col)
}

fn hom_pascal_row_16(n: usize) -> [u64; HOM_MAT_SLOTS] {
    let mut row = [0u64; HOM_MAT_SLOTS];
    if n > HOM_MAT_MAX_DEG {
        return row;
    }
    row[0] = 1;
    let mut i = 1usize;
    while i <= n {
        let mut j = i;
        while j > 0 {
            row[j] += row[j - 1];
            j -= 1;
        }
        i += 1;
    }
    row
}

/// Exact binomial coefficient `C(n, k)` for `0 <= n <= HOM_MAT_MAX_DEG` computed by Pascal addition.
pub fn hom_binom_16(n: usize, k: usize) -> u64 {
    if k > n || n > HOM_MAT_MAX_DEG {
        return 0;
    }
    let row = hom_pascal_row_16(n);
    row[k]
}

/// One weighted homogeneous polynomial factor row
/// `w * u^{u_pow} * (1 - u)^{one_minus_u_pow} * f(u) f(u)^T` on `[0, 1]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HomMatrixFactorRow {
    /// Homogeneous row degree `q <= HOM_MAT_ROW_DEG` (`2 * q + u_pow + one_minus_u_pow <= degree`).
    pub degree: usize,
    /// Boundary weight exponent `a in {0, 1}` on `u^a`.
    pub u_pow: usize,
    /// Boundary weight exponent `b in {0, 1}` on `(1 - u)^b`.
    pub one_minus_u_pow: usize,
    /// Strictly positive integer row weight `w > 0`.
    pub weight: I256,
    /// Flat homogeneous row controls `coeffs[k * HOM_MAT_MAX_DIM + a]`,
    /// representing `f_a(u) = sum_{k=0}^degree coeffs[k, a] u^k (1 - u)^(degree - k)`.
    /// Trailing slots (`k > degree` or `a >= dim`) must be canonical zero.
    pub coeffs: [I256; HOM_MAT_ROW_TOTAL],
}

/// Canonical zero [`HomMatrixFactorRow`].
pub const HOM_MAT_ZERO_ROW: HomMatrixFactorRow = HomMatrixFactorRow {
    degree: 0,
    u_pow: 0,
    one_minus_u_pow: 0,
    weight: I256_ZERO,
    coeffs: [I256_ZERO; HOM_MAT_ROW_TOTAL],
};

const I320_ZERO: I320 = I320 {
    negative: false,
    limbs: [0, 0, 0, 0, 0],
};

fn i320_is_zero(a: I320) -> bool {
    a.limbs[0] == 0 && a.limbs[1] == 0 && a.limbs[2] == 0 && a.limbs[3] == 0 && a.limbs[4] == 0
}

fn i320_neg(a: I320) -> I320 {
    if i320_is_zero(a) {
        I320_ZERO
    } else {
        I320 {
            negative: !a.negative,
            limbs: a.limbs,
        }
    }
}

fn i320_sub(a: I320, b: I320) -> Option<I320> {
    i320_add(a, i320_neg(b))
}

fn i320_mul_u64(a: I320, k: u64) -> Option<I320> {
    if k == 0 || i320_is_zero(a) {
        return Some(I320_ZERO);
    }
    let mut out = [0u64; 5];
    let mut carry = 0u128;
    let mut i = 0usize;
    while i < 5 {
        let p = (a.limbs[i] as u128) * (k as u128) + carry;
        out[i] = p as u64;
        carry = p >> 64;
        i += 1;
    }
    if carry != 0 {
        None
    } else {
        Some(I320 {
            negative: a.negative,
            limbs: out,
        })
    }
}

fn mul_mag5_by_mag4_row(acc: &mut [u64; 9], a_i: u64, b: [u64; 4], i: usize) {
    let mut carry = 0u128;
    let mut j = 0usize;
    while j < 4 {
        let idx = i + j;
        let cur = (acc[idx] as u128) + (a_i as u128) * (b[j] as u128) + carry;
        acc[idx] = cur as u64;
        carry = cur >> 64;
        j += 1;
    }
    let mut k = i + 4;
    while carry != 0 && k < 9 {
        let cur = (acc[k] as u128) + carry;
        acc[k] = cur as u64;
        carry = cur >> 64;
        k += 1;
    }
}

fn i320_mul_i256(a: I320, b: I256) -> Option<I320> {
    if i320_is_zero(a) || i256_mag_is_zero(b) {
        return Some(I320_ZERO);
    }
    let mut acc = [0u64; 9];
    let mut i = 0usize;
    while i < 5 {
        mul_mag5_by_mag4_row(&mut acc, a.limbs[i], b.limbs, i);
        i += 1;
    }
    if acc[5] != 0 || acc[6] != 0 || acc[7] != 0 || acc[8] != 0 {
        return None;
    }
    Some(I320 {
        negative: a.negative != b.negative,
        limbs: [acc[0], acc[1], acc[2], acc[3], acc[4]],
    })
}

fn hom_mat_validate_target(
    dim: usize,
    degree: usize,
    target_hom_upper: &[I256; HOM_MAT_TOTAL],
) -> HomStatus {
    let active_tri = (dim * (dim + 1)) / 2;
    let mut status = HomStatus::Ok;
    let mut slice = 0usize;
    while slice < HOM_MAT_SLOTS {
        let mut slot = 0usize;
        while slot < HOM_MAT_TRI {
            if status == HomStatus::Ok {
                let c = target_hom_upper[slice * HOM_MAT_TRI + slot];
                if !i256_is_canonical(c) {
                    status = HomStatus::InvalidWord;
                } else if slice > degree && !i256_mag_is_zero(c) {
                    status = HomStatus::InvalidDegree;
                } else if slot >= active_tri && !i256_mag_is_zero(c) {
                    status = HomStatus::InvalidScale;
                }
            }
            slot += 1;
        }
        slice += 1;
    }
    status
}

fn hom_mat_validate_row(dim: usize, degree: usize, row: &HomMatrixFactorRow) -> HomStatus {
    if row.u_pow > 1 || row.one_minus_u_pow > 1 || row.degree > HOM_MAT_ROW_DEG {
        return HomStatus::InvalidDegree;
    }
    if 2 * row.degree + row.u_pow + row.one_minus_u_pow > degree {
        return HomStatus::InvalidDegree;
    }
    if !i256_is_canonical(row.weight) {
        return HomStatus::InvalidWord;
    }
    if row.weight.negative || i256_mag_is_zero(row.weight) {
        return HomStatus::InvalidScale;
    }
    let mut status = HomStatus::Ok;
    let mut k = 0usize;
    while k < HOM_MAT_ROW_SLOTS {
        let mut col = 0usize;
        while col < HOM_MAT_MAX_DIM {
            if status == HomStatus::Ok {
                let c = row.coeffs[hom_mat_row_index(k, col)];
                if !i256_is_canonical(c) {
                    status = HomStatus::InvalidWord;
                } else if k > row.degree && !i256_mag_is_zero(c) {
                    status = HomStatus::InvalidDegree;
                } else if col >= dim && !i256_mag_is_zero(c) {
                    status = HomStatus::InvalidScale;
                }
            }
            col += 1;
        }
        k += 1;
    }
    status
}

fn hom_mat_init_residual(
    dim: usize,
    degree: usize,
    scale: I256,
    target_hom_upper: &[I256; HOM_MAT_TOTAL],
    residual: &mut [I320; HOM_MAT_TOTAL],
) -> HomStatus {
    let active_tri = (dim * (dim + 1)) / 2;
    let mut status = HomStatus::Ok;
    let mut slice = 0usize;
    while slice <= degree {
        let mut slot = 0usize;
        while slot < active_tri {
            if status == HomStatus::Ok {
                let idx = slice * HOM_MAT_TRI + slot;
                match i320_from_product(scale, target_hom_upper[idx]) {
                    Some(v) => residual[idx] = v,
                    None => status = HomStatus::WidthLimit,
                }
            }
            slot += 1;
        }
        slice += 1;
    }
    status
}

fn hom_mat_sub_elevated_entry(
    residual: &mut [I320; HOM_MAT_TOTAL],
    base_slice: usize,
    elev: usize,
    elev_row: &[u64; HOM_MAT_SLOTS],
    slot: usize,
    weighted_prod: I320,
) -> HomStatus {
    let mut status = HomStatus::Ok;
    let mut e = 0usize;
    while e <= elev {
        if let HomStatus::Ok = status {
            let coeff = elev_row[e];
            let dst_idx = (base_slice + e) * HOM_MAT_TRI + slot;
            match i320_mul_u64(weighted_prod, coeff) {
                Some(term) => match i320_sub(residual[dst_idx], term) {
                    Some(next) => residual[dst_idx] = next,
                    None => status = HomStatus::WidthLimit,
                },
                None => status = HomStatus::WidthLimit,
            }
        }
        e += 1;
    }
    status
}

fn hom_mat_sub_row_pair(
    dim: usize,
    elev: usize,
    elev_row: &[u64; HOM_MAT_SLOTS],
    row: &HomMatrixFactorRow,
    i: usize,
    t: usize,
    residual: &mut [I320; HOM_MAT_TOTAL],
) -> HomStatus {
    let base_slice = i + t + row.u_pow;
    let mut status = HomStatus::Ok;
    let mut b = 0usize;
    while b < dim {
        let mut a = 0usize;
        while a <= b {
            if let HomStatus::Ok = status {
                let za = row.coeffs[hom_mat_row_index(i, a)];
                let zb = row.coeffs[hom_mat_row_index(t, b)];
                if !i256_mag_is_zero(za) && !i256_mag_is_zero(zb) {
                    match i320_from_product(za, zb) {
                        Some(prod) => match i320_mul_i256(prod, row.weight) {
                            Some(wp) => {
                                let s = hom_mat_sub_elevated_entry(
                                    residual,
                                    base_slice,
                                    elev,
                                    elev_row,
                                    hom_mat_upper_slot(a, b),
                                    wp,
                                );
                                match s {
                                    HomStatus::Ok => {}
                                    _ => status = s,
                                }
                            }
                            None => status = HomStatus::WidthLimit,
                        },
                        None => status = HomStatus::WidthLimit,
                    }
                }
            }
            a += 1;
        }
        b += 1;
    }
    status
}

fn hom_mat_subtract_row(
    dim: usize,
    degree: usize,
    row: &HomMatrixFactorRow,
    residual: &mut [I320; HOM_MAT_TOTAL],
) -> HomStatus {
    let elev = degree - (2 * row.degree + row.u_pow + row.one_minus_u_pow);
    let elev_row = hom_pascal_row_16(elev);
    let mut status = HomStatus::Ok;
    let mut i = 0usize;
    while i <= row.degree {
        let mut t = 0usize;
        while t <= row.degree {
            if let HomStatus::Ok = status {
                let s = hom_mat_sub_row_pair(dim, elev, &elev_row, row, i, t, residual);
                match s {
                    HomStatus::Ok => {}
                    _ => status = s,
                }
            }
            t += 1;
        }
        i += 1;
    }
    status
}

fn hom_mat_check_slice_dd(dim: usize, slice: usize, residual: &[I320; HOM_MAT_TOTAL]) -> HomStatus {
    let mut status = HomStatus::Ok;
    let mut a = 0usize;
    while a < dim {
        if status == HomStatus::Ok {
            let diag = residual[slice * HOM_MAT_TRI + hom_mat_upper_slot(a, a)];
            if diag.negative {
                status = HomStatus::SignFailed;
            } else {
                let mut off_sum = [0u64; 5];
                let mut b = 0usize;
                while b < dim {
                    if status == HomStatus::Ok && b != a {
                        let entry = residual[slice * HOM_MAT_TRI + hom_mat_sym_slot(a, b)];
                        match add_mag5(off_sum, entry.limbs) {
                            Some(next) => off_sum = next,
                            None => status = HomStatus::WidthLimit,
                        }
                    }
                    b += 1;
                }
                if status == HomStatus::Ok && cmp_mag5(diag.limbs, off_sum) < 0 {
                    status = HomStatus::SignFailed;
                }
            }
        }
        a += 1;
    }
    status
}

/// Division-free Tier-1 verifier for univariate symmetric polynomial matrix
/// positivity on `[0, 1]` via weighted homogeneous factor rows and weak row
/// diagonal dominance (DD) of the residual controls.
///
/// Target encoding: `target_hom_upper` stores the upper triangle (`0 <= a <= b < dim`) of
/// `M(u)` in the **unnormalized** homogeneous basis
/// `M_{a,b}(u) = sum_{j=0}^{degree} target_hom_upper[j * HOM_MAT_TRI + b * (b + 1) / 2 + a] * u^j * (1 - u)^{degree - j}`
/// (accessible via [`hom_mat_entry_index_checked`]); each factor row `f_r` likewise uses
/// unnormalized homogeneous coefficients `f_{r,c}(u) = sum_{j=0}^{q_r} coeffs[j * HOM_MAT_MAX_DIM + c] * u^j * (1 - u)^{q_r - j}`.
/// Callers starting from normalized Bernstein controls `B_j` (where the basis includes
/// `binomial(degree, j)`) must multiply each normalized control `B_j` by `binomial(degree, j)`
/// before passing it in `target_hom_upper`.
///
/// Certifies the exact unnormalized homogeneous polynomial identity
/// `scale * M(u) = R(u) + sum_r w_r u^{a_r} (1 - u)^{b_r} f_r(u) f_r(u)^T`
/// with `scale > 0`, `rows.len() <= HOM_MAT_MAX_ROWS`, `w_r > 0`, `a_r, b_r in {0, 1}`,
/// `2 * q_r + a_r + b_r <= degree`, and every residual slice `R_j` weakly diagonally
/// dominant with nonnegative diagonal. An empty `rows` slice checks direct DD of
/// `scale * M(u)`.
///
/// Returns [`HomStatus::InvalidScale`] for out-of-range `dim`, `rows.len() > HOM_MAT_MAX_ROWS`,
/// non-positive `scale` or row weight, or nonzero entries in inactive matrix columns/slots.
pub fn check_hom_matrix_factor_dd(
    dim: usize,
    degree: usize,
    scale: I256,
    target_hom_upper: &[I256; HOM_MAT_TOTAL],
    rows: &[HomMatrixFactorRow],
) -> HomStatus {
    if dim == 0 || dim > HOM_MAT_MAX_DIM {
        return HomStatus::InvalidScale;
    }
    if degree > HOM_MAT_MAX_DEG {
        return HomStatus::InvalidDegree;
    }
    if rows.len() > HOM_MAT_MAX_ROWS {
        return HomStatus::InvalidScale;
    }
    if !i256_is_canonical(scale) {
        return HomStatus::InvalidWord;
    }
    if scale.negative || i256_mag_is_zero(scale) {
        return HomStatus::InvalidScale;
    }
    let vt = hom_mat_validate_target(dim, degree, target_hom_upper);
    match vt {
        HomStatus::Ok => {}
        _ => return vt,
    }
    let mut status = HomStatus::Ok;
    let mut r_idx = 0usize;
    let mut keep_going = true;
    while r_idx < rows.len() && keep_going {
        let vr = hom_mat_validate_row(dim, degree, &rows[r_idx]);
        match vr {
            HomStatus::Ok => {
                r_idx += 1;
            }
            _ => {
                status = vr;
                keep_going = false;
            }
        }
    }
    match status {
        HomStatus::Ok => {}
        _ => return status,
    }
    let mut residual = [I320_ZERO; HOM_MAT_TOTAL];
    let init = hom_mat_init_residual(dim, degree, scale, target_hom_upper, &mut residual);
    match init {
        HomStatus::Ok => {}
        _ => return init,
    }
    let mut sub_idx = 0usize;
    let mut sub_ok = true;
    while sub_idx < rows.len() && sub_ok {
        let s = hom_mat_subtract_row(dim, degree, &rows[sub_idx], &mut residual);
        match s {
            HomStatus::Ok => {
                sub_idx += 1;
            }
            _ => {
                status = s;
                sub_ok = false;
            }
        }
    }
    match status {
        HomStatus::Ok => {}
        _ => return status,
    }
    let mut slice = 0usize;
    let mut dd_ok = true;
    while slice <= degree && dd_ok {
        let dd = hom_mat_check_slice_dd(dim, slice, &residual);
        match dd {
            HomStatus::Ok => {
                slice += 1;
            }
            _ => {
                status = dd;
                dd_ok = false;
            }
        }
    }
    status
}
