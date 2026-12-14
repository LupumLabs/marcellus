/// Maximum matrix dimension supported by [`check_sym_matrix_factor_dd_deg0`].
pub const SYM_DD_MAX_DIM: usize = 200;

/// Maximum factor rank supported by [`check_sym_matrix_factor_dd_deg0`].
pub const SYM_DD_MAX_RANK: usize = 200;

/// Maximum block dimension supported by [`check_temporal_block_majorant`].
pub const TEMPORAL_BLOCK_MAX_DIM: usize = 4096;

/// Checked column-major upper-triangle slot index `b * (b + 1) / 2 + a`
/// (`a = min(row, col)`, `b = max(row, col)`) for symmetric coordinates `(row, col)`
/// in a `dim x dim` degree-0 target matrix (`1 <= dim <= SYM_DD_MAX_DIM`).
pub const fn sym_dd_upper_slot_checked(dim: usize, row: usize, col: usize) -> Option<usize> {
    if dim == 0 || dim > SYM_DD_MAX_DIM || row >= dim || col >= dim {
        return None;
    }
    let (a, b) = if row <= col { (row, col) } else { (col, row) };
    Some((b * (b + 1)) / 2 + a)
}

/// Checked row-major index `factor_idx * dim + col` into the packed `factor_rows` slice
/// of [`check_sym_matrix_factor_dd_deg0`] (`1 <= dim <= SYM_DD_MAX_DIM`,
/// `factor_idx < rank <= SYM_DD_MAX_RANK`, `col < dim`).
pub const fn sym_dd_factor_index_checked(
    dim: usize,
    rank: usize,
    factor_idx: usize,
    col: usize,
) -> Option<usize> {
    if dim == 0 || dim > SYM_DD_MAX_DIM || rank > SYM_DD_MAX_RANK {
        return None;
    }
    if factor_idx >= rank || col >= dim {
        return None;
    }
    Some(factor_idx * dim + col)
}

fn sym_dd_slot(a: usize, b: usize) -> usize {
    if a <= b {
        (b * (b + 1)) / 2 + a
    } else {
        (a * (a + 1)) / 2 + b
    }
}

fn sym_dd_validate_canonical_slice(xs: &[I256]) -> HomStatus {
    let mut status = HomStatus::Ok;
    let mut idx = 0usize;
    let mut keep_going = true;
    while idx < xs.len() && keep_going {
        if !i256_is_canonical(xs[idx]) {
            status = HomStatus::InvalidWord;
            keep_going = false;
        } else {
            idx += 1;
        }
    }
    status
}

fn sym_dd_validate_nonneg_slice(xs: &[I256], require_strict: bool) -> HomStatus {
    let mut status = HomStatus::Ok;
    let mut idx = 0usize;
    let mut keep_going = true;
    while idx < xs.len() && keep_going {
        let v = xs[idx];
        if !i256_is_canonical(v) {
            status = HomStatus::InvalidWord;
            keep_going = false;
        } else if v.negative || (require_strict && i256_mag_is_zero(v)) {
            status = HomStatus::InvalidScale;
            keep_going = false;
        } else {
            idx += 1;
        }
    }
    status
}

#[allow(clippy::too_many_arguments)]
fn sym_dd_entry_residual(
    dim: usize,
    rank: usize,
    i: usize,
    j: usize,
    scale: I256,
    target_upper: &[I256],
    factor_rows: &[I256],
    weights: &[I256],
) -> Option<I320> {
    let slot = sym_dd_slot(i, j);
    let mut acc = match i320_from_product(scale, target_upper[slot]) {
        Some(v) => v,
        None => return None,
    };
    let mut k = 0usize;
    let mut ok = true;
    while k < rank && ok {
        let wk = weights[k];
        if i256_mag_is_zero(wk) {
            k += 1;
        } else {
            let base = k * dim;
            let vi = factor_rows[base + i];
            let vj = factor_rows[base + j];
            match i320_from_product(vi, vj) {
                Some(prod) => match i320_mul_i256(prod, wk) {
                    Some(wp) => match i320_sub(acc, wp) {
                        Some(next) => {
                            acc = next;
                            k += 1;
                        }
                        None => ok = false,
                    },
                    None => ok = false,
                },
                None => ok = false,
            }
        }
    }
    if ok { Some(acc) } else { None }
}

#[allow(clippy::too_many_arguments)]
fn sym_dd_check_row(
    dim: usize,
    rank: usize,
    i: usize,
    scale: I256,
    target_upper: &[I256],
    factor_rows: &[I256],
    weights: &[I256],
    margin: I256,
) -> HomStatus {
    let mut diag = I320_ZERO;
    let mut off_sum = [0u64; 5];
    let mut status = HomStatus::Ok;
    let mut j = 0usize;
    let mut keep_going = true;
    while j < dim && keep_going {
        match sym_dd_entry_residual(dim, rank, i, j, scale, target_upper, factor_rows, weights) {
            Some(entry) => {
                if j == i {
                    diag = entry;
                    j += 1;
                } else {
                    match add_mag5(off_sum, entry.limbs) {
                        Some(next) => {
                            off_sum = next;
                            j += 1;
                        }
                        None => {
                            status = HomStatus::WidthLimit;
                            keep_going = false;
                        }
                    }
                }
            }
            None => {
                status = HomStatus::WidthLimit;
                keep_going = false;
            }
        }
    }
    match status {
        HomStatus::Ok => {}
        _ => return status,
    }
    if diag.negative {
        return HomStatus::SignFailed;
    }
    let margin5 = [
        margin.limbs[0],
        margin.limbs[1],
        margin.limbs[2],
        margin.limbs[3],
        0,
    ];
    let req = match add_mag5(off_sum, margin5) {
        Some(v) => v,
        None => return HomStatus::WidthLimit,
    };
    if cmp_mag5(diag.limbs, req) < 0 {
        HomStatus::SignFailed
    } else {
        HomStatus::Ok
    }
}

/// Division-free `O(1)`-stack row-streaming degree-0 symmetric matrix factor-DD verifier
/// supporting `1 <= dim <= SYM_DD_MAX_DIM` (`200`) and `0 <= rank <= SYM_DD_MAX_RANK` (`200`).
///
/// Target encoding: `target_upper` has exact length `dim * (dim + 1) / 2` storing the
/// column-major upper triangle `target_upper[b * (b + 1) / 2 + a]` (`0 <= a <= b < dim`,
/// accessible via [`sym_dd_upper_slot_checked`]); `factor_rows` has exact length `rank * dim`
/// in row-major order `factor_rows[k * dim + c]` (accessible via [`sym_dd_factor_index_checked`]);
/// `weights` has exact length `rank` (`weights[k] >= 0`); `margins` has exact length `dim`
/// (`margins[i] > 0` when `require_strict` is `true`, else `margins[i] >= 0`).
///
/// Streams each entry `(i, j)` of `R = scale * M - sum_{k=0}^{rank-1} weights[k] * v_k v_k^T`
/// into a single local `I320` accumulator and checks
/// `R_{i,i} >= margins[i] + sum_{j != i} |R_{i,j}|` for every row `0 <= i < dim`.
/// Returning [`HomStatus::Ok`] certifies `x^T M x >= (1 / scale) * sum_i margins[i] * x_i^2`,
/// proving `M` is symmetric positive semidefinite (and strictly positive definite when
/// `require_strict` is `true`).
#[allow(clippy::too_many_arguments)]
pub fn check_sym_matrix_factor_dd_deg0(
    dim: usize,
    rank: usize,
    require_strict: bool,
    scale: I256,
    target_upper: &[I256],
    factor_rows: &[I256],
    weights: &[I256],
    margins: &[I256],
) -> HomStatus {
    if dim == 0 || dim > SYM_DD_MAX_DIM || rank > SYM_DD_MAX_RANK {
        return HomStatus::InvalidScale;
    }
    let tri = (dim * (dim + 1)) / 2;
    if target_upper.len() != tri
        || factor_rows.len() != rank * dim
        || weights.len() != rank
        || margins.len() != dim
    {
        return HomStatus::InvalidScale;
    }
    if !i256_is_canonical(scale) {
        return HomStatus::InvalidWord;
    }
    if scale.negative || i256_mag_is_zero(scale) {
        return HomStatus::InvalidScale;
    }
    let vt = sym_dd_validate_canonical_slice(target_upper);
    match vt {
        HomStatus::Ok => {}
        _ => return vt,
    }
    let vf = sym_dd_validate_canonical_slice(factor_rows);
    match vf {
        HomStatus::Ok => {}
        _ => return vf,
    }
    let vw = sym_dd_validate_nonneg_slice(weights, false);
    match vw {
        HomStatus::Ok => {}
        _ => return vw,
    }
    let vm = sym_dd_validate_nonneg_slice(margins, require_strict);
    match vm {
        HomStatus::Ok => {}
        _ => return vm,
    }
    let mut status = HomStatus::Ok;
    let mut i = 0usize;
    let mut keep_going = true;
    while i < dim && keep_going {
        let s = sym_dd_check_row(
            dim,
            rank,
            i,
            scale,
            target_upper,
            factor_rows,
            weights,
            margins[i],
        );
        match s {
            HomStatus::Ok => {
                i += 1;
            }
            _ => {
                status = s;
                keep_going = false;
            }
        }
    }
    status
}
