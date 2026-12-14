/// Exact division-free `U512` shifted-product gate:
/// verifies `a * b * 2^shift_lhs < c * d * 2^shift_rhs` (when `strict == true`)
/// or `a * b * 2^shift_lhs <= c * d * 2^shift_rhs` (when `strict == false`).
///
/// Cancels `min(shift_lhs, shift_rhs)` first so at most one side is shifted. Because
/// `a * b < 2^512` and `c * d < 2^512`, any left-shift overflow beyond `2^512` strictly
/// dominates the unshifted opposite side and resolves the inequality directly without
/// reporting [`HomStatus::WidthLimit`].
pub fn check_u512_product_lt_shifted(
    a: [u64; 4],
    b: [u64; 4],
    shift_lhs: u32,
    c: [u64; 4],
    d: [u64; 4],
    shift_rhs: u32,
    strict: bool,
) -> HomStatus {
    let lhs_prod = U512 {
        limbs: mul_mag4_full(a, b),
    };
    let rhs_prod = U512 {
        limbs: mul_mag4_full(c, d),
    };
    if shift_lhs >= shift_rhs {
        let rem_l = shift_lhs - shift_rhs;
        match u512_shl(lhs_prod, rem_l) {
            Some(lhs_s) => {
                let ord = u512_cmp(lhs_s, rhs_prod);
                if (strict && ord < 0) || (!strict && ord <= 0) {
                    HomStatus::Ok
                } else {
                    HomStatus::BracketFailed
                }
            }
            // `lhs_prod * 2^rem_l >= 2^512 > rhs_prod`, so `lhs > rhs`.
            None => HomStatus::BracketFailed,
        }
    } else {
        let rem_r = shift_rhs - shift_lhs;
        match u512_shl(rhs_prod, rem_r) {
            Some(rhs_s) => {
                let ord = u512_cmp(lhs_prod, rhs_s);
                if (strict && ord < 0) || (!strict && ord <= 0) {
                    HomStatus::Ok
                } else {
                    HomStatus::BracketFailed
                }
            }
            // `rhs_prod * 2^rem_r >= 2^512 > lhs_prod`, so `lhs < rhs`.
            None => HomStatus::Ok,
        }
    }
}

fn check_temporal_block_col(
    num_rows: usize,
    num_cols: usize,
    col: usize,
    block_bounds: &[[u64; 4]],
    z_bound: [u64; 4],
    require_strict: bool,
) -> HomStatus {
    let mut sum = [0u64; 4];
    let mut ok = true;
    let mut row = 0usize;
    while row < num_rows && ok {
        let entry = block_bounds[row * num_cols + col];
        match add_mag4(sum, entry) {
            Some(next) => {
                sum = next;
                row += 1;
            }
            // Nonnegative partial sum reached `2^256 > z_bound`.
            None => {
                ok = false;
            }
        }
    }
    if !ok {
        return HomStatus::BracketFailed;
    }
    let ord = cmp_mag4(sum, z_bound);
    if (require_strict && ord < 0) || (!require_strict && ord <= 0) {
        HomStatus::Ok
    } else {
        HomStatus::BracketFailed
    }
}

/// Exact division-free K3 mixed-norm temporal block-column majorant verifier.
///
/// Given a row-major `num_rows x num_cols` table of nonnegative 256-bit block norm upper
/// bounds `block_bounds[m * num_cols + n]` (`1 <= num_rows, num_cols <= TEMPORAL_BLOCK_MAX_DIM`)
/// on a common positive scale, verifies that every column sum satisfies
/// `sum_{m=0}^{num_rows - 1} block_bounds[m, n] <= z_bound` (or `< z_bound` when
/// `require_strict` is `true`).
pub fn check_temporal_block_majorant(
    num_rows: usize,
    num_cols: usize,
    block_bounds: &[[u64; 4]],
    z_bound: [u64; 4],
    require_strict: bool,
) -> HomStatus {
    if num_rows == 0
        || num_cols == 0
        || num_rows > TEMPORAL_BLOCK_MAX_DIM
        || num_cols > TEMPORAL_BLOCK_MAX_DIM
    {
        return HomStatus::InvalidScale;
    }
    let expected_len = match num_rows.checked_mul(num_cols) {
        Some(len) => len,
        None => return HomStatus::InvalidScale,
    };
    if block_bounds.len() != expected_len {
        return HomStatus::InvalidScale;
    }
    let mut status = HomStatus::Ok;
    let mut col = 0usize;
    let mut keep_going = true;
    while col < num_cols && keep_going {
        let s = check_temporal_block_col(
            num_rows,
            num_cols,
            col,
            block_bounds,
            z_bound,
            require_strict,
        );
        match s {
            HomStatus::Ok => {
                col += 1;
            }
            _ => {
                status = s;
                keep_going = false;
            }
        }
    }
    status
}

/// Parameters for the coupled `2 x 2` weighted matrix contraction gate (`F1`).
///
/// Represents a nonnegative rational `2 x 2` majorant matrix
/// `(1 / denom) * [[k00, k01], [k10, k11]]` (`denom > 0`) and a strictly positive
/// weighting vector `(v0, v1)` (`v0 > 0`, `v1 > 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightedMatrix2x2Input {
    /// `(0, 0)` nonnegative majorant numerator.
    pub k00: [u64; 4],
    /// `(0, 1)` nonnegative majorant numerator.
    pub k01: [u64; 4],
    /// `(1, 0)` nonnegative majorant numerator.
    pub k10: [u64; 4],
    /// `(1, 1)` nonnegative majorant numerator.
    pub k11: [u64; 4],
    /// Strictly positive weight component `v_0 > 0`.
    pub v0: [u64; 4],
    /// Strictly positive weight component `v_1 > 0`.
    pub v1: [u64; 4],
    /// Strictly positive common denominator `denom > 0`.
    pub denom: [u64; 4],
}

fn check_weighted_row_2(
    k_a: [u64; 4],
    k_b: [u64; 4],
    v0: [u64; 4],
    v1: [u64; 4],
    denom: [u64; 4],
    v_self: [u64; 4],
) -> HomStatus {
    let p0 = U512 {
        limbs: mul_mag4_full(k_a, v0),
    };
    let p1 = U512 {
        limbs: mul_mag4_full(k_b, v1),
    };
    let rhs = U512 {
        limbs: mul_mag4_full(denom, v_self),
    };
    match u512_add(p0, p1) {
        Some(lhs) => {
            if u512_cmp(lhs, rhs) < 0 {
                HomStatus::Ok
            } else {
                HomStatus::BracketFailed
            }
        }
        // `p0 + p1 >= 2^512 > rhs`, so `(K v)_i < denom * v_i` fails.
        None => HomStatus::BracketFailed,
    }
}

/// Exact division-free `U512` verifier for coupled `2 x 2` weighted matrix contraction (`F1`).
///
/// Certifies `v0 > 0`, `v1 > 0`, `denom > 0`, and both strict componentwise inequalities
/// `k00 * v0 + k01 * v1 < denom * v0` and `k10 * v0 + k11 * v1 < denom * v1` in exact
/// 512-bit arithmetic, implying that the weighted `l^infty` norm induced by `(v0, v1)`
/// contracts `(1 / denom) * K` strictly below `1`.
pub fn check_weighted_matrix_contraction_2x2(input: &WeightedMatrix2x2Input) -> HomStatus {
    let zero4 = [0u64; 4];
    if cmp_mag4(input.v0, zero4) == 0
        || cmp_mag4(input.v1, zero4) == 0
        || cmp_mag4(input.denom, zero4) == 0
    {
        return HomStatus::InvalidScale;
    }
    let s0 = check_weighted_row_2(
        input.k00,
        input.k01,
        input.v0,
        input.v1,
        input.denom,
        input.v0,
    );
    match s0 {
        HomStatus::Ok => {}
        _ => return s0,
    }
    check_weighted_row_2(
        input.k10,
        input.k11,
        input.v0,
        input.v1,
        input.denom,
        input.v1,
    )
}
