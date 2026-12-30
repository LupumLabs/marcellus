//! 4D fold Krawczyk and square-root-free guide-field slab-corridor kernels.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::WallCertReject;
use super::quotient_biermann::SignedI256;
use crate::exact_limbs::{
    U256, U512, u256_is_zero, u512_add, u512_from_u64, u512_from_u128, u512_from_u256, u512_le,
    u512_lt, u512_mul_u64, u512_mul_u128, u512_sub,
};

/// Input contract for [`verify_4d_fold_krawczyk`](super::super::verify_4d_fold_krawczyk).
///
/// For the 4D augmented fold system `F(x, y, z, mu) = (G(x, y, z, mu), det D_x G(x, y, z, mu))`
/// on a box `K = prod_{i=0}^3 [c_i - r_i, c_i + r_i]` with nonsingular `4 x 4` preconditioner `M`:
/// - `center_abs[i] / center_den >= |(M F(c))_i|` (componentwise center residual bounds),
/// - `lip_rows[i][j] / lip_den >= sup_{v in K} |(I - M DF(v))_{i j}|` (box-wide entrywise bounds
///   on `I - M DF`),
/// - `radii[i] / rad_den = r_i > 0` (positive box half-widths).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FoldKrawczyk4DParams {
    /// Componentwise upper-bound numerators for `|(M F(c))_i|`.
    pub center_abs: [u64; 4],
    /// Positive center-bound denominator `center_den > 0`.
    pub center_den: u64,
    /// Nonnegative box-wide upper-bound numerators for `sup_K |(I - M DF)_{i j}|`.
    pub lip_rows: [[u64; 4]; 4],
    /// Positive Lipschitz-bound denominator `lip_den > 0`.
    pub lip_den: u64,
    /// Positive box half-width numerators `radii[i] > 0`.
    pub radii: [u64; 4],
    /// Positive box half-width denominator `rad_den > 0`.
    pub rad_den: u64,
}

/// Verify the exact 4D Krawczyk self-mapping and strict contraction inequalities in `U512`
/// (`<= 195` bits, never overflows for valid `u64` inputs), matching Lean
/// `fold_4d_krawczyk_and_complement_exclusion`:
/// - Strict weighted contraction: `sum_{j=0}^3 lip_rows[i][j] * radii[j] < lip_den * radii[i]`,
/// - Strict Krawczyk inclusion: `|M F(c)|_i + sum_{j=0}^3 B_{ij} r_j < r_i` for every `i in 0..4`.
///
/// **Caller premises**: Checks only the scalar 4D Krawczyk inequalities. Concluding a unique
/// unoriented nondegenerate fold inside `K` requires independently verifying the componentwise
/// center bounds, box-wide `I - M DF` bounds, nonsingularity of `M`, box-wide nondegenerate fold
/// curvature (`l . G_mu != 0`, `l . D_x^2 G[v, v] != 0`), and complement exclusion outside `K`.
/// Classifying the fold as a birth (rather than annihilation) as `mu` increases additionally
/// requires verifying the sign of `-(l . G_mu) / (l . D_x^2 G[v, v])`.
pub const fn verify_4d_fold_krawczyk(p: FoldKrawczyk4DParams) -> Result<(), WallCertReject> {
    if p.center_den == 0 || p.lip_den == 0 || p.rad_den == 0 {
        return Err(WallCertReject::Domain);
    }
    let mut i = 0_usize;
    while i < 4 {
        if p.radii[i] == 0 {
            return Err(WallCertReject::Domain);
        }
        i += 1;
    }

    let ld = p.lip_den as u128;
    let rd = p.rad_den as u128;
    let ld_rd = ld * rd;

    let mut row = 0_usize;
    while row < 4 {
        // Compute row_dot = sum_j lip_rows[row][j] * radii[j] in U512 (<= 130 bits).
        let mut row_dot = u512_from_u64(0);
        let mut col = 0_usize;
        while col < 4 {
            let prod = (p.lip_rows[row][col] as u128) * (p.radii[col] as u128);
            let Some(next) = u512_add(row_dot, u512_from_u128(prod)) else {
                return Err(WallCertReject::Overflow);
            };
            row_dot = next;
            col += 1;
        }
        // 1. Strict contraction: row_dot < lip_den * radii[row].
        let rhs_contr = u512_from_u128(ld * (p.radii[row] as u128));
        if !u512_lt(row_dot, rhs_contr) {
            return Err(WallCertReject::MarginFailed);
        }
        // 2. Strict self-map clearing center_den * lip_den * rad_den:
        //    center_abs[row] * lip_den * rad_den + row_dot * center_den < radii[row] * lip_den * center_den
        let Some(c_term) = u512_mul_u128(u512_from_u64(p.center_abs[row]), ld_rd) else {
            return Err(WallCertReject::Overflow);
        };
        let Some(q_term) = u512_mul_u64(row_dot, p.center_den) else {
            return Err(WallCertReject::Overflow);
        };
        let Some(lhs) = u512_add(c_term, q_term) else {
            return Err(WallCertReject::Overflow);
        };
        let Some(rhs) = u512_mul_u64(rhs_contr, p.center_den) else {
            return Err(WallCertReject::Overflow);
        };
        if !u512_lt(lhs, rhs) {
            return Err(WallCertReject::MarginFailed);
        }
        row += 1;
    }
    Ok(())
}

/// Input contract for [`verify_guide_field_slab_corridor`](super::super::verify_guide_field_slab_corridor).
///
/// All spatial coordinates and drifts share a common positive denominator `coord_den > 0`:
/// - Entrance box `[ix_lo, ix_hi] x [iy_lo, iy_hi]`,
/// - Certified safety tube `[tube_x_lo, tube_x_hi] x [tube_y_lo, tube_y_hi]`,
/// - `dx = [dx_lo, dx_hi]` and `dy = [dy_lo, dy_hi]` MUST enclose the slab thickness `L_z` times
///   the independently verified **pointwise slope intervals** `[l_x, u_x]` and `[l_y, u_y]`
///   (`B_z > 0`, `l_x B_z <= B_x <= u_x B_z`, `l_y B_z <= B_y <= u_y B_z`) over the entire safety
///   tube `[tube_x] x [tube_y] x [z_0, z_1]` (NOT exit-only displacement, so that the hull of the
///   entrance and exit boxes contains the trajectory at every intermediate `z in [z_0, z_1]`),
/// - Certified exit-footprint `y`-interval at comparison time `t_0` (`[old_y_lo, old_y_hi]`)
///   enclosing the reference-time exits of the **same registered entrance set** `[ix] x [iy]` in
///   the same registered exit coordinates,
/// - Caller-certified parallel voltage lower bound `0 < v_min_num / v_den <= L_z * l_V` on the
///   same slab (this kernel checks positivity `v_min_num > 0` of that bound).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuideFieldCorridorParams {
    /// Entrance box `x`-interval `[ix_lo, ix_hi]` (`ix_lo <= ix_hi`).
    pub ix: [i64; 2],
    /// Entrance box `y`-interval `[iy_lo, iy_hi]` (`iy_lo <= iy_hi`).
    pub iy: [i64; 2],
    /// Safety tube `x`-interval `[tube_x_lo, tube_x_hi]`.
    pub tube_x: [i64; 2],
    /// Safety tube `y`-interval `[tube_y_lo, tube_y_hi]`.
    pub tube_y: [i64; 2],
    /// Tube-wide slab-thickness-scaled `x`-slope enclosure `L_z * [l_x, u_x]` (`dx_lo <= dx_hi`).
    pub dx: [i64; 2],
    /// Tube-wide slab-thickness-scaled `y`-slope enclosure `L_z * [l_y, u_y]` (`dy_lo <= dy_hi`).
    pub dy: [i64; 2],
    /// Registered reference exit `y`-interval `[old_y_lo, old_y_hi]` at `t_0`.
    pub old_exit_y: [i64; 2],
    /// Common positive coordinate denominator `coord_den > 0`.
    pub coord_den: u64,
    /// Strictly positive parallel voltage lower-bound numerator `v_min_num > 0`.
    pub v_min_num: u64,
    /// Positive parallel voltage denominator `v_den > 0`.
    pub v_den: u64,
}

/// Verify the square-root-free, division-free non-null guide-field slab-corridor
/// containment, strictly disjoint supplied exit-footprint bounds, and positivity of a
/// caller-certified parallel voltage lower bound, matching Lean
/// `guide_field_corridor_disjoint_exits_and_voltage`:
/// 1. Entrance and propagated `x`-enclosure stay strictly inside `tube_x`:
///    `tube_x[0] < min(ix[0], ix[0] + dx[0])` and `max(ix[1], ix[1] + dx[1]) < tube_x[1]`;
/// 2. Entrance and propagated `y`-enclosure stay strictly inside `tube_y`:
///    `tube_y[0] < min(iy[0], iy[0] + dy[0])` and `max(iy[1], iy[1] + dy[1]) < tube_y[1]`;
/// 3. Supplied new exit footprint `[iy[0] + dy[0], iy[1] + dy[1]]` is strictly disjoint from
///    `old_exit_y` (`old_exit_y[1] < iy[0] + dy[0]` or `iy[1] + dy[1] < old_exit_y[0]`);
/// 4. Positivity of the caller-certified parallel voltage lower bound (`v_min_num > 0`).
///
/// **Caller premises**: This kernel checks tube containment, disjointness of the supplied exit
/// bounds, and positivity `v_min_num > 0`. Concluding tube-wide trajectory containment and a
/// registered connectivity change additionally requires the caller to independently certify, on
/// the same slab and registered exit coordinates:
/// - Well-defined field-line flow on the safety tube `[tube_x] x [tube_y] x [z_0, z_1]` (for
///   example, slab-chart slopes `(B_x / B_z, B_y / B_z)` continuous in `z` and locally Lipschitz
///   in `(x, y)`), together with pointwise slab-chart inequalities `B_z > 0`,
///   `l_x B_z <= B_x <= u_x B_z`, `l_y B_z <= B_y <= u_y B_z`, and `l_V B_z <= E . B <= u_V B_z`,
///   where `dx` encloses `L_z * [l_x, u_x]` and `dy` encloses `L_z * [l_y, u_y]` (never supply
///   exit-only displacement bounds, which fail to rule out lines that exit and reenter the tube);
/// - That `old_exit_y` encloses the reference-time (`t_0`) exits of the **same registered
///   entrance set** `[ix] x [iy]` in the same registered exit coordinates;
/// - That `0 < v_min_num / v_den <= L_z * l_V` on that slab (positive voltage alone does NOT
///   imply connectivity change, per Lean `constant_voltage_zero_curl_counterexample`).
pub const fn verify_guide_field_slab_corridor(
    p: GuideFieldCorridorParams,
) -> Result<(), WallCertReject> {
    if p.coord_den == 0
        || p.v_den == 0
        || p.ix[0] > p.ix[1]
        || p.iy[0] > p.iy[1]
        || p.tube_x[0] >= p.tube_x[1]
        || p.tube_y[0] >= p.tube_y[1]
        || p.dx[0] > p.dx[1]
        || p.dy[0] > p.dy[1]
        || p.old_exit_y[0] > p.old_exit_y[1]
    {
        return Err(WallCertReject::Domain);
    }
    if p.v_min_num == 0 {
        return Err(WallCertReject::MarginFailed);
    }
    let ix_lo = p.ix[0] as i128;
    let ix_hi = p.ix[1] as i128;
    let iy_lo = p.iy[0] as i128;
    let iy_hi = p.iy[1] as i128;
    let tx_lo = p.tube_x[0] as i128;
    let tx_hi = p.tube_x[1] as i128;
    let ty_lo = p.tube_y[0] as i128;
    let ty_hi = p.tube_y[1] as i128;

    let new_x_lo = ix_lo + (p.dx[0] as i128);
    let new_x_hi = ix_hi + (p.dx[1] as i128);
    let new_y_lo = iy_lo + (p.dy[0] as i128);
    let new_y_hi = iy_hi + (p.dy[1] as i128);

    let min_x = if ix_lo < new_x_lo { ix_lo } else { new_x_lo };
    let max_x = if ix_hi > new_x_hi { ix_hi } else { new_x_hi };
    let min_y = if iy_lo < new_y_lo { iy_lo } else { new_y_lo };
    let max_y = if iy_hi > new_y_hi { iy_hi } else { new_y_hi };

    if !(tx_lo < min_x && max_x < tx_hi && ty_lo < min_y && max_y < ty_hi) {
        return Err(WallCertReject::MarginFailed);
    }
    let old_lo = p.old_exit_y[0] as i128;
    let old_hi = p.old_exit_y[1] as i128;
    if old_hi < new_y_lo || new_y_hi < old_lo {
        Ok(())
    } else {
        Err(WallCertReject::MarginFailed)
    }
}

/// Orientation of a certified nondegenerate 4D fold bifurcation as parameter `mu` increases
///.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FoldOrientation {
    /// Local minimum of `mu(s)` (`mu''(s_*) = -b / (d^2 a) > 0`, i.e., `-a * b > 0`):
    /// zero roots below `mu_*`, two opposite-index roots above `mu_*`.
    Birth,
    /// Local maximum of `mu(s)` (`mu''(s_*) = -b / (d^2 a) < 0`, i.e., `-a * b < 0`):
    /// two opposite-index roots below `mu_*`, zero roots above `mu_*`.
    Annihilation,
}

/// Input contract for [`verify_4d_fold_cofactor_sign`](super::super::verify_4d_fold_cofactor_sign).
///
/// Represents box-wide rational enclosures `[d_lo, d_hi] / d_den`, `[a_lo, a_hi] / a_den`, and
/// `[b_lo, b_hi] / b_den` for the 4D cofactor-vector fold quantities `(d, a, b)` constructed from
/// a chosen `2 x 2` spatial minor `A` of `D_x G` with row-permutation parity `sigma_row in {-1, +1}`:
/// - `d = det(A)` (certifies `rank(D_x G) >= 2` on the box and `rank(D_x G) = 2` on `{det = 0}`),
/// - `a = L^T G_mu` (unfolding transversality, `R_mu = (sigma_row * a) / d`),
/// - `b = sum_i L_i T^T (D_x^2 G_i) T` (fold curvature, `R_{ss} = (sigma_row * b) / d^3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FoldCofactorIntervalParams {
    /// Row-permutation parity of the chosen `2 x 2` minor (`-1` or `+1`).
    pub sigma_row: i8,
    /// Lower numerator of minor determinant enclosure `d_lo / d_den` (`d_lo <= d_hi`).
    pub d_lo: i64,
    /// Upper numerator of minor determinant enclosure `d_hi / d_den`.
    pub d_hi: i64,
    /// Positive denominator for `d` (`d_den > 0`).
    pub d_den: u64,
    /// Lower numerator of unfolding enclosure `a_lo / a_den` (`a_lo <= a_hi`).
    pub a_lo: i64,
    /// Upper numerator of unfolding enclosure `a_hi / a_den`.
    pub a_hi: i64,
    /// Positive denominator for `a` (`a_den > 0`).
    pub a_den: u64,
    /// Lower numerator of curvature enclosure `b_lo / b_den` (`b_lo <= b_hi`).
    pub b_lo: i64,
    /// Upper numerator of curvature enclosure `b_hi / b_den`.
    pub b_hi: i64,
    /// Positive denominator for `b` (`b_den > 0`).
    pub b_den: u64,
}

/// Verify the cofactor-vector strict sign exclusion for `(d, a, b)` and classify the fold
/// as [`FoldOrientation::Birth`] (`-a * b > 0`) or [`FoldOrientation::Annihilation`]
/// (`-a * b < 0`), matching Lean `cofactor_fold_invariance_and_z_abs_z_counterexample`.
///
/// Both `d` and `-a * b` are invariant under flipping `sigma_row in {-1, +1}`; `sigma_row` is
/// carried explicitly as a row-parity consistency check under the caller-verified same-pivot,
/// same-residual premise of [`verify_seam_fold_certificate`] (it does NOT establish pivot identity
/// across distinct minors that share the same parity).
///
/// **Caller premises**: Checks only the scalar interval validity, strict zero exclusion, and
/// orientation sign. Concluding a unique oriented fold inside `K` additionally requires certifying
/// that the supplied intervals enclose `(d, a, b)` over the entire Krawczyk box `K` (e.g., via
/// tensor Bernstein bounds) and passing [`verify_4d_fold_krawczyk`] on `K`.
pub const fn verify_4d_fold_cofactor_sign(
    p: FoldCofactorIntervalParams,
) -> Result<FoldOrientation, WallCertReject> {
    if (p.sigma_row != 1 && p.sigma_row != -1)
        || p.d_den == 0
        || p.a_den == 0
        || p.b_den == 0
        || p.d_lo > p.d_hi
        || p.a_lo > p.a_hi
        || p.b_lo > p.b_hi
    {
        return Err(WallCertReject::Domain);
    }
    let d_nonzero = p.d_lo > 0 || p.d_hi < 0;
    let a_nonzero = p.a_lo > 0 || p.a_hi < 0;
    let b_nonzero = p.b_lo > 0 || p.b_hi < 0;
    if !(d_nonzero && a_nonzero && b_nonzero) {
        return Err(WallCertReject::MarginFailed);
    }
    let a_pos = p.a_lo > 0;
    let b_pos = p.b_lo > 0;
    if a_pos != b_pos {
        Ok(FoldOrientation::Birth)
    } else {
        Ok(FoldOrientation::Annihilation)
    }
}

/// Input contract for [`verify_seam_fold_certificate`](super::super::verify_seam_fold_certificate).
///
/// Couples two incident closed half-boxes (`left`, `right`) of a single seam-spanning parent box
/// `K = K_left U K_right` across a `C^1` piecewise-polynomial chart face:
/// - `center_abs / center_den` and `radii / rad_den` define the single parent box `K` spanning
///   the shared seam (so a root lying on the seam sits strictly inside `K`, never on its boundary);
/// - `left_lip_rows / lip_den` and `right_lip_rows / lip_den` bound `|(I - M DF)_{ij}|` over the
///   left and right closed half-boxes using the SAME nonsingular preconditioner `M` and common
///   positive denominator `lip_den > 0` (the kernel takes their entrywise max to form the box-wide
///   bound on `K`);
/// - `left_cofactor` and `right_cofactor` enclose `(d, a, b)` on each closed half-box using the
///   SAME `2 x 2` minor pivot and residual row (`left_cofactor.sigma_row == right_cofactor.sigma_row`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SeamFoldParams {
    /// Componentwise upper-bound numerators for `|(M F(c))_i|` at the center `c` of parent box `K`.
    pub center_abs: [u64; 4],
    /// Positive center-bound denominator (`center_den > 0`).
    pub center_den: u64,
    /// Positive box half-widths `radii[i] > 0` of the seam-spanning parent box `K`.
    pub radii: [u64; 4],
    /// Positive box half-width denominator (`rad_den > 0`).
    pub rad_den: u64,
    /// Entrywise upper-bound numerators for `sup_{K_left} |(I - M DF)_{ij}|`.
    pub left_lip_rows: [[u64; 4]; 4],
    /// Entrywise upper-bound numerators for `sup_{K_right} |(I - M DF)_{ij}|`.
    pub right_lip_rows: [[u64; 4]; 4],
    /// Common positive denominator for `left_lip_rows` and `right_lip_rows` (`lip_den > 0`).
    pub lip_den: u64,
    /// Box-wide cofactor enclosures on `K_left` (must use the same pivot/residual row as `right_cofactor`).
    pub left_cofactor: FoldCofactorIntervalParams,
    /// Box-wide cofactor enclosures on `K_right` (must use the same pivot/residual row as `left_cofactor`).
    pub right_cofactor: FoldCofactorIntervalParams,
}

/// Verify the `C^1` seam geometric fold certificate on a single seam-spanning box
/// `K = K_left U K_right`:
/// 1. Forms the exact entrywise hull `lip_rows[i][j] = max(left_lip_rows[i][j], right_lip_rows[i][j])`
///    across both incident polynomial pieces and verifies a SINGLE [`verify_4d_fold_krawczyk`]
///    contraction on `K` (certifying a unique augmented root strictly inside `K`, including roots
///    lying directly on the shared seam face);
/// 2. Verifies [`verify_4d_fold_cofactor_sign`] on both half-boxes and enforces identical
///    row-permutation parity (`left_cofactor.sigma_row == right_cofactor.sigma_row`);
/// 3. Verifies that the reduced unfolding sign `sgn(a / d)` and curvature sign `sgn(b / d^3)`
///    agree on both sides of the seam (rejecting opposite-curvature `C^1` counterexamples such as
///    `G = (z |z| - mu, x, y)`).
///
/// **Caller premises**: Concluding a unique geometric two-branch fold located at (or crossing) the
/// shared seam additionally requires independently certifying:
/// - That `F` is continuous across the seam and both `left_lip_rows`, `right_lip_rows` bound
///   `I - M DF` with the same nonsingular preconditioner `M` on `K_left` and `K_right`;
/// - That `left_cofactor` and `right_cofactor` use the exact same `2 x 2` minor pivot and residual
///   equation on both pieces so `a / d` and `b / d^3` share a single sign convention;
/// - Any separate seam-localization witness placing the same augmented root directly on the shared
///   seam face (e.g., exact vanishing `F(c) = 0` at a point `c` on the seam face).
pub const fn verify_seam_fold_certificate(
    p: SeamFoldParams,
) -> Result<FoldOrientation, WallCertReject> {
    if p.left_cofactor.sigma_row != p.right_cofactor.sigma_row {
        return Err(WallCertReject::Domain);
    }
    let mut lip_rows = [[0_u64; 4]; 4];
    let mut r = 0_usize;
    while r < 4 {
        let mut c = 0_usize;
        while c < 4 {
            let lv = p.left_lip_rows[r][c];
            let rv = p.right_lip_rows[r][c];
            lip_rows[r][c] = if lv >= rv { lv } else { rv };
            c += 1;
        }
        r += 1;
    }
    let parent_krawczyk = FoldKrawczyk4DParams {
        center_abs: p.center_abs,
        center_den: p.center_den,
        lip_rows,
        lip_den: p.lip_den,
        radii: p.radii,
        rad_den: p.rad_den,
    };
    if let Err(e) = verify_4d_fold_krawczyk(parent_krawczyk) {
        return Err(e);
    }
    let left_orient = match verify_4d_fold_cofactor_sign(p.left_cofactor) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    let right_orient = match verify_4d_fold_cofactor_sign(p.right_cofactor) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    let left_a_norm_pos = (p.left_cofactor.a_lo > 0) ^ (p.left_cofactor.d_hi < 0);
    let right_a_norm_pos = (p.right_cofactor.a_lo > 0) ^ (p.right_cofactor.d_hi < 0);
    let left_b_norm_pos = (p.left_cofactor.b_lo > 0) ^ (p.left_cofactor.d_hi < 0);
    let right_b_norm_pos = (p.right_cofactor.b_lo > 0) ^ (p.right_cofactor.d_hi < 0);
    if left_a_norm_pos == right_a_norm_pos
        && left_b_norm_pos == right_b_norm_pos
        && matches!(
            (left_orient, right_orient),
            (FoldOrientation::Birth, FoldOrientation::Birth)
                | (FoldOrientation::Annihilation, FoldOrientation::Annihilation)
        )
    {
        Ok(left_orient)
    } else {
        Err(WallCertReject::MarginFailed)
    }
}

/// True iff all 8 limbs of `a` are zero.
const fn u512_is_zero(a: U512) -> bool {
    a[0] == 0
        && a[1] == 0
        && a[2] == 0
        && a[3] == 0
        && a[4] == 0
        && a[5] == 0
        && a[6] == 0
        && a[7] == 0
}

/// Bit length (`0..=512`) of a `U512`.
const fn u512_bit_len(a: U512) -> u32 {
    let mut i = 8_usize;
    while i > 0 {
        i -= 1;
        if a[i] != 0 {
            return (i as u32) * 64 + (64 - a[i].leading_zeros());
        }
    }
    0
}

/// Trailing zero count (`0..=512`) of a `U512`.
const fn u512_trailing_zeros(a: U512) -> u32 {
    let mut i = 0_usize;
    while i < 8 {
        if a[i] != 0 {
            return (i as u32) * 64 + a[i].trailing_zeros();
        }
        i += 1;
    }
    512
}

/// Logical right shift `a >> shift` on `U512`.
const fn u512_shr(a: U512, shift: u32) -> U512 {
    if shift >= 512 {
        return [0; 8];
    }
    let word_shift = (shift >> 6) as usize;
    let bit_shift = shift & 63;
    let mut out = [0_u64; 8];
    let mut i = 0_usize;
    while i + word_shift < 8 {
        let lo = a[i + word_shift] >> bit_shift;
        let hi = if bit_shift != 0 && i + word_shift + 1 < 8 {
            a[i + word_shift + 1] << (64 - bit_shift)
        } else {
            0
        };
        out[i] = lo | hi;
        i += 1;
    }
    out
}

/// Logical left shift `a << shift` on `U512`.
const fn u512_shl(a: U512, shift: u32) -> U512 {
    if shift >= 512 {
        return [0; 8];
    }
    let word_shift = (shift >> 6) as usize;
    let bit_shift = shift & 63;
    let mut out = [0_u64; 8];
    let mut i = 0_usize;
    while i + word_shift < 8 {
        let v = a[i];
        out[i + word_shift] |= v << bit_shift;
        if bit_shift != 0 && i + word_shift + 1 < 8 {
            out[i + word_shift + 1] |= v >> (64 - bit_shift);
        }
        i += 1;
    }
    out
}

/// Exact division-free binary Stein GCD on `U512`.
const fn u512_gcd(mut a: U512, mut b: U512) -> U512 {
    if u512_is_zero(a) {
        return b;
    }
    if u512_is_zero(b) {
        return a;
    }
    let tz_a = u512_trailing_zeros(a);
    let tz_b = u512_trailing_zeros(b);
    let common_tz = if tz_a < tz_b { tz_a } else { tz_b };
    a = u512_shr(a, tz_a);
    while !u512_is_zero(b) {
        b = u512_shr(b, u512_trailing_zeros(b));
        if u512_lt(b, a) {
            (a, b) = (b, a);
        }
        b = match u512_sub(b, a) {
            Some(v) => v,
            None => [0; 8],
        };
    }
    u512_shl(a, common_tz)
}

/// Exact division-free binary restoring quotient `num / den` on `U512` (for `0 < den <= num < 2^511`).
const fn u512_div_exact(num: U512, den: U512) -> U512 {
    let n_bits = u512_bit_len(num);
    if n_bits == 0 || u512_is_zero(den) {
        return [0; 8];
    }
    let mut rem = [0_u64; 8];
    let mut q = [0_u64; 8];
    let mut bit = n_bits;
    while bit > 0 {
        bit -= 1;
        rem = u512_shl(rem, 1);
        let limb = (bit >> 6) as usize;
        let off = bit & 63;
        rem[0] |= (num[limb] >> off) & 1;
        if u512_le(den, rem) {
            rem = match u512_sub(rem, den) {
                Some(v) => v,
                None => [0; 8],
            };
            q[limb] |= 1_u64 << off;
        }
    }
    q
}

/// Exact signed dot product `a * sa + b * sb` accumulated in 512-bit magnitude (`<= 321` bits,
/// never overflows intermediate cancellations or products of `SignedI256 * i64`).
const fn signed_i512_dot2(a: SignedI256, sa: i64, b: SignedI256, sb: i64) -> Option<(bool, U512)> {
    let a_zero = sa == 0 || u256_is_zero(a.magnitude());
    let b_zero = sb == 0 || u256_is_zero(b.magnitude());
    let a_neg = !a_zero && (a.is_negative() ^ (sa < 0));
    let b_neg = !b_zero && (b.is_negative() ^ (sb < 0));
    let a_mag: U512 = if a_zero {
        [0; 8]
    } else {
        match u512_mul_u64(u512_from_u256(a.magnitude()), sa.unsigned_abs()) {
            Some(v) => v,
            None => return None,
        }
    };
    let b_mag: U512 = if b_zero {
        [0; 8]
    } else {
        match u512_mul_u64(u512_from_u256(b.magnitude()), sb.unsigned_abs()) {
            Some(v) => v,
            None => return None,
        }
    };
    let (sum_neg, sum_mag): (bool, U512) = if a_neg == b_neg {
        match u512_add(a_mag, b_mag) {
            Some(m) => (a_neg, m),
            None => return None,
        }
    } else if u512_le(b_mag, a_mag) {
        match u512_sub(a_mag, b_mag) {
            Some(m) => (a_neg, m),
            None => return None,
        }
    } else {
        match u512_sub(b_mag, a_mag) {
            Some(m) => (b_neg, m),
            None => return None,
        }
    };
    Some((sum_neg && !u512_is_zero(sum_mag), sum_mag))
}

/// Exact `2 x 2` affine generator frame `entries / common_den` over [`SignedI256`] / `U256`,
/// composable across arbitrary multi-slab chains in [`verify_affine_corridor_step`](super::super::verify_affine_corridor_step).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineCorridorFrame {
    /// Exact `2 x 2` generator matrix numerators in [`SignedI256`].
    pub entries: [[SignedI256; 2]; 2],
    /// Positive common denominator in `U256` (`common_den > 0`).
    pub common_den: U256,
}

impl AffineCorridorFrame {
    /// Construct an initial [`AffineCorridorFrame`] from `i64` entries and a positive `u64` denominator.
    pub const fn from_i64(entries: [[i64; 2]; 2], den: u64) -> Result<Self, WallCertReject> {
        if den == 0 {
            return Err(WallCertReject::Domain);
        }
        Ok(Self {
            entries: [
                [
                    SignedI256::from_i64(entries[0][0]),
                    SignedI256::from_i64(entries[0][1]),
                ],
                [
                    SignedI256::from_i64(entries[1][0]),
                    SignedI256::from_i64(entries[1][1]),
                ],
            ],
            common_den: [den, 0, 0, 0],
        })
    }
}

/// Input contract for [`verify_affine_corridor_step`](super::super::verify_affine_corridor_step).
///
/// Propagates an exact `2 x 2` affine entrance-generator frame `M_k = frame.entries / frame.common_den`
/// through a slab exit Jacobian/shear matrix `S_k = step / step_den`, cancels the common GCD across
/// all 4 product numerators and the product denominator in `U512`, and certifies that the propagated
/// exit zonotope half-widths `(|next[r][0]| + |next[r][1]|) / next_den` stay within
/// `cap_num[r] / cap_den` (preventing naive axis-aligned reboxing Fibonacci blowup).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineCorridorStepParams {
    /// Current `2 x 2` affine generator frame `M_k` (composable output from any prior step).
    pub frame: AffineCorridorFrame,
    /// Slab exit `2 x 2` affine transfer matrix numerators `S_k = step / step_den`.
    pub step: [[i64; 2]; 2],
    /// Positive denominator of `S_k` (`step_den > 0`).
    pub step_den: u64,
    /// Nonnegative coordinatewise exit-frame radius caps `cap_num[r] / cap_den` for row `r in {0, 1}`.
    pub cap_num: [u64; 2],
    /// Positive radius-cap denominator (`cap_den > 0`).
    pub cap_den: u64,
}

/// Verify the exact composable `2 x 2` exit affine-corridor step propagation
/// `M_{k+1} = S_k M_k` and coordinatewise exit zonotope-radius containment
/// `(|M_{k+1}[r,0]| + |M_{k+1}[r,1]|) <= cap[r]` in exact `U512` arithmetic with common-factor
/// GCD reduction before narrowing back to [`SignedI256`] / `U256` (zero hardware division
/// intrinsics; fails closed with [`WallCertReject::Overflow`] only if the reduced exact result
/// itself exceeds 256 bits).
///
/// **Caller premises**: `cap_num / cap_den` bounds ONLY the propagated **exit** affine generator
/// frame `M_{k+1}` at `z = z_1`. Concluding full slab tube containment over `[z_0, z_1]`
/// additionally requires a separate enclosure of the affine center and generator motion at every
/// intermediate slab height `z in [z_0, z_1]`, together with the slab flow's nonlinear remainder
/// and `B_z > 0` across the widened tube.
pub const fn verify_affine_corridor_step(
    p: AffineCorridorStepParams,
) -> Result<AffineCorridorFrame, WallCertReject> {
    if u256_is_zero(p.frame.common_den) || p.step_den == 0 || p.cap_den == 0 {
        return Err(WallCertReject::Domain);
    }
    let Some(den_512) = u512_mul_u64(u512_from_u256(p.frame.common_den), p.step_den) else {
        return Err(WallCertReject::Overflow);
    };
    let mut neg_512 = [[false; 2]; 2];
    let mut mag_512 = [[[0_u64; 8]; 2]; 2];
    let mut g = den_512;
    let mut r = 0_usize;
    while r < 2 {
        let mut c = 0_usize;
        while c < 2 {
            let Some((neg, mag)) = signed_i512_dot2(
                p.frame.entries[0][c],
                p.step[r][0],
                p.frame.entries[1][c],
                p.step[r][1],
            ) else {
                return Err(WallCertReject::Overflow);
            };
            neg_512[r][c] = neg;
            mag_512[r][c] = mag;
            g = u512_gcd(g, mag);
            c += 1;
        }
        r += 1;
    }

    let red_den_512 = u512_div_exact(den_512, g);
    if red_den_512[4] != 0 || red_den_512[5] != 0 || red_den_512[6] != 0 || red_den_512[7] != 0 {
        return Err(WallCertReject::Overflow);
    }
    let common_den: U256 = [
        red_den_512[0],
        red_den_512[1],
        red_den_512[2],
        red_den_512[3],
    ];

    let zero = SignedI256::new(false, [0; 4]);
    let mut entries = [[zero; 2]; 2];
    let mut r2 = 0_usize;
    while r2 < 2 {
        let mut c2 = 0_usize;
        while c2 < 2 {
            let red_m = u512_div_exact(mag_512[r2][c2], g);
            if red_m[4] != 0 || red_m[5] != 0 || red_m[6] != 0 || red_m[7] != 0 {
                return Err(WallCertReject::Overflow);
            }
            entries[r2][c2] =
                SignedI256::new(neg_512[r2][c2], [red_m[0], red_m[1], red_m[2], red_m[3]]);
            c2 += 1;
        }
        r2 += 1;
    }

    let mut row = 0_usize;
    while row < 2 {
        let a0 = u512_from_u256(entries[row][0].magnitude());
        let a1 = u512_from_u256(entries[row][1].magnitude());
        let Some(row_l1) = u512_add(a0, a1) else {
            return Err(WallCertReject::Overflow);
        };
        let Some(lhs) = u512_mul_u64(row_l1, p.cap_den) else {
            return Err(WallCertReject::Overflow);
        };
        let Some(rhs) = u512_mul_u64(u512_from_u256(common_den), p.cap_num[row]) else {
            return Err(WallCertReject::Overflow);
        };
        if u512_lt(rhs, lhs) {
            return Err(WallCertReject::MarginFailed);
        }
        row += 1;
    }

    Ok(AffineCorridorFrame {
        entries,
        common_den,
    })
}

/// Input contract for [`verify_winding_exclusion`](super::super::verify_winding_exclusion).
///
/// On a toroidal slab with physical `y`-period `period_y` and `z`-period `period_z` (in any common
/// length unit), a closed magnetic field line of winding `(winding_p, winding_q)` advances
/// `winding_p * period_y` in `y` over `winding_q * period_z` in `z`, so its average physical slope
/// equals `(|winding_p| * period_y) / (winding_q * period_z)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WindingExclusionParams {
    /// Signed numerator of initial closed-line winding ratio `p / q`.
    pub winding_p: i64,
    /// Positive denominator of initial closed-line winding ratio (`winding_q > 0`).
    pub winding_q: u64,
    /// Positive physical `y`-period scale (`period_y > 0`, same length unit as `period_z`).
    pub period_y: u64,
    /// Positive physical `z`-period scale (`period_z > 0`, same length unit as `period_y`).
    pub period_z: u64,
    /// Nonnegative terminal pointwise physical slope-cap numerator (`|dy / dz| <= slope_cap_num / slope_cap_den`).
    pub slope_cap_num: u64,
    /// Positive terminal pointwise physical slope-cap denominator (`slope_cap_den > 0`).
    pub slope_cap_den: u64,
}

/// Verify the registration-independent winding-number exclusion
/// `slope_cap_num / slope_cap_den < (|winding_p| * period_y) / (winding_q * period_z)` in exact
/// `U512` (zero divisions, never overflows), reproducing the `[0, 1] x T^2` resistive
/// winding-`(11, 8)` loss witness (`period_y = period_z = 1`).
///
/// **Caller premises**: Concluding a topology/connectivity change additionally requires
/// independently certifying that a closed field line of winding `(p, q)` existed at `t_0` on the
/// torus with periods `(period_y, period_z)`, that `B_z > 0` and physical
/// `|B_y / B_z| <= slope_cap_num / slope_cap_den` hold everywhere on the slab at `t_1`, and that
/// the conducting walls are impermeable (`B_n = 0`).
pub const fn verify_winding_exclusion(p: WindingExclusionParams) -> Result<(), WallCertReject> {
    if p.winding_q == 0 || p.period_y == 0 || p.period_z == 0 || p.slope_cap_den == 0 {
        return Err(WallCertReject::Domain);
    }
    let lhs_a = (p.slope_cap_num as u128) * (p.winding_q as u128);
    let Some(lhs) = u512_mul_u64(u512_from_u128(lhs_a), p.period_z) else {
        return Err(WallCertReject::Overflow);
    };
    let rhs_a = (p.winding_p.unsigned_abs() as u128) * (p.period_y as u128);
    let Some(rhs) = u512_mul_u64(u512_from_u128(rhs_a), p.slope_cap_den) else {
        return Err(WallCertReject::Overflow);
    };
    if u512_lt(lhs, rhs) {
        Ok(())
    } else {
        Err(WallCertReject::MarginFailed)
    }
}
