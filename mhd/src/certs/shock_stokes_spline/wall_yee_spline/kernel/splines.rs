//! Zero-ghost cubic and quartic `C^1` conducting-wall cardinal solenoidal spline kernels.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::{MAX_SPLINE_EVAL_DEN, WallCertReject};
use crate::exact_limbs::{u512_add, u512_eq, u512_from_u128};

/// Polynomial order of the zero-ghost conducting-wall cardinal solenoidal spline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SplineOrder {
    /// Cubic nodal (`C^1`) / quadratic flux (`C^0`) spline. Reproduces linear fluxes on interior
    /// cells; 3D reference-cell budgets `(val=45/16, own=27/4, trans=45/4, row=117/4)`.
    CubicC0,
    /// Quartic nodal (`C^2`) / cubic flux (`C^1`) spline with globally continuous Jacobian across
    /// cell faces; 3D reference-cell budgets `(val=81/32, own=27/4, trans=81/8, row=27)`.
    /// **Accuracy caveat**: sets `d_j = 3(f_{j+1} - 2 f_j + f_{j-1})` and does NOT reproduce
    /// continuum linear fluxes (`f'' = 3 != 1` on `x^2/2`, `O(1)` continuum Jacobian error).
    QuarticC1,
}

/// Cell position along a bounded conducting-wall axis (`n >= 2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CellBoundarySide {
    /// Leftmost conducting-wall cell (`cell == 0`, 0-ghost one-sided 3-node / 2-edge stencil).
    LeftWall,
    /// Strictly interior cell (`1 <= cell <= n - 2`, symmetric 4-node / 3-edge stencil).
    Interior,
    /// Rightmost conducting-wall cell (`cell == n - 1`, reflected 0-ghost 3-node / 2-edge stencil).
    RightWall,
}

/// Exact rational 1D spline basis evaluation at `t = t_num / t_den in [0, 1]`.
///
/// Every entry is scaled by `common_den > 0`:
/// - `node_num[0..node_len]` stores `common_den * phi_j(t)` (summing identically to `common_den`),
/// - `edge_num[0..edge_len]` stores `common_den * psi_k(t)` (summing identically to `common_den`),
/// - `dnode_num[0..node_len]` stores exact `common_den * phi'_j(t)`, satisfying
///   `dnode_num[j] == (edge_num[j-1] if j > 0 else 0) - (edge_num[j] if j < edge_len else 0)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SplineBasisEval1D {
    /// Exact common positive denominator (`2 * t_den^deg`).
    pub common_den: i128,
    /// Active nodal basis count (`3` on walls, `4` in interior).
    pub node_len: usize,
    /// Active histopolation edge basis count (`2` on walls, `3` in interior).
    pub edge_len: usize,
    /// Scaled nodal values `common_den * phi_j(t)` (unused trailing slot is `0`).
    pub node_num: [i128; 4],
    /// Scaled nodal derivatives `common_den * phi'_j(t)` (unused trailing slot is `0`).
    pub dnode_num: [i128; 4],
    /// Scaled histopolation edge values `common_den * psi_k(t)` (unused trailing slot is `0`).
    pub edge_num: [i128; 3],
}

/// Evaluate polynomial `sum_{k=0}^{deg} c[k] * (t_num / t_den)^k` scaled by `t_den^deg`.
const fn eval_poly_scaled(coeffs: [i64; 5], deg: usize, t_num: i128, t_den: i128) -> i128 {
    let mut acc = 0_i128;
    let mut p_num = 1_i128;
    let mut k = 0_usize;
    while k <= deg {
        let mut p_den = 1_i128;
        let mut j = k;
        while j < deg {
            p_den *= t_den;
            j += 1;
        }
        acc += (coeffs[k] as i128) * p_num * p_den;
        p_num *= t_num;
        k += 1;
    }
    acc
}

/// Evaluate derivative `sum_{k=1}^{deg} k * c[k] * (t_num / t_den)^(k - 1)` scaled by `t_den^deg`.
const fn eval_dpoly_scaled(coeffs: [i64; 5], deg: usize, t_num: i128, t_den: i128) -> i128 {
    let mut acc = 0_i128;
    let mut p_num = 1_i128;
    let mut k = 1_usize;
    while k <= deg {
        let mut p_den = 1_i128;
        let mut j = k - 1;
        while j < deg {
            p_den *= t_den;
            j += 1;
        }
        acc += (k as i128) * (coeffs[k] as i128) * p_num * p_den;
        p_num *= t_num;
        k += 1;
    }
    acc
}

/// Evaluate the exact 0-ghost conducting-wall or interior 1D cardinal solenoidal spline
/// basis (`CubicC0` or `QuarticC1`) at any rational `t = t_num / t_den in [0, 1]`
/// (`1 <= t_den <= MAX_SPLINE_EVAL_DEN`), matching Lean `cubic_boundary_spline_exact_identities`
/// and `quartic_boundary_and_interior_c1_spline_identities`.
///
/// For `RightWall`, reflects `u = 1 - t` (`u_num = t_den - t_num`), reverses stencil order, and
/// negates the derivative sign so `phi'_j(t) = psi_{j-1}(t) - psi_j(t)` holds verbatim!
pub const fn eval_1d_spline_basis_exact(
    order: SplineOrder,
    side: CellBoundarySide,
    t_num: u64,
    t_den: u64,
) -> Result<SplineBasisEval1D, WallCertReject> {
    if t_den == 0 || t_den > MAX_SPLINE_EVAL_DEN || t_num > t_den {
        return Err(WallCertReject::Domain);
    }
    let deg: usize = match order {
        SplineOrder::CubicC0 => 3,
        SplineOrder::QuarticC1 => 4,
    };
    let is_right = matches!(side, CellBoundarySide::RightWall);
    let u_num = if is_right {
        (t_den - t_num) as i128
    } else {
        t_num as i128
    };
    let d = t_den as i128;
    let mut d_pow = 1_i128;
    let mut p = 0_usize;
    while p < deg {
        d_pow *= d;
        p += 1;
    }
    let common_den = 2 * d_pow;

    // Exact twice-monomial tables from the reference h3a.py (padded to length 5).
    let (node_len, edge_len, node_tab, edge_tab): (usize, usize, [[i64; 5]; 4], [[i64; 5]; 3]) =
        match (order, side) {
            (SplineOrder::CubicC0, CellBoundarySide::Interior) => (
                4,
                3,
                [
                    [0, -1, 2, -1, 0],
                    [2, 0, -5, 3, 0],
                    [0, 1, 4, -3, 0],
                    [0, 0, -1, 1, 0],
                ],
                [[1, -4, 3, 0, 0], [1, 6, -6, 0, 0], [0, -2, 3, 0, 0]],
            ),
            (SplineOrder::CubicC0, CellBoundarySide::LeftWall | CellBoundarySide::RightWall) => (
                3,
                2,
                [
                    [2, -2, -1, 1, 0],
                    [0, 2, 2, -2, 0],
                    [0, 0, -1, 1, 0],
                    [0, 0, 0, 0, 0],
                ],
                [[2, 2, -3, 0, 0], [0, -2, 3, 0, 0], [0, 0, 0, 0, 0]],
            ),
            (SplineOrder::QuarticC1, CellBoundarySide::Interior) => (
                4,
                3,
                [
                    [0, -1, 3, -3, 1],
                    [2, 0, -6, 5, -1],
                    [0, 1, 3, -1, -1],
                    [0, 0, 0, -1, 1],
                ],
                [[1, -6, 9, -4, 0], [1, 6, -6, 0, 0], [0, 0, -3, 4, 0]],
            ),
            (SplineOrder::QuarticC1, CellBoundarySide::LeftWall | CellBoundarySide::RightWall) => (
                3,
                2,
                [
                    [2, -2, 0, -1, 1],
                    [0, 2, 0, 2, -2],
                    [0, 0, 0, -1, 1],
                    [0, 0, 0, 0, 0],
                ],
                [[2, 0, 3, -4, 0], [0, 0, -3, 4, 0], [0, 0, 0, 0, 0]],
            ),
        };

    let mut node_num = [0_i128; 4];
    let mut dnode_num = [0_i128; 4];
    let mut edge_num = [0_i128; 3];

    let mut j = 0_usize;
    while j < node_len {
        let val = eval_poly_scaled(node_tab[j], deg, u_num, d);
        let dval = eval_dpoly_scaled(node_tab[j], deg, u_num, d);
        if is_right {
            let dst = node_len - 1 - j;
            node_num[dst] = val;
            dnode_num[dst] = -dval;
        } else {
            node_num[j] = val;
            dnode_num[j] = dval;
        }
        j += 1;
    }
    let mut k = 0_usize;
    while k < edge_len {
        let eval_e = eval_poly_scaled(edge_tab[k], deg, u_num, d);
        if is_right {
            edge_num[edge_len - 1 - k] = eval_e;
        } else {
            edge_num[k] = eval_e;
        }
        k += 1;
    }

    Ok(SplineBasisEval1D {
        common_den,
        node_len,
        edge_len,
        node_num,
        dnode_num,
        edge_num,
    })
}

/// Conducting-wall face-zero mask for a single cell in [`verify_wall_cell_div_free`](super::super::verify_wall_cell_div_free).
///
/// Each flag `[minus, plus]` marks whether the corresponding cell face lies on a physical
/// conducting wall (requiring its normal magnetic face flux to be identically zero).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CellWallMask {
    /// `[x_minus_is_wall, x_plus_is_wall]`.
    pub x_wall: [bool; 2],
    /// `[y_minus_is_wall, y_plus_is_wall]`.
    pub y_wall: [bool; 2],
    /// `[z_minus_is_wall, z_plus_is_wall]`.
    pub z_wall: [bool; 2],
}

/// Verify exact cellwise discrete solenoidality `(fx_p - fx_m) + (fy_p - fy_m) + (fz_p - fz_m) == 0`
/// AND exact conducting-wall normal-flux zeroing on every face flagged in `mask`.
///
/// **Flux units**: Differences assume face-integrated fluxes `(hy * hz * B_x, hx * hz * B_y,
/// hx * hy * B_z)` (or physical face means on an isotropic cell).
pub const fn verify_wall_cell_div_free(
    fx: [i128; 2],
    fy: [i128; 2],
    fz: [i128; 2],
    mask: CellWallMask,
) -> Result<(), WallCertReject> {
    if (mask.x_wall[0] && fx[0] != 0)
        || (mask.x_wall[1] && fx[1] != 0)
        || (mask.y_wall[0] && fy[0] != 0)
        || (mask.y_wall[1] && fy[1] != 0)
        || (mask.z_wall[0] && fz[0] != 0)
        || (mask.z_wall[1] && fz[1] != 0)
    {
        return Err(WallCertReject::DivergenceFailed);
    }
    // Bias every i128 by +2^127 (bijectively mapping [-2^127, 2^127 - 1] -> [0, 2^128 - 1]) so
    // exact integer equality fx[1] + fy[1] + fz[1] == fx[0] + fy[0] + fz[0] is evaluated in U512
    // without order-dependent i128 intermediate overflow.
    let sign_bit = 1_u128 << 127;
    let xp = u512_from_u128((fx[1] as u128) ^ sign_bit);
    let yp = u512_from_u128((fy[1] as u128) ^ sign_bit);
    let zp = u512_from_u128((fz[1] as u128) ^ sign_bit);
    let xm = u512_from_u128((fx[0] as u128) ^ sign_bit);
    let ym = u512_from_u128((fy[0] as u128) ^ sign_bit);
    let zm = u512_from_u128((fz[0] as u128) ^ sign_bit);
    let Some(p_xy) = u512_add(xp, yp) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(p_sum) = u512_add(p_xy, zp) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(m_xy) = u512_add(xm, ym) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(m_sum) = u512_add(m_xy, zm) else {
        return Err(WallCertReject::Overflow);
    };
    if u512_eq(p_sum, m_sum) {
        Ok(())
    } else {
        Err(WallCertReject::DivergenceFailed)
    }
}

/// Polynomial-reproducing zero-ghost `C^2`-potential (`C^1`-flux) conducting-wall solenoidal
/// spline family on a **uniformly spaced** axis.
///
/// Unlike the [`SplineOrder::QuarticC1`], every variant here reproduces continuum linear
/// (or quadratic) magnetic fluxes identically across both wall and interior cells on any axis
/// with uniform cell width `h_d > 0` (differentiating with respect to the unit reference cell
/// coordinate `t in [0, 1]`), while preserving exact de Rham incidence `phi'_j = psi_{j-1} - psi_j`
/// and conducting-wall normal-flux zeroing. All quoted 3D Jacobian-row ceilings are unit-reference
/// cell bounds (`h_x = h_y = h_z = 1`; physical derivatives scale by `1 / h_d`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReproducingSplineOrder {
    /// Narrow Quintic (`q = 2` linear-flux exact on uniform axes, degree `5`, multiplier
    /// `2`, width `3` wall / `4` interior, minimum `2` cells/axis). Unit-reference 3D pointwise
    /// Jacobian-row ceiling `U = 652697/40960 ~ 15.935` (unit-reference product budget `16 + 8 sqrt(10) ~ 41.30`).
    QuinticNarrowC1,
    /// Zero-Extrapolation-Penalty Balanced Wall Quintic (`q = 2` linear-flux exact on
    /// uniform axes, degree `5`, multiplier `4`, width `4` wall / `4` interior, minimum `3` cells/axis).
    /// Attains the pure-interior unit-reference floor across all wall/edge/corner cells
    /// (`U ~ 14.177`, unit-reference product budget `32.85`, zero wall extrapolation penalty).
    QuinticBalancedWallC1,
    /// Symmetric Quartic (`q = 3` quadratic-flux exact on uniform axes, degree `4`,
    /// multiplier `12`, width `4` wall / `5` first ring / `6` interior / `4` central-of-3,
    /// minimum `3` cells/axis). Unit-reference 3D pointwise Jacobian-row ceiling
    /// `U = 14408965/221184 ~ 65.145`.
    QuarticQuadraticC1,
    /// Six-Node Quintic Wall closure (`q = 3` quadratic-flux exact on uniform axes,
    /// degree `5` width-6 wall with multiplier `48` paired with Symmetric Quartic first ring and
    /// interior, minimum `5` cells/axis). Drops unit-reference product row by `62.9%` (`51.67` vs
    /// `139.32`, within `1.53%` of the LP wall-moment floor `43975/864`) and unit-reference
    /// pointwise row ceiling to `1059341/32768 ~ 32.329`.
    SixNodeQuinticWallC1,
}

/// Cell stencil class along a bounded conducting-wall axis for [`ReproducingSplineOrder`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReproducingCellClass {
    /// Leftmost conducting-wall cell (`cell == 0`).
    LeftWall,
    /// First interior ring adjacent to the left wall (`cell == 1`, `axis_cells >= 4`, `q = 3` only).
    LeftFirstRing,
    /// Symmetric interior cell (`1 <= cell <= n - 2` for `q = 2`; `2 <= cell <= n - 3` for `q = 3`).
    Interior,
    /// Middle cell of a minimal 3-cell `q = 3` axis (`axis_cells == 3`, `cell == 1`, `QuarticQuadraticC1` only).
    CentralOfThree,
    /// First interior ring adjacent to the right wall (`cell == n - 2`, `axis_cells >= 4`, `q = 3` only).
    RightFirstRing,
    /// Rightmost conducting-wall cell (`cell == n - 1`).
    RightWall,
}

/// Exact rational 1D reproducing `C^1`-flux spline evaluation at unit-reference coordinate
/// `t = t_num / t_den in [0, 1]` on a **uniformly spaced** axis (cell width `h_d > 0`).
///
/// Every entry is scaled by `common_den = mult * t_den^deg > 0`, and all derivatives are taken
/// with respect to the reference coordinate `t` (physical derivatives scale by `1 / h_d` and
/// `1 / h_d^2`, requiring uniform cell spacing `h_d` along the axis for physical `C^2` potential
/// and `C^1` flux seam continuity and physical polynomial reproduction):
/// - `node_num[0..node_len]` stores `common_den * phi_j(t)` (sum `== common_den`),
/// - `dnode_num[0..node_len]` stores `common_den * (d/dt) phi_j(t)` (`== psi_{j-1} - psi_j`),
/// - `d2node_num[0..node_len]` stores `common_den * (d^2/dt^2) phi_j(t)` (reference `C^2` seam matching),
/// - `edge_num[0..edge_len]` stores `common_den * psi_k(t)` (sum `== common_den`),
/// - `dedge_num[0..edge_len]` stores `common_den * (d/dt) psi_k(t)` (reference `C^1` flux seam matching).
///
/// **Global degree-of-freedom attachment**: For an axis with `axis_cells` cells (global nodes
/// `0..=axis_cells`, global edges `0..axis_cells`) and `start = stencil_first_global_node(order, axis_cells, cell_index)`:
/// - local node slot `j in 0..node_len` attaches to global node `start + j` in increasing axis order;
/// - local edge slot `k in 0..edge_len` attaches to global edge `start + k` connecting global nodes
///   `start + k` and `start + k + 1` in increasing axis order.
///
/// Explicitly, `start` equals:
/// - `0` for `LeftWall`, `LeftFirstRing`, and `CentralOfThree`;
/// - `cell_index - 1` for `Interior` on `q = 2` (`QuinticNarrowC1`, `QuinticBalancedWallC1`);
/// - `cell_index - 2` for `Interior` on `q = 3` (`QuarticQuadraticC1`, `SixNodeQuinticWallC1`);
/// - `axis_cells - 4` for `RightFirstRing`;
/// - `axis_cells + 1 - node_len` for `RightWall` (`axis_cells - 2` for `QuinticNarrowC1`,
///   `axis_cells - 3` for `QuinticBalancedWallC1` and `QuarticQuadraticC1`, `axis_cells - 5` for
///   `SixNodeQuinticWallC1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReproducingSplineEval1D {
    /// Exact common positive denominator `mult * t_den^deg`.
    pub common_den: i128,
    /// Active nodal basis count (`3..=6`).
    pub node_len: usize,
    /// Active histopolation edge basis count (`node_len - 1`, `2..=5`).
    pub edge_len: usize,
    /// Scaled nodal values `common_den * phi_j(t)` (unused trailing slots are `0`).
    pub node_num: [i128; 6],
    /// Scaled nodal first derivatives `common_den * phi'_j(t)`.
    pub dnode_num: [i128; 6],
    /// Scaled nodal second derivatives `common_den * phi''_j(t)`.
    pub d2node_num: [i128; 6],
    /// Scaled histopolation edge values `common_den * psi_k(t)`.
    pub edge_num: [i128; 5],
    /// Scaled histopolation edge derivatives `common_den * psi'_k(t)`.
    pub dedge_num: [i128; 5],
}

/// Classify `cell_index` along a bounded conducting-wall axis of `axis_cells` cells for `order`.
///
/// Fails closed with [`WallCertReject::Domain`] when `axis_cells` is below the order's minimum
/// (`2` for `QuinticNarrowC1`, `3` for `QuinticBalancedWallC1` and `QuarticQuadraticC1`, `5` for
/// `SixNodeQuinticWallC1`) or `cell_index >= axis_cells`.
pub const fn classify_axis_cell(
    order: ReproducingSplineOrder,
    axis_cells: usize,
    cell_index: usize,
) -> Result<ReproducingCellClass, WallCertReject> {
    let min_cells: usize = match order {
        ReproducingSplineOrder::QuinticNarrowC1 => 2,
        ReproducingSplineOrder::QuinticBalancedWallC1
        | ReproducingSplineOrder::QuarticQuadraticC1 => 3,
        ReproducingSplineOrder::SixNodeQuinticWallC1 => 5,
    };
    if axis_cells < min_cells || cell_index >= axis_cells {
        return Err(WallCertReject::Domain);
    }
    if cell_index == 0 {
        return Ok(ReproducingCellClass::LeftWall);
    }
    if cell_index + 1 == axis_cells {
        return Ok(ReproducingCellClass::RightWall);
    }
    match order {
        ReproducingSplineOrder::QuinticNarrowC1 | ReproducingSplineOrder::QuinticBalancedWallC1 => {
            Ok(ReproducingCellClass::Interior)
        }
        ReproducingSplineOrder::QuarticQuadraticC1 => {
            if axis_cells == 3 {
                Ok(ReproducingCellClass::CentralOfThree)
            } else if cell_index == 1 {
                Ok(ReproducingCellClass::LeftFirstRing)
            } else if cell_index + 2 == axis_cells {
                Ok(ReproducingCellClass::RightFirstRing)
            } else {
                Ok(ReproducingCellClass::Interior)
            }
        }
        ReproducingSplineOrder::SixNodeQuinticWallC1 => {
            if cell_index == 1 {
                Ok(ReproducingCellClass::LeftFirstRing)
            } else if cell_index + 2 == axis_cells {
                Ok(ReproducingCellClass::RightFirstRing)
            } else {
                Ok(ReproducingCellClass::Interior)
            }
        }
    }
}

/// Return the first global node index (`start`) for the stencil of `cell_index` on an axis of
/// `axis_cells` cells (global nodes `0..=axis_cells`, global edges `0..axis_cells`).
///
/// Local node slot `j in 0..node_len` attaches to global node `start + j`, and local edge slot
/// `k in 0..edge_len` attaches to global edge `start + k` (connecting global nodes `start + k`
/// and `start + k + 1` in increasing axis order). Fails closed with [`WallCertReject::Domain`]
/// under the same axis-size and index checks as [`classify_axis_cell`].
pub const fn stencil_first_global_node(
    order: ReproducingSplineOrder,
    axis_cells: usize,
    cell_index: usize,
) -> Result<usize, WallCertReject> {
    let class = match classify_axis_cell(order, axis_cells, cell_index) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let start = match (order, class) {
        (
            _,
            ReproducingCellClass::LeftWall
            | ReproducingCellClass::LeftFirstRing
            | ReproducingCellClass::CentralOfThree,
        ) => 0,
        (
            ReproducingSplineOrder::QuinticNarrowC1 | ReproducingSplineOrder::QuinticBalancedWallC1,
            ReproducingCellClass::Interior,
        ) => cell_index - 1,
        (
            ReproducingSplineOrder::QuarticQuadraticC1
            | ReproducingSplineOrder::SixNodeQuinticWallC1,
            ReproducingCellClass::Interior,
        ) => cell_index - 2,
        (_, ReproducingCellClass::RightFirstRing) => axis_cells - 4,
        (ReproducingSplineOrder::QuinticNarrowC1, ReproducingCellClass::RightWall) => {
            axis_cells - 2
        }
        (
            ReproducingSplineOrder::QuinticBalancedWallC1
            | ReproducingSplineOrder::QuarticQuadraticC1,
            ReproducingCellClass::RightWall,
        ) => axis_cells - 3,
        (ReproducingSplineOrder::SixNodeQuinticWallC1, ReproducingCellClass::RightWall) => {
            axis_cells - 5
        }
    };
    Ok(start)
}

/// Evaluate polynomial `sum_{k=0}^{deg} c[k] * (t_num / t_den)^k` scaled by `t_den^deg` (`deg <= 5`).
const fn eval_poly6_scaled(coeffs: [i64; 6], deg: usize, t_num: i128, t_den: i128) -> i128 {
    let mut acc = 0_i128;
    let mut p_num = 1_i128;
    let mut k = 0_usize;
    while k <= deg {
        let mut p_den = 1_i128;
        let mut j = k;
        while j < deg {
            p_den *= t_den;
            j += 1;
        }
        acc += (coeffs[k] as i128) * p_num * p_den;
        p_num *= t_num;
        k += 1;
    }
    acc
}

/// Evaluate first derivative `sum_{k=1}^{deg} k * c[k] * (t_num / t_den)^(k-1)` scaled by `t_den^deg`.
const fn eval_dpoly6_scaled(coeffs: [i64; 6], deg: usize, t_num: i128, t_den: i128) -> i128 {
    let mut acc = 0_i128;
    let mut p_num = 1_i128;
    let mut k = 1_usize;
    while k <= deg {
        let mut p_den = 1_i128;
        let mut j = k - 1;
        while j < deg {
            p_den *= t_den;
            j += 1;
        }
        acc += (k as i128) * (coeffs[k] as i128) * p_num * p_den;
        p_num *= t_num;
        k += 1;
    }
    acc
}

/// Evaluate second derivative `sum_{k=2}^{deg} k*(k-1)*c[k]*(t_num/t_den)^(k-2)` scaled by `t_den^deg`.
const fn eval_d2poly6_scaled(coeffs: [i64; 6], deg: usize, t_num: i128, t_den: i128) -> i128 {
    let mut acc = 0_i128;
    let mut p_num = 1_i128;
    let mut k = 2_usize;
    while k <= deg {
        let mut p_den = 1_i128;
        let mut j = k - 2;
        while j < deg {
            p_den *= t_den;
            j += 1;
        }
        let kk = (k * (k - 1)) as i128;
        acc += kk * (coeffs[k] as i128) * p_num * p_den;
        p_num *= t_num;
        k += 1;
    }
    acc
}

/// Evaluate exact rational 1D polynomial-reproducing `C^1`-flux conducting-wall spline basis
/// (`QuinticNarrowC1`, `QuinticBalancedWallC1`, `QuarticQuadraticC1`, or `SixNodeQuinticWallC1`)
/// at unit-reference coordinate `t = t_num / t_den in [0, 1]` (`1 <= t_den <= MAX_SPLINE_EVAL_DEN`).
///
/// **Uniform-spacing premise**: All returned derivatives (`dnode_num`, `d2node_num`, `dedge_num`)
/// are derivatives with respect to the unit reference coordinate `t in [0, 1]`. Physical `C^2`
/// potential / `C^1` flux seam continuity and physical polynomial reproduction (`q = 2` or `q = 3`)
/// hold on axes with uniform cell spacing `h_d > 0` (physical first/second derivatives divide by
/// `h_d` / `h_d^2`); non-uniform cell widths introduce a `1 / h_d` derivative jump across seams.
/// Fails closed with [`WallCertReject::Domain`] for invalid `t_num / t_den` or inapplicable
/// `(order, class)` pairs (such as `LeftFirstRing` on a `q = 2` quintic family or `CentralOfThree`
/// on `SixNodeQuinticWallC1`). For `RightWall` and `RightFirstRing`, reflects `u = 1 - t`,
/// reverses stencil order, and flips odd `t`-derivative signs (`dnode_num`, `dedge_num`) so exact
/// reference de Rham incidence `(d/dt) phi_j(t) = psi_{j-1}(t) - psi_j(t)` and seam matching hold.
pub const fn eval_1d_reproducing_c1_spline_exact(
    order: ReproducingSplineOrder,
    class: ReproducingCellClass,
    t_num: u64,
    t_den: u64,
) -> Result<ReproducingSplineEval1D, WallCertReject> {
    if t_den == 0 || t_den > MAX_SPLINE_EVAL_DEN || t_num > t_den {
        return Err(WallCertReject::Domain);
    }
    let is_right = matches!(
        class,
        ReproducingCellClass::RightWall | ReproducingCellClass::RightFirstRing
    );
    let u_num = if is_right {
        (t_den - t_num) as i128
    } else {
        t_num as i128
    };
    let d = t_den as i128;

    let z6 = [0_i64; 6];
    struct ReproducingSplineSpec {
        deg: usize,
        mult: i128,
        node_len: usize,
        edge_len: usize,
        node_tab: [[i64; 6]; 6],
        edge_tab: [[i64; 6]; 5],
    }
    let spec = match (order, class) {
        (
            ReproducingSplineOrder::QuinticNarrowC1,
            ReproducingCellClass::LeftWall | ReproducingCellClass::RightWall,
        ) => ReproducingSplineSpec {
            deg: 5,
            mult: 2,
            node_len: 3,
            edge_len: 2,
            node_tab: [
                [2, -3, 1, 0, 0, 0],
                [0, 4, -2, 0, 0, 0],
                [0, -1, 1, 0, 0, 0],
                z6,
                z6,
                z6,
            ],
            edge_tab: [[3, -2, 0, 0, 0, 0], [-1, 2, 0, 0, 0, 0], z6, z6, z6],
        },
        (ReproducingSplineOrder::QuinticNarrowC1, ReproducingCellClass::Interior) => {
            ReproducingSplineSpec {
                deg: 5,
                mult: 2,
                node_len: 4,
                edge_len: 3,
                node_tab: [
                    [0, -1, 1, 3, -5, 2],
                    [2, 0, -2, -9, 15, -6],
                    [0, 1, 1, 9, -15, 6],
                    [0, 0, 0, -3, 5, -2],
                    z6,
                    z6,
                ],
                edge_tab: [
                    [1, -2, -9, 20, -10, 0],
                    [1, 2, 18, -40, 20, 0],
                    [0, 0, -9, 20, -10, 0],
                    z6,
                    z6,
                ],
            }
        }
        (
            ReproducingSplineOrder::QuinticBalancedWallC1,
            ReproducingCellClass::LeftWall | ReproducingCellClass::RightWall,
        ) => ReproducingSplineSpec {
            deg: 5,
            mult: 4,
            node_len: 4,
            edge_len: 3,
            node_tab: [
                [4, -5, 2, -6, 8, -3],
                [0, 5, -4, 18, -24, 9],
                [0, 1, 2, -18, 24, -9],
                [0, -1, 0, 6, -8, 3],
                z6,
                z6,
            ],
            edge_tab: [
                [5, -4, 18, -32, 15, 0],
                [0, 4, -36, 64, -30, 0],
                [-1, 0, 18, -32, 15, 0],
                z6,
                z6,
            ],
        },
        (ReproducingSplineOrder::QuinticBalancedWallC1, ReproducingCellClass::Interior) => {
            ReproducingSplineSpec {
                deg: 5,
                mult: 4,
                node_len: 4,
                edge_len: 3,
                node_tab: [
                    [0, -2, 2, 6, -10, 4],
                    [4, 0, -4, -18, 30, -12],
                    [0, 2, 2, 18, -30, 12],
                    [0, 0, 0, -6, 10, -4],
                    z6,
                    z6,
                ],
                edge_tab: [
                    [2, -4, -18, 40, -20, 0],
                    [2, 4, 36, -80, 40, 0],
                    [0, 0, -18, 40, -20, 0],
                    z6,
                    z6,
                ],
            }
        }
        (
            ReproducingSplineOrder::QuarticQuadraticC1,
            ReproducingCellClass::LeftWall | ReproducingCellClass::RightWall,
        ) => ReproducingSplineSpec {
            deg: 4,
            mult: 12,
            node_len: 4,
            edge_len: 3,
            node_tab: [
                [12, -22, 12, -2, 0, 0],
                [0, 36, -30, 6, 0, 0],
                [0, -18, 24, -6, 0, 0],
                [0, 4, -6, 2, 0, 0],
                z6,
                z6,
            ],
            edge_tab: [
                [22, -24, 6, 0, 0, 0],
                [-14, 36, -12, 0, 0, 0],
                [4, -12, 6, 0, 0, 0],
                z6,
                z6,
            ],
        },
        (
            ReproducingSplineOrder::QuarticQuadraticC1
            | ReproducingSplineOrder::SixNodeQuinticWallC1,
            ReproducingCellClass::LeftFirstRing | ReproducingCellClass::RightFirstRing,
        ) => ReproducingSplineSpec {
            deg: 4,
            mult: 12,
            node_len: 5,
            edge_len: 4,
            node_tab: [
                [0, -4, 6, -1, -1, 0],
                [12, -6, -12, 2, 4, 0],
                [0, 12, 6, 0, -6, 0],
                [0, -2, 0, -2, 4, 0],
                [0, 0, 0, 1, -1, 0],
                z6,
            ],
            edge_tab: [
                [4, -12, 3, 4, 0, 0],
                [10, 12, -3, -12, 0, 0],
                [-2, 0, -3, 12, 0, 0],
                [0, 0, 3, -4, 0, 0],
                z6,
            ],
        },
        (
            ReproducingSplineOrder::QuarticQuadraticC1
            | ReproducingSplineOrder::SixNodeQuinticWallC1,
            ReproducingCellClass::Interior,
        ) => ReproducingSplineSpec {
            deg: 4,
            mult: 12,
            node_len: 6,
            edge_len: 5,
            node_tab: [
                [0, 1, -3, 3, -1, 0],
                [0, -8, 18, -13, 3, 0],
                [12, 0, -30, 20, -2, 0],
                [0, 8, 18, -12, -2, 0],
                [0, -1, -3, 1, 3, 0],
                [0, 0, 0, 1, -1, 0],
            ],
            edge_tab: [
                [-1, 6, -9, 4, 0, 0],
                [7, -30, 30, -8, 0, 0],
                [7, 30, -30, 0, 0, 0],
                [-1, -6, 6, 8, 0, 0],
                [0, 0, 3, -4, 0, 0],
            ],
        },
        (ReproducingSplineOrder::QuarticQuadraticC1, ReproducingCellClass::CentralOfThree) => {
            ReproducingSplineSpec {
                deg: 4,
                mult: 12,
                node_len: 4,
                edge_len: 3,
                node_tab: [
                    [0, -4, 6, -2, 0, 0],
                    [12, -6, -12, 6, 0, 0],
                    [0, 12, 6, -6, 0, 0],
                    [0, -2, 0, 2, 0, 0],
                    z6,
                    z6,
                ],
                edge_tab: [
                    [4, -12, 6, 0, 0, 0],
                    [10, 12, -12, 0, 0, 0],
                    [-2, 0, 6, 0, 0, 0],
                    z6,
                    z6,
                ],
            }
        }
        (
            ReproducingSplineOrder::SixNodeQuinticWallC1,
            ReproducingCellClass::LeftWall | ReproducingCellClass::RightWall,
        ) => ReproducingSplineSpec {
            deg: 5,
            mult: 48,
            node_len: 6,
            edge_len: 5,
            node_tab: [
                [48, -67, 6, -8, 42, -21],
                [0, 67, 30, 36, -166, 81],
                [0, 26, -84, -72, 244, -114],
                [0, -26, 36, 80, -156, 66],
                [0, -7, 30, -48, 34, -9],
                [0, 7, -18, 12, 2, -3],
            ],
            edge_tab: [
                [67, -12, 24, -168, 105, 0],
                [0, -72, -84, 496, -300, 0],
                [-26, 96, 132, -480, 270, 0],
                [0, 24, -108, 144, -60, 0],
                [7, -36, 36, 8, -15, 0],
            ],
        },
        _ => return Err(WallCertReject::Domain),
    };
    let deg = spec.deg;
    let mult = spec.mult;
    let node_len = spec.node_len;
    let edge_len = spec.edge_len;
    let node_tab = spec.node_tab;
    let edge_tab = spec.edge_tab;

    let mut d_pow = 1_i128;
    let mut p = 0_usize;
    while p < deg {
        d_pow *= d;
        p += 1;
    }
    let common_den = mult * d_pow;

    let mut node_num = [0_i128; 6];
    let mut dnode_num = [0_i128; 6];
    let mut d2node_num = [0_i128; 6];
    let mut edge_num = [0_i128; 5];
    let mut dedge_num = [0_i128; 5];

    let mut j = 0_usize;
    while j < node_len {
        let val = eval_poly6_scaled(node_tab[j], deg, u_num, d);
        let dval = eval_dpoly6_scaled(node_tab[j], deg, u_num, d);
        let d2val = eval_d2poly6_scaled(node_tab[j], deg, u_num, d);
        if is_right {
            let dst = node_len - 1 - j;
            node_num[dst] = val;
            dnode_num[dst] = -dval;
            d2node_num[dst] = d2val;
        } else {
            node_num[j] = val;
            dnode_num[j] = dval;
            d2node_num[j] = d2val;
        }
        j += 1;
    }

    let mut k = 0_usize;
    while k < edge_len {
        let eval_e = eval_poly6_scaled(edge_tab[k], deg, u_num, d);
        let deval_e = eval_dpoly6_scaled(edge_tab[k], deg, u_num, d);
        if is_right {
            let dst = edge_len - 1 - k;
            edge_num[dst] = eval_e;
            dedge_num[dst] = -deval_e;
        } else {
            edge_num[k] = eval_e;
            dedge_num[k] = deval_e;
        }
        k += 1;
    }

    Ok(ReproducingSplineEval1D {
        common_den,
        node_len,
        edge_len,
        node_num,
        dnode_num,
        d2node_num,
        edge_num,
        dedge_num,
    })
}
