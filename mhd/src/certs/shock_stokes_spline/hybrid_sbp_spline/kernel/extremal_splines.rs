//! Exact-integer width-4 minimax-wall and sub-11 solenoidal splines, universal
//! wall-jet minimax optimality, single-piece `C^2`-flux nodal degree-`<= 10` (flux
//! degree `<= 9`) obstruction `> 342/25`, and elementary degree-free bulk lower bound
//! `>= 585/64`.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::HybridCertReject;
use crate::exact_limbs::{
    u256_mul_u128_exact, u512_from_u64, u512_from_u256, u512_le, u512_mul_u64, u512_mul_u128,
};

/// Inclusive denominator cap (`32`) for [`eval_1d_extremal_spline_exact`](super::super::eval_1d_extremal_spline_exact).
/// For degree `<= 15` and max integer coefficient `< 2^23`, every `d^3/dt^3` term is strictly
/// bounded by `2730 * 2^23 * 32^15 < 2^110`, fitting cleanly in `i128` without overflow.
pub const MAX_EXTREMAL_SPLINE_DEN: u64 = 32;

/// Inclusive absolute numerator cap (`1_000_000`) for [`verify_wall_jet_minimax_contract`](super::super::verify_wall_jet_minimax_contract).
pub const MAX_WALL_JET_NUM_ABS: i64 = 1_000_000;

/// Inclusive positive denominator cap (`1_000_000`) for [`verify_wall_jet_minimax_contract`](super::super::verify_wall_jet_minimax_contract).
pub const MAX_WALL_JET_DEN: u64 = 1_000_000;

/// Inclusive absolute numerator cap (`1_000_000_000`) for
/// [`verify_single_piece_c2_flux_deg10_floor`](super::super::verify_single_piece_c2_flux_deg10_floor).
pub const MAX_C2_FLOOR_NUM_ABS: i64 = 1_000_000_000;

/// Inclusive positive denominator cap (`1_000_000`) for
/// [`verify_single_piece_c2_flux_deg10_floor`](super::super::verify_single_piece_c2_flux_deg10_floor).
pub const MAX_C2_FLOOR_DEN: u64 = 1_000_000;

/// Family of exact-integer width-4 cardinal solenoidal splines.
///
/// Quoted ceilings are certified unit-reference-cell (`h = 1`) 3D Jacobian `L_inf` row-sum bounds
/// `max_i sum_j |dB_i / dx_j|` over conducting-wall boxes with zero normal flux (`B_n = 0`) on
/// conducting walls and unit-normalized face flux inputs (`||F||_inf <= 1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExtremalSplineKind {
    /// `B9Dyadic` bulk (`eta = (1, 5/4)`, den `4`) + minimax quintic wall `P(t) = t/4`
    /// (den `4`): certified global upper `816986752240135 / 2^46 < 11.61009`.
    B9DyadicMinimax5,
    /// `B9Dyadic` bulk (`eta = (1, 5/4)`, den `4`) + degree-7 wall
    /// `P(t) = t/4 + t^2 (1 - t) / 16` (den `16`): certified global upper `< 11.61009`.
    B9DyadicMinimax7,
    /// tuned degree-9 bulk (`eta = (15/16, 21/16)`, den `4`) + minimax quintic wall
    /// `P(t) = t/4` (den `4`): certified global upper `816849776532419 / 2^46 < 11.60814`.
    B9TunedMinimax5,
    /// degree-11 bulk (`eta = (3/2, 1/4, 21/8)`, den `8`) + minimax quintic wall `P(t) = t/4`:
    /// certified global upper `799251833967059 / 2^46 < 11.359`.
    B11Minimax5,
    /// degree-15 bulk (`eta = (23/16, 3/2, 27/16, -9/2, 31/4)`, den `8`) + minimax quintic
    /// wall `P(t) = t/4`: first single-piece nodal mask below `11` (`772184212561055 / 2^46 < 10.974`).
    B15Minimax5,
    /// single-piece genuine `C^2`-flux nodal degree-13 bulk (flux degree 12,
    /// `eta = (1, -1, 13/2, -8)`, den `2`) + `C^2`-flux wall `P(t) = t/4 + 3 t^2 / 4` (den `4`):
    /// certified conducting-wall upper `892457932983125 / 2^46 < 12.683`.
    C2FluxDeg13,
}

/// Exact rational 1D evaluation returned by [`eval_1d_extremal_spline_exact`](super::super::eval_1d_extremal_spline_exact).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExtremalSplineEval1D {
    /// Positive common integer denominator `table_den * t_den^deg`.
    pub common_den: i128,
    /// Global index of the first active node in the 4-node stencil.
    pub first_node: usize,
    /// Scaled nodal values `common_den * phi_j(t)` (summing to `common_den`).
    pub node_num: [i128; 4],
    /// Scaled nodal first derivatives `common_den * phi'_j(t)`.
    pub dnode_num: [i128; 4],
    /// Scaled nodal second derivatives `common_den * phi''_j(t)`.
    pub d2node_num: [i128; 4],
    /// Scaled nodal third derivatives `common_den * phi'''_j(t)`.
    pub d3node_num: [i128; 4],
    /// Scaled histopolation edge values `common_den * psi_k(t)` (summing to `common_den`).
    pub edge_num: [i128; 3],
    /// Scaled histopolation edge derivatives `common_den * psi'_k(t)`.
    pub dedge_num: [i128; 3],
    /// True iff the evaluated cell table has vanishing third nodal derivatives at every interior
    /// seam endpoint (directly checked on the polynomial table; true for `C2FluxDeg13`).
    pub c2_flux_seam_matched: bool,
}

/// Exact wall-jet minimax summary returned by [`verify_wall_jet_minimax_contract`](super::super::verify_wall_jet_minimax_contract).
///
/// All scaled values share the positive denominator `scale = 4 * p0_den * p1_den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WallJetMinimaxSummary {
    /// Positive common denominator `4 * p0_den * p1_den`.
    pub scale: i128,
    /// Scaled `psi_w(0) = (5/4 + p_0, -2 p_0, -1/4 + p_0)`.
    pub psi0_scaled: [i128; 3],
    /// Scaled `psi'_w(0) = (-1 - q_0, 1 + 2 q_0, -q_0)` where `q_0 = 6 p_0 - 2 p_1`.
    pub dpsi0_scaled: [i128; 3],
    /// Scaled `||psi_w(0)||_1` (always `>= (3/2) * scale`).
    pub psi0_l1_scaled: i128,
    /// Scaled `||psi'_w(0)||_1` (always `>= scale`, uniquely minimal at `q_0 = -1/2`).
    pub dpsi0_l1_scaled: i128,
    /// Scaled alternating wall derivative `v'_Alt = 2 + 4 q_0` (vanishes iff `q_0 = -1/2`).
    pub alt_deriv_scaled: i128,
    /// True iff `(p_0, p_1) == (0, 1/4)`, the unique simultaneous minimax optimum (`q_0 = -1/2`,
    /// `||psi_w(0)||_1 == 3/2`, `||psi'_w(0)||_1 == 1`, `v'_Alt == 0`).
    pub is_unique_minimax_optimum: bool,
}

/// Which of the three dyadic bulk test points certifies `R > 342/25 = 13.68` at `eta_1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SinglePieceC2WitnessPoint {
    /// Point `(t, y, z) = (1/2, 1/4, 1/2)`: `(5/4) |w'(1/4) w(1/2)| > 342/25`.
    MidQuarterHalf,
    /// Point `(t, y, z) = (1/2, 1/4, 1/4)`: `(5/2) |w(1/4) w'(1/4)| > 342/25`.
    MidQuarterQuarter,
    /// Point `(t, y, z) = (1/2, 3/16, 1/4)`: `(5/4)(|w'(3/16) w(1/4)| + |w(3/16) w'(1/4)|) > 342/25`.
    MidThreeSixteenthsQuarter,
}

/// Witness returned by [`verify_single_piece_c2_flux_deg10_floor`](super::super::verify_single_piece_c2_flux_deg10_floor).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SinglePieceC2FloorWitness {
    /// Active dyadic bulk witness point certifying `R > 342/25 = 13.68`.
    pub witness_point: SinglePieceC2WitnessPoint,
    /// Certified strict floor numerator (`342`).
    pub floor_num: u64,
    /// Certified strict floor denominator (`25`).
    pub floor_den: u64,
}

/// Summary returned by [`verify_degree_free_elementary_bulk_floor`](super::super::verify_degree_free_elementary_bulk_floor).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ElementaryBulkFloorSummary {
    /// Certified universal bulk lower bound numerator (`585`).
    pub universal_floor_num: u64,
    /// Certified universal bulk lower bound denominator (`64`).
    pub universal_floor_den: u64,
    /// True iff `W >= 2`, in which case `(65/48) W^3 / (W - 1) >= 65/6 > 10011/1000`.
    pub exceeds_fixed_b5_cutoff: bool,
}

const MINIMAX_WALL5: [[i64; 16]; 4] = [
    [4, -5, 1, -3, 5, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 5, -1, 9, -15, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, -1, -9, 15, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -1, 1, 3, -5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
];

const MINIMAX_WALL7: [[i64; 16]; 4] = [
    [16, -20, 4, -13, 24, -14, 4, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 20, -4, 39, -72, 42, -12, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 4, -4, -39, 72, -42, 12, -3, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -4, 4, 13, -24, 14, -4, 1, 0, 0, 0, 0, 0, 0, 0, 0],
];

const C2_FLUX_WALL6: [[i64; 16]; 4] = [
    [4, -5, 1, -6, 14, -11, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 5, -1, 18, -42, 33, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, -1, -18, 42, -33, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -1, 1, 6, -14, 11, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
];

const B9_DYADIC_BULK: [[i64; 16]; 4] = [
    [
        0, -2, 2, 15, -75, 205, -343, 338, -180, 40, 0, 0, 0, 0, 0, 0,
    ],
    [
        4, 0, -4, -45, 225, -615, 1029, -1014, 540, -120, 0, 0, 0, 0, 0, 0,
    ],
    [
        0, 2, 2, 45, -225, 615, -1029, 1014, -540, 120, 0, 0, 0, 0, 0, 0,
    ],
    [
        0, 0, 0, -15, 75, -205, 343, -338, 180, -40, 0, 0, 0, 0, 0, 0,
    ],
];

const B9_TUNED_BULK: [[i64; 16]; 4] = [
    [
        0, -2, 2, 15, -76, 211, -357, 354, -189, 42, 0, 0, 0, 0, 0, 0,
    ],
    [
        4, 0, -4, -45, 228, -633, 1071, -1062, 567, -126, 0, 0, 0, 0, 0, 0,
    ],
    [
        0, 2, 2, 45, -228, 633, -1071, 1062, -567, 126, 0, 0, 0, 0, 0, 0,
    ],
    [
        0, 0, 0, -15, 76, -211, 357, -354, 189, -42, 0, 0, 0, 0, 0, 0,
    ],
];

const B11_BULK: [[i64; 16]; 4] = [
    [
        0, -4, 4, 47, -371, 1715, -5061, 9606, -11664, 8752, -3696, 672, 0, 0, 0, 0,
    ],
    [
        8, 0, -8, -141, 1113, -5145, 15183, -28818, 34992, -26256, 11088, -2016, 0, 0, 0, 0,
    ],
    [
        0, 4, 4, 141, -1113, 5145, -15183, 28818, -34992, 26256, -11088, 2016, 0, 0, 0, 0,
    ],
    [
        0, 0, 0, -47, 371, -1715, 5061, -9606, 11664, -8752, 3696, -672, 0, 0, 0, 0,
    ],
];

const B15_BULK: [[i64; 16]; 4] = [
    [
        0, -4, 4, 75, -1051, 9311, -55113, 224798, -648828, 1346352, -2017224, 2163888, -1620736,
        804864, -238080, 31744,
    ],
    [
        8, 0, -8, -225, 3153, -27933, 165339, -674394, 1946484, -4039056, 6051672, -6491664,
        4862208, -2414592, 714240, -95232,
    ],
    [
        0, 4, 4, 225, -3153, 27933, -165339, 674394, -1946484, 4039056, -6051672, 6491664,
        -4862208, 2414592, -714240, 95232,
    ],
    [
        0, 0, 0, -75, 1051, -9311, 55113, -224798, 648828, -1346352, 2017224, -2163888, 1620736,
        -804864, 238080, -31744,
    ],
];

const C2_FLUX_DEG13_BULK: [[i64; 16]; 4] = [
    [
        0, -1, 1, 0, 106, -1161, 6309, -20934, 45312, -65392, 62480, -37984, 13312, -2048, 0, 0,
    ],
    [
        2, 0, -2, 0, -318, 3483, -18927, 62802, -135936, 196176, -187440, 113952, -39936, 6144, 0,
        0,
    ],
    [
        0, 1, 1, 0, 318, -3483, 18927, -62802, 135936, -196176, 187440, -113952, 39936, -6144, 0, 0,
    ],
    [
        0, 0, 0, 0, -106, 1161, -6309, 20934, -45312, 65392, -62480, 37984, -13312, 2048, 0, 0,
    ],
];

/// Evaluate `sum_{k=0}^{deg} c[k] * (u_num / t_den)^k` scaled by `t_den^deg`.
const fn eval_poly16_scaled(coeffs: [i64; 16], deg: usize, u_num: i128, t_den: i128) -> i128 {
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
        p_num *= u_num;
        k += 1;
    }
    acc
}

/// Evaluate first derivative scaled by `t_den^deg`.
const fn eval_dpoly16_scaled(coeffs: [i64; 16], deg: usize, u_num: i128, t_den: i128) -> i128 {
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
        p_num *= u_num;
        k += 1;
    }
    acc
}

/// Evaluate second derivative scaled by `t_den^deg`.
const fn eval_ddpoly16_scaled(coeffs: [i64; 16], deg: usize, u_num: i128, t_den: i128) -> i128 {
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
        acc += (k as i128) * ((k - 1) as i128) * (coeffs[k] as i128) * p_num * p_den;
        p_num *= u_num;
        k += 1;
    }
    acc
}

/// Evaluate third derivative scaled by `t_den^deg`.
const fn eval_d3poly16_scaled(coeffs: [i64; 16], deg: usize, u_num: i128, t_den: i128) -> i128 {
    let mut acc = 0_i128;
    let mut p_num = 1_i128;
    let mut k = 3_usize;
    while k <= deg {
        let mut p_den = 1_i128;
        let mut j = k - 3;
        while j < deg {
            p_den *= t_den;
            j += 1;
        }
        acc += (k as i128)
            * ((k - 1) as i128)
            * ((k - 2) as i128)
            * (coeffs[k] as i128)
            * p_num
            * p_den;
        p_num *= u_num;
        k += 1;
    }
    acc
}

/// Evaluate an width-4 cardinal solenoidal spline at rational `t = t_num / t_den`
/// (`1 <= t_den <= MAX_EXTREMAL_SPLINE_DEN`) on `cell` of an `n_cells`-cell bounded axis
/// (`n_cells >= 3`), verifying partition of unity and exact histopolation (`phi'_j = psi_{j-1} - psi_j`).
pub const fn eval_1d_extremal_spline_exact(
    kind: ExtremalSplineKind,
    cell: usize,
    n_cells: usize,
    t_num: u64,
    t_den: u64,
) -> Result<ExtremalSplineEval1D, HybridCertReject> {
    if n_cells < 3
        || cell >= n_cells
        || t_den == 0
        || t_den > MAX_EXTREMAL_SPLINE_DEN
        || t_num > t_den
    {
        return Err(HybridCertReject::Domain);
    }

    let mirrored = n_cells - 1 - cell;
    let reverse = mirrored < cell;
    let dist = if reverse { mirrored } else { cell };
    let is_wall = dist == 0;
    let left_first = if is_wall { 0 } else { dist - 1 };

    let (table_den, deg, rows, expect_c2_flux): (i128, usize, [[i64; 16]; 4], bool) = match kind {
        ExtremalSplineKind::B9DyadicMinimax5 => {
            if is_wall {
                (4, 5, MINIMAX_WALL5, false)
            } else {
                (4, 9, B9_DYADIC_BULK, false)
            }
        }
        ExtremalSplineKind::B9DyadicMinimax7 => {
            if is_wall {
                (16, 7, MINIMAX_WALL7, false)
            } else {
                (4, 9, B9_DYADIC_BULK, false)
            }
        }
        ExtremalSplineKind::B9TunedMinimax5 => {
            if is_wall {
                (4, 5, MINIMAX_WALL5, false)
            } else {
                (4, 9, B9_TUNED_BULK, false)
            }
        }
        ExtremalSplineKind::B11Minimax5 => {
            if is_wall {
                (4, 5, MINIMAX_WALL5, false)
            } else {
                (8, 11, B11_BULK, false)
            }
        }
        ExtremalSplineKind::B15Minimax5 => {
            if is_wall {
                (4, 5, MINIMAX_WALL5, false)
            } else {
                (8, 15, B15_BULK, false)
            }
        }
        ExtremalSplineKind::C2FluxDeg13 => {
            if is_wall {
                (4, 6, C2_FLUX_WALL6, true)
            } else {
                (2, 13, C2_FLUX_DEG13_BULK, true)
            }
        }
    };

    // Derive third-jet seam matching directly from the coefficient table rather than variant name:
    // for wall cells check inner seam u = 1; for bulk cells check both seams u = 0 and u = 1.
    let mut c2_flux_seam_matched = true;
    let mut sj = 0_usize;
    while sj < 4 {
        if eval_d3poly16_scaled(rows[sj], deg, 1, 1) != 0 {
            c2_flux_seam_matched = false;
        }
        if !is_wall && eval_d3poly16_scaled(rows[sj], deg, 0, 1) != 0 {
            c2_flux_seam_matched = false;
        }
        sj += 1;
    }
    if expect_c2_flux && !c2_flux_seam_matched {
        return Err(HybridCertReject::IdentityFailed);
    }

    let d = t_den as i128;
    let u_num = if reverse {
        (t_den - t_num) as i128
    } else {
        t_num as i128
    };
    let mut d_pow = 1_i128;
    let mut k = 0_usize;
    while k < deg {
        d_pow *= d;
        k += 1;
    }
    let common_den = table_den * d_pow;

    let mut raw_phi = [0_i128; 4];
    let mut raw_dphi = [0_i128; 4];
    let mut raw_ddphi = [0_i128; 4];
    let mut raw_d3phi = [0_i128; 4];
    let mut j = 0_usize;
    while j < 4 {
        raw_phi[j] = eval_poly16_scaled(rows[j], deg, u_num, d);
        raw_dphi[j] = eval_dpoly16_scaled(rows[j], deg, u_num, d);
        raw_ddphi[j] = eval_ddpoly16_scaled(rows[j], deg, u_num, d);
        raw_d3phi[j] = eval_d3poly16_scaled(rows[j], deg, u_num, d);
        j += 1;
    }

    let mut raw_psi = [0_i128; 3];
    let mut raw_dpsi = [0_i128; 3];
    let mut acc_psi = 0_i128;
    let mut acc_dpsi = 0_i128;
    let mut e = 0_usize;
    while e < 3 {
        acc_psi -= raw_dphi[e];
        acc_dpsi -= raw_ddphi[e];
        raw_psi[e] = acc_psi;
        raw_dpsi[e] = acc_dpsi;
        e += 1;
    }

    let first_node = if reverse {
        n_cells - (left_first + 3)
    } else {
        left_first
    };

    let mut node_num = [0_i128; 4];
    let mut dnode_num = [0_i128; 4];
    let mut d2node_num = [0_i128; 4];
    let mut d3node_num = [0_i128; 4];
    let mut edge_num = [0_i128; 3];
    let mut dedge_num = [0_i128; 3];

    if reverse {
        let mut r = 0_usize;
        while r < 4 {
            node_num[r] = raw_phi[3 - r];
            dnode_num[r] = -raw_dphi[3 - r];
            d2node_num[r] = raw_ddphi[3 - r];
            d3node_num[r] = -raw_d3phi[3 - r];
            r += 1;
        }
        let mut re = 0_usize;
        while re < 3 {
            edge_num[re] = raw_psi[2 - re];
            dedge_num[re] = -raw_dpsi[2 - re];
            re += 1;
        }
    } else {
        node_num = raw_phi;
        dnode_num = raw_dphi;
        d2node_num = raw_ddphi;
        d3node_num = raw_d3phi;
        edge_num = raw_psi;
        dedge_num = raw_dpsi;
    }

    // Fail-closed self-check of partition of unity and histopolation identity.
    let mut sum_phi = 0_i128;
    let mut idx = 0_usize;
    while idx < 4 {
        sum_phi += node_num[idx];
        let left_e = if idx > 0 { edge_num[idx - 1] } else { 0 };
        let right_e = if idx < 3 { edge_num[idx] } else { 0 };
        if dnode_num[idx] != left_e - right_e {
            return Err(HybridCertReject::IdentityFailed);
        }
        idx += 1;
    }
    let sum_psi = edge_num[0] + edge_num[1] + edge_num[2];
    if sum_phi != common_den || sum_psi != common_den {
        return Err(HybridCertReject::MarginFailed);
    }

    Ok(ExtremalSplineEval1D {
        common_den,
        first_node,
        node_num,
        dnode_num,
        d2node_num,
        d3node_num,
        edge_num,
        dedge_num,
        c2_flux_seam_matched,
    })
}

/// Verify the exact wall-jet minimax contract at `t = 0` for any width-4 `C^2` quadratic wall
/// perturbation `phi_w(t) = B5_wall(t) + c t (t - 1)^3 P(t)` parameterized by bounded rational
/// endpoint jets `p_0 = P(0) = p0_num / p0_den` and `p_1 = P'(0) = p1_num / p1_den`.
///
/// Requires `|p0_num|, |p1_num| <= MAX_WALL_JET_NUM_ABS` (`1_000_000`) and
/// `1 <= p0_den, p1_den <= MAX_WALL_JET_DEN` (`1_000_000`); inputs outside these inclusive bounds
/// fail closed with [`HybridCertReject::Domain`].
///
/// Certifies the universal bounds `||psi_w(0)||_1 >= 3/2`, `||psi'_w(0)||_1 >= 1`,
/// `|v_A| + |v_B| >= 3`, `|v'_A| + |v'_B| >= 2`, and universal invariant stencil `(1, 0, -1)`
/// yielding `(3/2, -1)` identically, identifying `(p_0, p_1) = (0, 1/4)` as the unique minimax
/// optimum.
pub const fn verify_wall_jet_minimax_contract(
    p0_num: i64,
    p0_den: u64,
    p1_num: i64,
    p1_den: u64,
) -> Result<WallJetMinimaxSummary, HybridCertReject> {
    if p0_den == 0
        || p1_den == 0
        || p0_den > MAX_WALL_JET_DEN
        || p1_den > MAX_WALL_JET_DEN
        || p0_num < -MAX_WALL_JET_NUM_ABS
        || p0_num > MAX_WALL_JET_NUM_ABS
        || p1_num < -MAX_WALL_JET_NUM_ABS
        || p1_num > MAX_WALL_JET_NUM_ABS
    {
        return Err(HybridCertReject::Domain);
    }

    let d0 = p0_den as i128;
    let d1 = p1_den as i128;
    let scale = 4 * d0 * d1;
    let p0_s = 4 * (p0_num as i128) * d1;
    let p1_s = 4 * (p1_num as i128) * d0;
    let q0_s = 6 * p0_s - 2 * p1_s;

    let psi0_scaled = [5 * d0 * d1 + p0_s, -2 * p0_s, -(d0 * d1) + p0_s];
    let dpsi0_scaled = [-scale - q0_s, scale + 2 * q0_s, -q0_s];

    // Universal invariant stencil U = (1, 0, -1): v = 3/2, v' = -1 independent of (p0, p1).
    let u_val = psi0_scaled[0] - psi0_scaled[2];
    let u_deriv = dpsi0_scaled[0] - dpsi0_scaled[2];
    if 2 * u_val != 3 * scale || u_deriv != -scale {
        return Err(HybridCertReject::IdentityFailed);
    }

    // Complementary stencils A = (-1, 1, 1), B = (1, 1, -1).
    let va = -psi0_scaled[0] + psi0_scaled[1] + psi0_scaled[2];
    let vb = psi0_scaled[0] + psi0_scaled[1] - psi0_scaled[2];
    let dva = -dpsi0_scaled[0] + dpsi0_scaled[1] + dpsi0_scaled[2];
    let dvb = dpsi0_scaled[0] + dpsi0_scaled[1] - dpsi0_scaled[2];
    if va.abs() + vb.abs() < 3 * scale || dva.abs() + dvb.abs() < 2 * scale {
        return Err(HybridCertReject::MarginFailed);
    }

    let psi0_l1_scaled = psi0_scaled[0].abs() + psi0_scaled[1].abs() + psi0_scaled[2].abs();
    let dpsi0_l1_scaled = dpsi0_scaled[0].abs() + dpsi0_scaled[1].abs() + dpsi0_scaled[2].abs();
    if 2 * psi0_l1_scaled < 3 * scale || dpsi0_l1_scaled < scale {
        return Err(HybridCertReject::MarginFailed);
    }

    let alt_deriv_scaled = -dpsi0_scaled[0] + dpsi0_scaled[1] - dpsi0_scaled[2];
    let is_unique_minimax_optimum = p0_num == 0 && 4 * (p1_num as i128) == d1;

    Ok(WallJetMinimaxSummary {
        scale,
        psi0_scaled,
        dpsi0_scaled,
        psi0_l1_scaled,
        dpsi0_l1_scaled,
        alt_deriv_scaled,
        is_unique_minimax_optimum,
    })
}

/// Verify the exact unconditional lower bound `R > 342/25 = 13.68` at a bounded rational
/// parameter `eta_1 = e1_num / e1_den` (`eta_3 = -3/2 - eta_1`) in the reflection-symmetric
/// single-piece genuine `C^2`-flux family of nodal polynomial degree `<= 10` (so the tangential
/// flux polynomial `phi'(t)` has degree `<= 9`), returning the active dyadic bulk witness.
///
/// Requires `|e1_num| <= MAX_C2_FLOOR_NUM_ABS` (`1_000_000_000`) and
/// `1 <= e1_den <= MAX_C2_FLOOR_DEN` (`1_000_000`); inputs outside these inclusive bounds fail
/// closed with [`HybridCertReject::Domain`].
pub const fn verify_single_piece_c2_flux_deg10_floor(
    e1_num: i64,
    e1_den: u64,
) -> Result<SinglePieceC2FloorWitness, HybridCertReject> {
    if e1_den == 0
        || e1_den > MAX_C2_FLOOR_DEN
        || e1_num < -MAX_C2_FLOOR_NUM_ABS
        || e1_num > MAX_C2_FLOOR_NUM_ABS
    {
        return Err(HybridCertReject::Domain);
    }

    let p = e1_num as i128;
    let q = e1_den as i128;
    let q2 = (q * q) as u128;

    // Witness 1: F4 at (1/2, 1/4, 1/2):
    // 125 * |(331*q - 27*p) * (14*q - p)| > 342 * 2048 * q^2.
    let dw14 = 331 * q - 27 * p;
    let w12 = 14 * q - p;
    let f4_lhs = 125_u128 * (dw14.unsigned_abs() * w12.unsigned_abs());
    let f4_rhs = (342_u128 * 2048_u128) * q2;
    if f4_lhs > f4_rhs {
        return Ok(SinglePieceC2FloorWitness {
            witness_point: SinglePieceC2WitnessPoint::MidQuarterHalf,
            floor_num: 342,
            floor_den: 25,
        });
    }

    // Witness 2: F1 at (1/2, 1/4, 1/4):
    // 125 * |(270*p + 4497*q) * (331*q - 27*p)| > 342 * 524288 * q^2.
    let w14 = 270 * p + 4497 * q;
    let f1_lhs = 125_u128 * (w14.unsigned_abs() * dw14.unsigned_abs());
    let f1_rhs = (342_u128 * 524_288_u128) * q2;
    if f1_lhs > f1_rhs {
        return Ok(SinglePieceC2FloorWitness {
            witness_point: SinglePieceC2WitnessPoint::MidQuarterQuarter,
            floor_num: 342,
            floor_den: 25,
        });
    }

    // Witness 3: P1 at (1/2, 3/16, 1/4):
    // 125 * (2 * |dw316 * w14| + |w316 * dw14|) > 342 * 2^36 * q^2.
    let w316 = 19_100_718 * p + 202_624_773 * q;
    let dw316 = 501_930 * p + 11_838_895 * q;
    let term_a = 2_u128 * (dw316.unsigned_abs() * w14.unsigned_abs());
    let term_b = w316.unsigned_abs() * dw14.unsigned_abs();
    let p1_lhs = u512_from_u256(u256_mul_u128_exact(term_a + term_b, 125));
    let p1_rhs = u512_from_u256(u256_mul_u128_exact(q2, 342_u128 * (1_u128 << 36)));
    if u512_le(p1_lhs, p1_rhs) {
        return Err(HybridCertReject::MarginFailed);
    }

    Ok(SinglePieceC2FloorWitness {
        witness_point: SinglePieceC2WitnessPoint::MidThreeSixteenthsQuarter,
        floor_num: 342,
        floor_den: 25,
    })
}

/// Verify the exact elementary degree-free bulk lower bound
/// `(65 / 48) * W^3 / (W - 1) >= 585 / 64` for every rational peak `W = w_num / w_den > 1`,
/// plus the fixed-`B5` high-peak cutoff `W >= 2 => (65 / 48) * W^3 / (W - 1) >= 65 / 6 > 10011/1000`,
/// in exact division-free `U512`.
pub const fn verify_degree_free_elementary_bulk_floor(
    w_num: u64,
    w_den: u64,
) -> Result<ElementaryBulkFloorSummary, HybridCertReject> {
    if w_den == 0 || w_num <= w_den {
        return Err(HybridCertReject::Domain);
    }

    // (65 / 48) * W^3 / (W - 1) >= 585 / 64
    // Divide by 65 and multiply by 192: 4 * W^3 >= 27 * (W - 1)
    // <=> 4 * w_num^3 >= 27 * (w_num - w_den) * w_den^2.
    let wn2 = (w_num as u128) * (w_num as u128);
    let wd2 = (w_den as u128) * (w_den as u128);
    let diff = (w_num - w_den) as u128;

    let lhs0 = u512_from_u256(u256_mul_u128_exact(wn2, w_num as u128));
    let Some(lhs) = u512_mul_u64(lhs0, 4) else {
        return Err(HybridCertReject::Overflow);
    };
    let rhs0 = u512_from_u256(u256_mul_u128_exact(wd2, diff));
    let Some(rhs) = u512_mul_u64(rhs0, 27) else {
        return Err(HybridCertReject::Overflow);
    };
    if !u512_le(rhs, lhs) {
        return Err(HybridCertReject::MarginFailed);
    }

    // Check W >= 2 => (65 / 48) * W^3 / (W - 1) >= 65 / 6 <=> w_num^3 >= 8 * (w_num - w_den) * w_den^2.
    let exceeds_fixed_b5_cutoff = (w_num as u128) >= 2 * (w_den as u128);
    if exceeds_fixed_b5_cutoff {
        let Some(c_rhs) = u512_mul_u128(u512_from_u64(8), diff) else {
            return Err(HybridCertReject::Overflow);
        };
        let Some(c_rhs2) = u512_mul_u128(c_rhs, wd2) else {
            return Err(HybridCertReject::Overflow);
        };
        if !u512_le(c_rhs2, lhs0) {
            return Err(HybridCertReject::MarginFailed);
        }
    }

    Ok(ElementaryBulkFloorSummary {
        universal_floor_num: 585,
        universal_floor_den: 64,
        exceeds_fixed_b5_cutoff,
    })
}
