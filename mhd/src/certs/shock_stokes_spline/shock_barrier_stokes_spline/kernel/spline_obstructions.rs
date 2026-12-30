//! Width-4 solenoidal spline finite-point universal dual obstructions (`7/2` literal and `6`
//! glued-jet caps), cubic circulation perturbation (`243 / 134217728`), `j = 2` repair
//! Bernstein certificate (`||r^{(4)}||_inf = 120`), `W^{4,inf}` compactness & spatial sampling
//! remainder `(S22)-(S24)`, and zero-heap 300-face / 125-cell conducting-box primal-dual
//! optimality verifier `(S14)`.
//!
//! `core`-only, zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero
//! floats, and zero 128-bit division.

use super::ShockBarrierStokesSplineReject;

/// Maximum rational parameter cap for spline obstruction and compactness checks.
pub const MAX_SPLINE_PARAM: u64 = 10_000;

/// Exact interior face count of the `5 x 5 x 5` conducting-box Yee grid (`3 * 4 * 5 * 5`).
pub const FACE_COUNT_5X5X5: usize = 300;

/// Exact cell count of the `5 x 5 x 5` conducting-box Yee grid (`5 * 5 * 5`).
pub const CELL_COUNT_5X5X5: usize = 125;

/// Parameters for [`verify_finite_sample_obstruction`](super::super::verify_finite_sample_obstruction) (& gluing extension):
/// sample coordinate `t = t_num / t_den in [0, 1]` and first-interval length
/// `ell = ell_num / ell_den in (0, 1]` (independent caps `0 <= t_num <= t_den <= MAX_SPLINE_PARAM`,
/// `1 <= ell_num <= ell_den <= MAX_SPLINE_PARAM`).
///
/// **Sample-mass premise**: The evaluated `ell_1` norm `||phi(t)||_1 = 1 + t (1 - t)` applies to
/// the `(S1)` width-4 nodal basis
/// `phi_{-1}(t) = (F(t) - 2 t + t^2) / 4`, `phi_0(t) = (4 - t^2 - 3 F(t)) / 4`,
/// `phi_1(t) = (2 t - t^2 + 3 F(t)) / 4`, `phi_2(t) = (t^2 - F(t)) / 4`
/// whenever the cumulative profile mass `F(t) = int_0^t w(s) ds` satisfies
/// `t^2 <= F(t) <= 2 t - t^2` (where `phi_{-1}(t) <= 0`, `phi_0(t) >= 0`, `phi_1(t) >= 0`, and
/// `phi_2(t) <= 0`, so `F(t)` cancels identically from `||phi(t)||_1 = -phi_{-1} + phi_0 + phi_1
/// - phi_2 = 1 + t (1 - t)`). the piecewise-`b_5` construction satisfies `F(t) = t`
/// at every sample knot (hence `t^2 <= t <= 2 t - t^2` on `[0, 1]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FiniteSampleObstructionParams {
    /// Numerator of sample coordinate `t = t_num / t_den in [0, 1]`.
    pub t_num: u64,
    /// Denominator of sample coordinate `t`.
    pub t_den: u64,
    /// Numerator of first-interval length `ell = ell_num / ell_den in (0, 1]`.
    pub ell_num: u64,
    /// Denominator of first-interval length `ell`.
    pub ell_den: u64,
}

/// Audit record for [`verify_finite_sample_obstruction`](super::super::verify_finite_sample_obstruction).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FiniteSampleObstructionAudit {
    /// Exact numerator of `||phi(t)||_1 = 1 + t (1 - t) <= 5 / 4` cleared by `t_den^2`, valid
    /// whenever the profile antiderivative obeys `t^2 <= F(t) <= 2 t - t^2` (in particular
    /// `F(t) = t` at every sample knot of the piecewise-`b_5` construction).
    pub phi_l1_num: u128,
    /// Exact denominator `t_den^2`.
    pub phi_l1_den: u128,
    /// Certified sample-point `||phi(t)||_1 <= 5 / 4` (implying the `1 + 5/4 + 5/4 = 7/2` literal
    /// sampled-Jacobian cap under the piecewise-`b_5` construction).
    pub literal_sample_cap_7_halves_certified: bool,
    /// Certified glued `C^2` endpoint-jet (`w'(0) = 2, w''(0) = 0`) first-piece positivity
    /// `1 - 3 ell / 28 > 0` and sample bound `||phi(t)||_1 <= 5 / 4` (implying the `1 + (5/4)*4 = 6`
    /// glued-jet sampled cap).
    pub glued_jet_cap_6_certified: bool,
    /// Numerator of exact fourth-derivative sharpness ratio `b_5^{(4)}(1/2) / 1920 = 693 / 128`
    /// , verifying `b_5^{(4)}(1/2) = 10395` against the universal `1920 ell^{-4}` floor
    /// (`||b_5^{(4)}||_inf = b_5^{(4)}(1/2)` is an external analytic premise).
    pub b5_to_taylor_ratio_num: u64,
    /// Denominator of the sharpness ratio (`128`).
    pub b5_to_taylor_ratio_den: u64,
}

/// Parameters for [`verify_cubic_perturbation_and_repair`](super::super::verify_cubic_perturbation_and_repair) (`(S11)-(S12)`, `(S17)-(S20)`):
/// second-jet mismatch magnitude `|b| = b_num / b_den > 0`, repair width
/// `delta = delta_num / delta_den in (0, 1/2]`, and baseline `W^{4,inf}` norm
/// `M_0 = m0_num / m0_den >= 0` (independent caps `1 <= b_num, b_den <= 1_000`, `1 <= delta_num`,
/// `2 * delta_num <= delta_den <= 1_000`, `0 <= m0_num <= 10_000`, `1 <= m0_den <= 1_000`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CubicRepairParams {
    /// Numerator of second-jet mismatch magnitude `|b| = b_num / b_den > 0`.
    pub b_num: u64,
    /// Denominator of `|b|`.
    pub b_den: u64,
    /// Numerator of repair width `delta = delta_num / delta_den in (0, 1/2]`.
    pub delta_num: u64,
    /// Denominator of `delta`.
    pub delta_den: u64,
    /// Numerator of baseline `W^{4,inf}` norm `M_0 = m0_num / m0_den >= 0`.
    pub m0_num: u64,
    /// Denominator of `M_0`.
    pub m0_den: u64,
}

/// Audit record for [`verify_cubic_perturbation_and_repair`](super::super::verify_cubic_perturbation_and_repair).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CubicRepairAudit {
    /// Numerator of exact cubic `lambda^3` coefficient `(9 / 8) v(1/4) v(3/4)^2 = 243 / 134217728 != 0`
    /// in `partial_x B_x(1/4, 3/4, 3/4)` along `w_lambda = 6 z + lambda z (1 - 5 z)` on the
    /// fixed `5 x 5 x 5` `+++` conducting-box circulation (Record 7; `9/8` stencil contraction is
    /// an external premise of this routine).
    pub cubic_coeff_num: u64,
    /// Denominator of exact cubic `lambda^3` coefficient (`134_217_728`).
    pub cubic_coeff_den: u64,
    /// Certified `||r^{(4)}||_inf == 120` for `r(t) = (1/2) t^2 (1 - t)^4 (1 + 4 t)` via exact
    /// positive half-interval Bernstein arrays `(4, 2/3, 13/12, 7/4)` and `(7/4, 29/12, 10/3, 1)`.
    pub repair_fourth_deriv_120_certified: bool,
    /// Numerator of exact rational fourth-derivative recovery upper bound `(S20)`:
    /// `M_0 + 120 |b| delta^{-2} + 7920 |b| delta^3 = m4_bound_num / m4_bound_den`.
    pub m4_bound_num: u128,
    /// Denominator of `(S20)` upper bound.
    pub m4_bound_den: u128,
}

/// Parameters for [`verify_w4inf_compactness_bounds`](super::super::verify_w4inf_compactness_bounds) (`(S22)-(S24)`):
/// fourth-derivative budget `M = m_num / m_den > 0` for profiles `w in W^{4,inf}[0, 1]` obeying
/// `w(0) = w(1) = 0`, midpoint symmetry `w(1 - t) = w(t)`, `int_0^1 w(t) dt = 1`, and
/// `||w^{(4)}||_inf <= M`, plus unit reference-cell sample-net `ell_inf` covering radius
/// `delta = delta_num / delta_den in (0, 1]` inside each `[0, 1]^3` reference cell (physical
/// derivatives scale with grid spacing; cross-cell use requires matching Jacobian traces across
/// seams; independent caps `1 <= m_num, m_den <= 1_000`, `1 <= delta_num <= delta_den <= 1_000`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompactnessParams {
    /// Numerator of fourth-derivative budget `M = m_num / m_den > 0`.
    pub m_num: u64,
    /// Denominator of `M`.
    pub m_den: u64,
    /// Numerator of spatial net spacing `delta = delta_num / delta_den in (0, 1]`.
    pub delta_num: u64,
    /// Denominator of `delta`.
    pub delta_den: u64,
}

/// Audit record for [`verify_w4inf_compactness_bounds`](super::super::verify_w4inf_compactness_bounds):
/// exact `(S22)` derivative ceilings and `(S23)-(S24)` reference-cell spatial Lipschitz remainder
/// `L_M * delta` assuming unit face-flux normalization `|f_e| <= 1` (a field bounded by `F`
/// requires scaling the remainder by `F`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompactnessAudit {
    /// Numerator of `B_1 = 6 + 19 M / 480 = b1_num / b1_den`.
    pub b1_num: u128,
    /// Denominator of `B_1`.
    pub b1_den: u128,
    /// Numerator of `E_2 = 12 + 13 M / 80 = e2_num / e2_den`.
    pub e2_num: u128,
    /// Denominator of `E_2`.
    pub e2_den: u128,
    /// Numerator of spatial sampling remainder `L_M * delta = rem_num / rem_den` where
    /// `L_M = (9 + 14 B_1)(1 + B_1)^2 + 2 (3/2 + 2 B_1) E_2 (1 + B_1)`.
    pub rem_num: u128,
    /// Denominator of `L_M * delta`.
    pub rem_den: u128,
}

/// Parameters for [`verify_conducting_box_circulation_duality`](super::super::verify_conducting_box_circulation_duality) (`(S13)-(S14)`):
/// fixed-size zero-heap `5 x 5 x 5` conducting-box primal flow `f` (`300` interior faces, entries
/// in `{-1, 0, +1}`), signed edge cost vector `a = cost_num / cost_den`, and dual cell potentials
/// `pi = potential_num / cost_den` (`125` cells, `cost_den > 0`).
///
/// **Index layout and orientation**:
/// - Cell `(i, j, k)` for `i, j, k in 0..5` has flat index `25 * i + 5 * j + k` (`0..125`).
/// - Interior faces (`0..300`) are ordered by `(d, i, j, k)` with `d in 0..3`:
///   - `d = 0` (`x`-faces, `0..100`): `i in 1..5, j in 0..5, k in 0..5` at index
///     `25 * (i - 1) + 5 * j + k`, oriented from `tail = (i - 1, j, k)` to `head = (i, j, k)`.
///   - `d = 1` (`y`-faces, `100..200`): `i in 0..5, j in 1..5, k in 0..5` at index
///     `100 + 20 * i + 5 * (j - 1) + k`, oriented from `tail = (i, j - 1, k)` to `head = (i, j, k)`.
///   - `d = 2` (`z`-faces, `200..300`): `i in 0..5, j in 0..5, k in 1..5` at index
///     `200 + 20 * i + 4 * j + (k - 1)`, oriented from `tail = (i, j, k - 1)` to `head = (i, j, k)`.
/// - Positive flow `f_e > 0` runs from `tail` to `head`: cell divergence is
///   `(D f)_v = sum_{tail(e) = v} f_e - sum_{head(e) = v} f_e`, and dual reduced cost is
///   `a_e - (pi[tail(e)] - pi[head(e)])`.
///
/// `Ok(audit)` certifies feasibility (`|f_e| <= 1`, `(D f)_v = 0` on all 125 cells) and exact
/// strong duality `a^T f == sum_e |a_e - (D^T pi)_e|`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CirculationDualParams<'a> {
    /// Primal integer circulation values in `{-1, 0, +1}` across the 300 interior faces.
    pub flow: &'a [i8; FACE_COUNT_5X5X5],
    /// Scaled face cost vector `cost_den * a` across the 300 interior faces.
    pub cost_num: &'a [i64; FACE_COUNT_5X5X5],
    /// Positive common denominator of `cost_num` and `potential_num`.
    pub cost_den: u64,
    /// Scaled dual cell potential vector `cost_den * pi` across the 125 grid cells.
    pub potential_num: &'a [i64; CELL_COUNT_5X5X5],
}

/// Audit record for [`verify_conducting_box_circulation_duality`](super::super::verify_conducting_box_circulation_duality).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CirculationDualAudit {
    /// Exact common-denominator numerator of `a^T f == sum_e |a_e - (D^T pi)_e|`.
    pub exact_objective_num: i128,
    /// Positive common denominator matching the input `cost_den`.
    pub cost_den: u64,
    /// Count of nonzero faces in the certified integer circulation (`246` for the `+++` witness).
    pub nonzero_face_count: u32,
}

/// Verify (`7/2` literal and `6` glued-jet finite-point obstructions) and the
/// exact `b_5^{(4)}(1/2) / 1920 = 693 / 128` fourth-derivative sharpness ratio.
pub fn verify_finite_sample_obstruction(
    params: FiniteSampleObstructionParams,
) -> Result<FiniteSampleObstructionAudit, ShockBarrierStokesSplineReject> {
    if params.t_den == 0
        || params.t_num > params.t_den
        || params.t_den > MAX_SPLINE_PARAM
        || params.ell_num == 0
        || params.ell_den == 0
        || params.ell_num > params.ell_den
        || params.ell_den > MAX_SPLINE_PARAM
    {
        return Err(ShockBarrierStokesSplineReject::Domain);
    }

    let tn = params.t_num as u128;
    let td = params.t_den as u128;
    let td2 = td * td;
    // ||phi(t)||_1 = 1 + t(1 - t) = (td^2 + tn(td - tn)) / td^2 <= 5/4 iff 4 * phi_l1_num <= 5 * td^2.
    let phi_l1_num = td2 + tn * (td - tn);
    if 4_u128 * phi_l1_num > 5_u128 * td2 {
        return Err(ShockBarrierStokesSplineReject::MarginFailed);
    }

    // Glued-jet first-piece coefficient 1 - 3 ell / 28 > 0 iff 3 * ell_num < 28 * ell_den.
    if 3_u128 * (params.ell_num as u128) >= 28_u128 * (params.ell_den as u128) {
        return Err(ShockBarrierStokesSplineReject::MarginFailed);
    }

    // Direct exact evaluation of b_5^{(4)}(1/2) where
    // b_5^{(4)}(x) = -332640 * x * (x - 1) * (42 x^4 - 84 x^3 + 56 x^2 - 14 x + 1).
    // At x = 1/2: -x(x - 1) = 1/4, and 16 * (42/16 - 84/8 + 56/4 - 14/2 + 1) = 2,
    // so b_5^{(4)}(1/2) = 332640 * 2 / 64 = 10395, giving reduced ratio 10395 / 1920 = 693 / 128.
    let b5_poly_num: u64 = 42 + 224 + 16 - 168 - 112;
    let b5_half: u64 = 10_395;
    let ratio_num: u64 = 693;
    let ratio_den: u64 = 128;
    if 332_640_u64 * b5_poly_num != b5_half * 64_u64 || b5_half * ratio_den != 1_920_u64 * ratio_num
    {
        return Err(ShockBarrierStokesSplineReject::MarginFailed);
    }

    Ok(FiniteSampleObstructionAudit {
        phi_l1_num,
        phi_l1_den: td2,
        literal_sample_cap_7_halves_certified: true,
        glued_jet_cap_6_certified: true,
        b5_to_taylor_ratio_num: 693,
        b5_to_taylor_ratio_den: 128,
    })
}

/// Verify the exact cubic perturbation coefficient `243 / 134217728 != 0` (conditioned on the
/// external `9 / 8` linear-in-`lambda` stencil contraction of the fixed `5 x 5 x 5` `+++`
/// Record 7 circulation), the `j = 2` repair polynomial fourth-derivative bound `||r^{(4)}||_inf
/// = 120`, and the `(S20)` fourth-derivative recovery bound.
pub fn verify_cubic_perturbation_and_repair(
    params: CubicRepairParams,
) -> Result<CubicRepairAudit, ShockBarrierStokesSplineReject> {
    if params.b_num == 0
        || params.b_den == 0
        || params.b_num > 1_000
        || params.b_den > 1_000
        || params.delta_num == 0
        || params.delta_den == 0
        || params.delta_den > 1_000
        || params.delta_num > (params.delta_den >> 1)
        || params.m0_den == 0
        || params.m0_num > 10_000
        || params.m0_den > 1_000
    {
        return Err(ShockBarrierStokesSplineReject::Domain);
    }

    // 1. Exact cubic coefficient (9/8) * v(1/4) * v(3/4)^2 where v(t) = z(1 - 5 z), z = t(1 - t):
    // At t = 1/4 and t = 3/4: z = 3/16, 1 - 5 z = 1/16, so v = 3/256.
    // (9/8) * (3/256) * (3/256)^2 = (9 * 27) / (8 * 256^3) = 243 / 134217728.
    let z_num: u64 = 3;
    let z_den: u64 = 16;
    let v_num = z_num * (z_den - 5_u64 * z_num);
    let v_den = z_den * z_den;
    let cubic_coeff_num = 9_u64 * v_num * v_num * v_num;
    let cubic_coeff_den = 8_u64 * v_den * v_den * v_den;
    if cubic_coeff_num != 243_u64 || cubic_coeff_den != 134_217_728_u64 {
        return Err(ShockBarrierStokesSplineReject::MarginFailed);
    }

    // 2. Directly derive r^{(4)}(t) from r(t) = (1/2) t^2 (1 - t)^4 (1 + 4 t) and certify
    //    ||r^{(4)}||_inf == 120 on [0, 1] with exact attainment at t = 0:
    //    Step 2a: expand 2 * r(t) = t^2 * (1 - t)^4 * (1 + 4 t) into monomial coefficients two_r[0..8].
    let one_m_t_4: [i64; 5] = [1, -4, 6, -4, 1];
    let lin_1_4t: [i64; 2] = [1, 4];
    let mut prod: [i64; 6] = [0; 6];
    let mut ia = 0_usize;
    while ia < 5 {
        let mut ib = 0_usize;
        while ib < 2 {
            prod[ia + ib] += one_m_t_4[ia] * lin_1_4t[ib];
            ib += 1;
        }
        ia += 1;
    }
    let mut two_r: [i64; 8] = [0; 8];
    let mut ip = 0_usize;
    while ip < 6 {
        two_r[ip + 2] = prod[ip];
        ip += 1;
    }
    //    Step 2b: differentiate two_r four times to obtain 2 * r^{(4)}(t) = sum_{k=0}^3 two_r4[k] t^k.
    let mut two_r4: [i64; 4] = [0; 4];
    let mut dk = 0_usize;
    while dk < 4 {
        let deg = (dk + 4) as i64;
        two_r4[dk] = deg * (deg - 1) * (deg - 2) * (deg - 3) * two_r[dk + 4];
        dk += 1;
    }
    //    Verify exact attainment |r^{(4)}(0)| == 120 (i.e. 2 * r^{(4)}(0) == -240) and
    //    lower bound 2 * (r^{(4)}(t) + 120) = t * (two_r4[1] + two_r4[2] t + two_r4[3] t^2) >= 0
    //    for all t >= 0 via positive leading term and strictly negative quadratic discriminant.
    if two_r4[0] != -240_i64
        || two_r4[3] <= 0_i64
        || two_r4[2] * two_r4[2] >= 4_i64 * two_r4[1] * two_r4[3]
    {
        return Err(ShockBarrierStokesSplineReject::MarginFailed);
    }
    //    Step 2c: derive both half-interval degree-3 Bernstein arrays of p(t) = 2 * (120 - r^{(4)}(t))
    //    directly from two_r4 (scaled by 8 * 3 = 24 so every coefficient is an exact integer):
    //    p(t) = p0 + p1 t + p2 t^2 + p3 t^3.
    let p0 = 240_i64 - two_r4[0];
    let p1 = -two_r4[1];
    let p2 = -two_r4[2];
    let p3 = -two_r4[3];
    //    Left half t = u / 2: 8 * p(u / 2) = 8 p0 + 4 p1 u + 2 p2 u^2 + p3 u^3.
    let l0 = 8_i64 * p0;
    let l1 = 4_i64 * p1;
    let l2 = 2_i64 * p2;
    let l3 = p3;
    let b_left: [i64; 4] = [
        3_i64 * l0,
        3_i64 * l0 + l1,
        3_i64 * l0 + 2_i64 * l1 + l2,
        3_i64 * (l0 + l1 + l2 + l3),
    ];
    //    Right half t = (1 + u) / 2: shift u -> 1 + u in 8 * p(u / 2).
    let r0 = l0 + l1 + l2 + l3;
    let r1 = l1 + 2_i64 * l2 + 3_i64 * l3;
    let r2 = l2 + 3_i64 * l3;
    let r3 = l3;
    let b_right: [i64; 4] = [
        3_i64 * r0,
        3_i64 * r0 + r1,
        3_i64 * r0 + 2_i64 * r1 + r2,
        3_i64 * (r0 + r1 + r2 + r3),
    ];
    let mut i = 0_usize;
    while i < 4 {
        if b_left[i] <= 0 || b_right[i] <= 0 {
            return Err(ShockBarrierStokesSplineReject::MarginFailed);
        }
        i += 1;
    }

    // 3. Exact (S20) bound: M_0 + 120 |b| delta^{-2} + 7920 |b| delta^3.
    // Common denominator = m0_den * b_den * delta_num^2 * delta_den^3.
    let m0_n = params.m0_num as u128;
    let m0_d = params.m0_den as u128;
    let bn = params.b_num as u128;
    let bd = params.b_den as u128;
    let dn = params.delta_num as u128;
    let dd = params.delta_den as u128;
    let dn2 = dn * dn;
    let dn5 = dn2 * dn2 * dn;
    let dd3 = dd * dd * dd;
    let dd5 = dd3 * dd * dd;

    let m4_bound_den = m0_d * bd * dn2 * dd3;
    let term_m0 = m0_n * bd * dn2 * dd3;
    let term_inv = 120_u128 * bn * m0_d * dd5;
    let term_cub = 7_920_u128 * bn * m0_d * dn5;
    let m4_bound_num = term_m0 + term_inv + term_cub;

    Ok(CubicRepairAudit {
        cubic_coeff_num,
        cubic_coeff_den,
        repair_fourth_deriv_120_certified: true,
        m4_bound_num,
        m4_bound_den,
    })
}

/// Compute exact rational `(S22)-(S24)` `W^{4,inf}` compactness bounds and spatial sampling
/// remainder `L_M * delta` (Track 3).
pub fn verify_w4inf_compactness_bounds(
    params: CompactnessParams,
) -> Result<CompactnessAudit, ShockBarrierStokesSplineReject> {
    if params.m_num == 0
        || params.m_den == 0
        || params.m_num > 1_000
        || params.m_den > 1_000
        || params.delta_num == 0
        || params.delta_den == 0
        || params.delta_num > params.delta_den
        || params.delta_den > 1_000
    {
        return Err(ShockBarrierStokesSplineReject::Domain);
    }

    let mn = params.m_num as u128;
    let md = params.m_den as u128;

    // B_1 = 6 + 19 M / 480 = (2880 md + 19 mn) / (480 md)
    let b1_num = 2_880_u128 * md + 19_u128 * mn;
    let b1_den = 480_u128 * md;

    // E_2 = 12 + 13 M / 80 = (960 md + 13 mn) / (80 md)
    let e2_num = 960_u128 * md + 13_u128 * mn;
    let e2_den = 80_u128 * md;

    // Compute L_M = (9 + 14 B_1)(1 + B_1)^2 + 2 (3/2 + 2 B_1) E_2 (1 + B_1)
    //             = (1 + B_1) * [ (9 + 14 B_1)(1 + B_1) + (3 + 4 B_1) E_2 ].
    // Write everything over common denominator b1_den = 480 md (note e2_den * 6 == b1_den):
    //   1 + B_1 = (b1_den + b1_num) / b1_den
    //   9 + 14 B_1 = (9 b1_den + 14 b1_num) / b1_den
    //   3 + 4 B_1 = (3 b1_den + 4 b1_num) / b1_den
    //   E_2 = (6 e2_num) / b1_den
    // Thus L_M = [(b1_den + b1_num) * ((9 b1_den + 14 b1_num)(b1_den + b1_num) + (3 b1_den + 4 b1_num)(6 e2_num))] / b1_den^3.
    let one_p_b1 = b1_den + b1_num;
    let f1 = 9_u128 * b1_den + 14_u128 * b1_num;
    let f2 = 3_u128 * b1_den + 4_u128 * b1_num;
    let e2_scaled = 6_u128 * e2_num;
    let prod1 = match f1.checked_mul(one_p_b1) {
        Some(v) => v,
        None => return Err(ShockBarrierStokesSplineReject::Overflow),
    };
    let prod2 = match f2.checked_mul(e2_scaled) {
        Some(v) => v,
        None => return Err(ShockBarrierStokesSplineReject::Overflow),
    };
    let inner = match prod1.checked_add(prod2) {
        Some(v) => v,
        None => return Err(ShockBarrierStokesSplineReject::Overflow),
    };
    let lm_num = match one_p_b1.checked_mul(inner) {
        Some(v) => v,
        None => return Err(ShockBarrierStokesSplineReject::Overflow),
    };
    let b1_den2 = match b1_den.checked_mul(b1_den) {
        Some(v) => v,
        None => return Err(ShockBarrierStokesSplineReject::Overflow),
    };
    let b1_den3 = match b1_den2.checked_mul(b1_den) {
        Some(v) => v,
        None => return Err(ShockBarrierStokesSplineReject::Overflow),
    };
    let rem_num = match lm_num.checked_mul(params.delta_num as u128) {
        Some(v) => v,
        None => return Err(ShockBarrierStokesSplineReject::Overflow),
    };
    let rem_den = match b1_den3.checked_mul(params.delta_den as u128) {
        Some(v) => v,
        None => return Err(ShockBarrierStokesSplineReject::Overflow),
    };

    Ok(CompactnessAudit {
        b1_num,
        b1_den,
        e2_num,
        e2_den,
        rem_num,
        rem_den,
    })
}

/// Verify `(S13)-(S14)` exact primal-dual optimality for a `5 x 5 x 5`
/// conducting-box circulation (`125` cells, `300` interior faces in the baseline's canonical ordering):
/// - Every face obeys `-1 <= f_e <= 1`;
/// - All `125` cell divergences `(D f)_v` vanish identically;
/// - Exact primal objective `a^T f` equals exact dual `ell_1` sum `sum_e |a_e - (D^T pi)_e|`.
pub fn verify_conducting_box_circulation_duality(
    params: CirculationDualParams<'_>,
) -> Result<CirculationDualAudit, ShockBarrierStokesSplineReject> {
    if params.cost_den == 0 {
        return Err(ShockBarrierStokesSplineReject::Domain);
    }

    let mut cell_div = [0_i32; CELL_COUNT_5X5X5];
    let mut primal_num = 0_i128;
    let mut dual_num = 0_i128;
    let mut nonzero_face_count = 0_u32;

    let mut edge_idx = 0_usize;
    let mut d = 0_usize;
    while d < 3 {
        let i_start = if d == 0 { 1_usize } else { 0_usize };
        let mut i = i_start;
        while i < 5 {
            let j_start = if d == 1 { 1_usize } else { 0_usize };
            let mut j = j_start;
            while j < 5 {
                let k_start = if d == 2 { 1_usize } else { 0_usize };
                let mut k = k_start;
                while k < 5 {
                    let f = params.flow[edge_idx];
                    if f < -1 || f > 1 {
                        return Err(ShockBarrierStokesSplineReject::Domain);
                    }
                    if f != 0 {
                        nonzero_face_count += 1;
                    }

                    let ti = if d == 0 { i - 1 } else { i };
                    let tj = if d == 1 { j - 1 } else { j };
                    let tk = if d == 2 { k - 1 } else { k };
                    let tail_cell = ti * 25 + tj * 5 + tk;
                    let head_cell = i * 25 + j * 5 + k;

                    cell_div[tail_cell] += f as i32;
                    cell_div[head_cell] -= f as i32;

                    let c = params.cost_num[edge_idx] as i128;
                    primal_num = match primal_num.checked_add(c * (f as i128)) {
                        Some(v) => v,
                        None => return Err(ShockBarrierStokesSplineReject::Overflow),
                    };

                    let pi_tail = params.potential_num[tail_cell] as i128;
                    let pi_head = params.potential_num[head_cell] as i128;
                    let reduced = match c.checked_sub(pi_tail - pi_head) {
                        Some(v) => v,
                        None => return Err(ShockBarrierStokesSplineReject::Overflow),
                    };
                    let reduced_abs = match reduced.checked_abs() {
                        Some(v) => v,
                        None => return Err(ShockBarrierStokesSplineReject::Overflow),
                    };
                    dual_num = match dual_num.checked_add(reduced_abs) {
                        Some(v) => v,
                        None => return Err(ShockBarrierStokesSplineReject::Overflow),
                    };

                    edge_idx += 1;
                    k += 1;
                }
                j += 1;
            }
            i += 1;
        }
        d += 1;
    }

    if edge_idx != FACE_COUNT_5X5X5 {
        return Err(ShockBarrierStokesSplineReject::MarginFailed);
    }

    let mut c_idx = 0_usize;
    while c_idx < CELL_COUNT_5X5X5 {
        if cell_div[c_idx] != 0 {
            return Err(ShockBarrierStokesSplineReject::MarginFailed);
        }
        c_idx += 1;
    }

    if primal_num != dual_num {
        return Err(ShockBarrierStokesSplineReject::MarginFailed);
    }

    Ok(CirculationDualAudit {
        exact_objective_num: primal_num,
        cost_den: params.cost_den,
        nonzero_face_count,
    })
}
