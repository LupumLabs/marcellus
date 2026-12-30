//! Core-only, loop-free, overflow-free arithmetic verifiers for:
//! 1. All-even-dimension (`2m`) RMS two-frequency and single-frequency KYP refutation barriers.
//! 2. Exact `4 x 4` rational skew-eigenpair `7 / 12` spectral-weight KYP refutation.
//! 3. Parabolic corner Stokes inf-sup majorants (`1/69`, `1/73`, `1/92`, 3D edge collapse) and
//!    sharpened octree Fortin budget verification (`C_R + sqrt(536 C_A^2 + 67 (1 + C_R)^2)`).
//! 4. Sonic compatibility strict monotonicity, non-symmetric conducting-box coercivity (`135/16`),
//!    and exact degree-12 mask unit integral verification.
//! 5. Scale-free local verification of coordinate-diagonal dyadic-rescaled `2 x 2` period-5 Stein
//!    certificates `N_j = D_j M_j D_j` with `O(1)` mantissa bit-width.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocation, zero `unsafe`,
//! explicit parameter caps preventing integer overflow in every `i128`/`u128`/`U256` expression.

use crate::exact_limbs::{u256_add, u256_from_u128, u256_mul_u64, u256_mul_u128_exact};

/// Maximum supported block dimension `m` (representing `2m x 2m` KYP operators).
pub const MAX_KYP_BLOCK_DIM: u32 = 1024;
/// Maximum Frobenius-norm-squared numerator `||M_hat||_F^2` for RMS KYP barrier checks.
pub const MAX_KYP_FROB_SQ_NUM: u64 = 1_000_000_000;
/// Maximum rational scale or frequency numerator/denominator for RMS KYP barrier checks.
pub const MAX_KYP_SCALE: u32 = 100_000;
/// Maximum absolute entry magnitude for `4 x 4` skew-symmetric eigenweight checks.
pub const MAX_EIGENWEIGHT_ENTRY: i64 = 10_000;
/// Maximum denominator for `4 x 4` rational eigenpair checks.
pub const MAX_EIGENWEIGHT_DEN: u32 = 10_000;
/// Maximum rational numerator or denominator for parabolic corner and octree Fortin checks.
pub const MAX_STOKES_RAT: u64 = 10_000_000;
/// Maximum rational numerator or denominator for sonic and conducting-box coercivity checks.
pub const MAX_SONIC_BOX_RAT: u64 = 100_000;
/// Maximum absolute coefficient numerator for the degree-12 conducting-box mask integral check.
pub const MAX_MASK12_NUM: i64 = 1_000_000_000;
/// Maximum coefficient denominator for the degree-12 conducting-box mask integral check.
pub const MAX_MASK12_DEN: u64 = 100_000_000;
/// Maximum absolute entry magnitude for `2 x 2` propagator numerators `A_j`.
pub const MAX_DYADIC_A_ENTRY: i64 = 1_000;
/// Maximum propagator denominator `d_j` in dyadic-rescaled Stein certificates.
pub const MAX_DYADIC_DEN: u32 = 1_000;
/// Maximum absolute entry magnitude for `2 x 2` mantissa matrices `M_j`.
pub const MAX_DYADIC_MANTISSA: i64 = 1_000_000;
/// Maximum allowed absolute exponent jump `|e_{j+1,r} - e_{j,c}|` across any active nonzero entry.
pub const MAX_DYADIC_JUMP: u32 = 4;

/// A `2 x 2` integer matrix in row-major order.
pub type Mat2 = [[i64; 2]; 2];
/// A `4 x 4` integer matrix in row-major order.
pub type Mat4 = [[i64; 4]; 4];
/// A `4`-component integer vector.
pub type Vec4 = [i64; 4];

/// Low-level rejection reason returned by `core`-only kernel verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UniversalRmsKypCornerSteinReject {
    /// Positivity, ordering, symmetry, skew-symmetry, or documented parameter cap failed.
    Domain,
    /// Algebraic identity, strict positivity, or certificate inequality failed.
    CertificateFailed,
}

/// Exact rational parameters for the universal all-even-dimension (`2m`) RMS KYP barrier check.
///
/// Represents off-diagonal block Frobenius norm squared `||M||_F^2 = m_frob_sq_num / q_m^2`,
/// frequency probe(s) `W = w_num / q_w` and `V = v_num / q_w` (`0 < W <= V`), and KYP target
/// `t = t_num / t_den in (1, 4/3)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UniversalRmsKypParams {
    /// Half-dimension `m >= 1` of the `2m x 2m` block skew-symmetric operator `S`.
    pub block_dim: u32,
    /// Nonnegative integer numerator of `||M_hat||_F^2 = q_m^2 * ||M||_F^2`.
    pub m_frob_sq_num: u64,
    /// Positive scale denominator `q_m` of the off-diagonal block `M = M_hat / q_m`.
    pub q_m: u32,
    /// Positive numerator of the lower frequency `W = w_num / q_w`.
    pub w_num: u32,
    /// Positive numerator of the upper frequency `V = v_num / q_w` (`v_num >= w_num`).
    pub v_num: u32,
    /// Common positive frequency denominator `q_w`.
    pub q_w: u32,
    /// Numerator of KYP target `t = t_num / t_den` satisfying `1 < t < 4/3`.
    pub t_num: u32,
    /// Positive denominator of KYP target `t = t_num / t_den`.
    pub t_den: u32,
}

/// Exact audit outcome for [`verify_universal_rms_kyp_barrier`](super::verify_universal_rms_kyp_barrier).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UniversalRmsKypAudit {
    /// Whether `128 * (||M||_F^2 / m) * W^2 <= 147`, refuting KYP feasibility at `W` for all
    /// symmetric `C` and all skew `S` with this off-diagonal Frobenius norm.
    pub single_freq_onset_refuted: bool,
    /// Whether `V / W >= 7 / 5`, refuting joint `(W, V)` KYP feasibility for all `M, S, C`.
    pub ratio_cap_refuted: bool,
    /// Whether `V > W` and either `V / W >= 7 / 5` or
    /// `64 * (||M||_F^2 / m) * W^2 * (V / W) * (7 - 5 * (V / W)) <= 147`, refuting joint `(W, V)`
    /// KYP feasibility for the fixed-coefficient lifted pencil (`B = diag(2 I_m, (1/2) I_m)`,
    /// `D = diag(0_m, -I_m)`). Always `false` when `V == W`.
    pub two_freq_barrier_refuted: bool,
    /// Exact integer value `128 * m_frob_sq_num * w_num^2`.
    pub single_freq_lhs: u128,
    /// Exact integer threshold `147 * m * q_m^2 * q_w^2`.
    pub threshold_rhs: u128,
}

/// Verify the universal all-even-dimension (`2m`) RMS single-frequency and two-frequency KYP
/// refutation barriers in exact division-free `u128` arithmetic.
pub fn verify_universal_rms_kyp_barrier(
    p: UniversalRmsKypParams,
) -> Result<UniversalRmsKypAudit, UniversalRmsKypCornerSteinReject> {
    if p.block_dim == 0
        || p.block_dim > MAX_KYP_BLOCK_DIM
        || p.m_frob_sq_num > MAX_KYP_FROB_SQ_NUM
        || p.q_m == 0
        || p.q_m > MAX_KYP_SCALE
        || p.w_num == 0
        || p.w_num > MAX_KYP_SCALE
        || p.v_num < p.w_num
        || p.v_num > MAX_KYP_SCALE
        || p.q_w == 0
        || p.q_w > MAX_KYP_SCALE
        || p.t_den == 0
        || p.t_den > MAX_KYP_SCALE
        || p.t_num <= p.t_den
        || p.t_num > MAX_KYP_SCALE
    {
        return Err(UniversalRmsKypCornerSteinReject::Domain);
    }
    // Enforce t < 4 / 3 strictly: 3 * t_num < 4 * t_den (<= 4e5, no overflow in u64).
    if 3u64 * u64::from(p.t_num) >= 4u64 * u64::from(p.t_den) {
        return Err(UniversalRmsKypCornerSteinReject::Domain);
    }

    let m = u128::from(p.block_dim);
    let mf2 = u128::from(p.m_frob_sq_num);
    let q_m = u128::from(p.q_m);
    let w = u128::from(p.w_num);
    let v = u128::from(p.v_num);
    let q_w = u128::from(p.q_w);

    // Overflow check:
    //   single_freq_lhs <= 128 * 1e9 * 1e10 = 1.28e21 < 3.4e38 (u128::MAX).
    //   threshold_rhs <= 147 * 1024 * 1e10 * 1e10 = 1.51e25 < u128::MAX.
    let single_freq_lhs = 128u128 * mf2 * w * w;
    let threshold_rhs = 147u128 * m * q_m * q_m * q_w * q_w;
    let single_freq_onset_refuted = single_freq_lhs <= threshold_rhs;

    let ratio_cap_refuted = 5u128 * v >= 7u128 * w;
    let two_freq_barrier_refuted = if p.v_num == p.w_num {
        false
    } else if ratio_cap_refuted {
        true
    } else {
        // 7 * w > 5 * v > 0; check 64 * mf2 * v * (7 * w - 5 * v) <= 147 * m * q_m^2 * q_w^2.
        // Max LHS <= 64 * 1e9 * 1e5 * 7e5 = 4.48e21 < u128::MAX.
        let gap = 7u128 * w - 5u128 * v;
        let two_freq_lhs = 64u128 * mf2 * v * gap;
        two_freq_lhs <= threshold_rhs
    };

    Ok(UniversalRmsKypAudit {
        single_freq_onset_refuted,
        ratio_cap_refuted,
        two_freq_barrier_refuted,
        single_freq_lhs,
        threshold_rhs,
    })
}

/// Exact integer witness for the `4 x 4` (`m = 2`) `7 / 12` skew-eigenpair KYP refutation.
///
/// Certifies `S_hat^T = -S_hat`, rational eigenpair `S (a + i b) = i (lam_num / lam_den) (a + i b)`
/// for `S = S_hat / q_s` (`lam_den * S_hat a = -q_s * lam_num * b` and
/// `lam_den * S_hat b = q_s * lam_num * a`), `(a, b) != (0, 0)`, and upper-block weight
/// `12 * (||P_1 a||^2 + ||P_1 b||^2) >= 7 * (||a||^2 + ||b||^2)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SkewEigenweightParams {
    /// Skew-symmetric `4 x 4` integer generator numerator `S_hat`.
    pub s_hat: Mat4,
    /// Positive denominator `q_s` of `S = S_hat / q_s`.
    pub q_s: u32,
    /// Real part `a` of the nonzero complex eigenvector `v = a + i b`.
    pub eig_a: Vec4,
    /// Imaginary part `b` of the nonzero complex eigenvector `v = a + i b`.
    pub eig_b: Vec4,
    /// Eigenvalue numerator `lam_num` (representing `i * lam_num / lam_den`).
    pub lam_num: i64,
    /// Positive eigenvalue denominator `lam_den`.
    pub lam_den: u32,
}

/// Exact audit outcome for [`verify_skew_eigenweight_kyp_refutation`](super::verify_skew_eigenweight_kyp_refutation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SkewEigenweightAudit {
    /// Exact integer value `||P_1 a||^2 + ||P_1 b||^2`.
    pub upper_energy: u128,
    /// Exact integer value `||a||^2 + ||b||^2`.
    pub total_energy: u128,
    /// Whether `12 * upper_energy >= 7 * total_energy`, unconditionally refuting KYP feasibility
    /// at every `omega in R`, every symmetric `C`, and every `t in (1, 4/3)`.
    pub all_omega_kyp_refuted: bool,
}

fn mat4_entry_in_cap(m: &Mat4, cap: i64) -> bool {
    m[0][0].unsigned_abs() <= cap as u64
        && m[0][1].unsigned_abs() <= cap as u64
        && m[0][2].unsigned_abs() <= cap as u64
        && m[0][3].unsigned_abs() <= cap as u64
        && m[1][0].unsigned_abs() <= cap as u64
        && m[1][1].unsigned_abs() <= cap as u64
        && m[1][2].unsigned_abs() <= cap as u64
        && m[1][3].unsigned_abs() <= cap as u64
        && m[2][0].unsigned_abs() <= cap as u64
        && m[2][1].unsigned_abs() <= cap as u64
        && m[2][2].unsigned_abs() <= cap as u64
        && m[2][3].unsigned_abs() <= cap as u64
        && m[3][0].unsigned_abs() <= cap as u64
        && m[3][1].unsigned_abs() <= cap as u64
        && m[3][2].unsigned_abs() <= cap as u64
        && m[3][3].unsigned_abs() <= cap as u64
}

fn vec4_in_cap(v: &Vec4, cap: i64) -> bool {
    v[0].unsigned_abs() <= cap as u64
        && v[1].unsigned_abs() <= cap as u64
        && v[2].unsigned_abs() <= cap as u64
        && v[3].unsigned_abs() <= cap as u64
}

fn mat4_is_skew(s: &Mat4) -> bool {
    s[0][0] == 0
        && s[1][1] == 0
        && s[2][2] == 0
        && s[3][3] == 0
        && s[0][1] == -s[1][0]
        && s[0][2] == -s[2][0]
        && s[0][3] == -s[3][0]
        && s[1][2] == -s[2][1]
        && s[1][3] == -s[3][1]
        && s[2][3] == -s[3][2]
}

fn mat4_mul_vec4_i128(m: &Mat4, v: &Vec4) -> [i128; 4] {
    [
        i128::from(m[0][0]) * i128::from(v[0])
            + i128::from(m[0][1]) * i128::from(v[1])
            + i128::from(m[0][2]) * i128::from(v[2])
            + i128::from(m[0][3]) * i128::from(v[3]),
        i128::from(m[1][0]) * i128::from(v[0])
            + i128::from(m[1][1]) * i128::from(v[1])
            + i128::from(m[1][2]) * i128::from(v[2])
            + i128::from(m[1][3]) * i128::from(v[3]),
        i128::from(m[2][0]) * i128::from(v[0])
            + i128::from(m[2][1]) * i128::from(v[1])
            + i128::from(m[2][2]) * i128::from(v[2])
            + i128::from(m[2][3]) * i128::from(v[3]),
        i128::from(m[3][0]) * i128::from(v[0])
            + i128::from(m[3][1]) * i128::from(v[1])
            + i128::from(m[3][2]) * i128::from(v[2])
            + i128::from(m[3][3]) * i128::from(v[3]),
    ]
}

/// Verify an exact `4 x 4` rational skew-eigenpair witness and evaluate the `7 / 12` upper-block
/// spectral-weight KYP refutation criterion (`kyp_all_dim_spectral_weight_necessity`).
pub fn verify_skew_eigenweight_kyp_refutation(
    p: SkewEigenweightParams,
) -> Result<SkewEigenweightAudit, UniversalRmsKypCornerSteinReject> {
    if p.q_s == 0
        || p.q_s > MAX_EIGENWEIGHT_DEN
        || p.lam_den == 0
        || p.lam_den > MAX_EIGENWEIGHT_DEN
        || p.lam_num.unsigned_abs() > MAX_EIGENWEIGHT_ENTRY as u64
        || !mat4_entry_in_cap(&p.s_hat, MAX_EIGENWEIGHT_ENTRY)
        || !vec4_in_cap(&p.eig_a, MAX_EIGENWEIGHT_ENTRY)
        || !vec4_in_cap(&p.eig_b, MAX_EIGENWEIGHT_ENTRY)
        || !mat4_is_skew(&p.s_hat)
    {
        return Err(UniversalRmsKypCornerSteinReject::Domain);
    }

    let upper_energy = u128::from(p.eig_a[0].unsigned_abs())
        * u128::from(p.eig_a[0].unsigned_abs())
        + u128::from(p.eig_a[1].unsigned_abs()) * u128::from(p.eig_a[1].unsigned_abs())
        + u128::from(p.eig_b[0].unsigned_abs()) * u128::from(p.eig_b[0].unsigned_abs())
        + u128::from(p.eig_b[1].unsigned_abs()) * u128::from(p.eig_b[1].unsigned_abs());
    let lower_energy = u128::from(p.eig_a[2].unsigned_abs())
        * u128::from(p.eig_a[2].unsigned_abs())
        + u128::from(p.eig_a[3].unsigned_abs()) * u128::from(p.eig_a[3].unsigned_abs())
        + u128::from(p.eig_b[2].unsigned_abs()) * u128::from(p.eig_b[2].unsigned_abs())
        + u128::from(p.eig_b[3].unsigned_abs()) * u128::from(p.eig_b[3].unsigned_abs());
    let total_energy = upper_energy + lower_energy;
    if total_energy == 0 {
        return Err(UniversalRmsKypCornerSteinReject::Domain);
    }

    // Verify lam_den * (S_hat * a) = -(q_s * lam_num) * b and lam_den * (S_hat * b) = (q_s * lam_num) * a.
    // Max magnitude: 1e4 * (4 * 1e4 * 1e4) = 4e12 << i128::MAX.
    let sa = mat4_mul_vec4_i128(&p.s_hat, &p.eig_a);
    let sb = mat4_mul_vec4_i128(&p.s_hat, &p.eig_b);
    let ld = i128::from(p.lam_den);
    let ql = i128::from(p.q_s) * i128::from(p.lam_num);

    let eq_a = ld * sa[0] == -ql * i128::from(p.eig_b[0])
        && ld * sa[1] == -ql * i128::from(p.eig_b[1])
        && ld * sa[2] == -ql * i128::from(p.eig_b[2])
        && ld * sa[3] == -ql * i128::from(p.eig_b[3]);
    let eq_b = ld * sb[0] == ql * i128::from(p.eig_a[0])
        && ld * sb[1] == ql * i128::from(p.eig_a[1])
        && ld * sb[2] == ql * i128::from(p.eig_a[2])
        && ld * sb[3] == ql * i128::from(p.eig_a[3]);
    if !eq_a || !eq_b {
        return Err(UniversalRmsKypCornerSteinReject::CertificateFailed);
    }

    let all_omega_kyp_refuted = 12u128 * upper_energy >= 7u128 * total_energy;
    Ok(SkewEigenweightAudit {
        upper_energy,
        total_energy,
        all_omega_kyp_refuted,
    })
}

/// Exact rational parameters for anisotropic parabolic corner Stokes regimes and the sharpened
/// octree Fortin budget `C_R + sqrt(536 * C_A^2 + 67 * (1 + C_R)^2) <= cap`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParabolicCornerOctreeFortinParams {
    /// Positive rational `a = a_num / corner_den` (finest boundary-layer cell width).
    pub a_num: u64,
    /// Positive rational `b = b_num / corner_den` (intermediate layer width).
    pub b_num: u64,
    /// Positive rational `c = c_num / corner_den` (coarsest 3D layer width, set `= corner_den` in 2D).
    pub c_num: u64,
    /// Common positive denominator for `(a, b, c)`.
    pub corner_den: u64,
    /// Nonnegative quasi-interpolant H1 stability numerator `C_R = c_r_num / fortin_den`.
    pub c_r_num: u64,
    /// Nonnegative quasi-interpolant L2 approximation numerator `C_A = c_a_num / fortin_den`.
    pub c_a_num: u64,
    /// Positive target Fortin cap `cap = cap_num / fortin_den`.
    pub cap_num: u64,
    /// Common positive denominator for `(C_R, C_A, cap)`.
    pub fortin_den: u64,
}

/// Exact audit outcome for [`verify_parabolic_corner_and_sharpened_octree_fortin`](super::verify_parabolic_corner_and_sharpened_octree_fortin).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParabolicCornerOctreeFortinAudit {
    /// Whether `0 < a <= b^2` and `b <= 1 / 2`, certifying 2D parabolic `beta_h >= 1/69` and
    /// 3D extruded `beta_h >= 1/73`.
    pub parabolic_2d_and_extruded_3d_certified: bool,
    /// Whether `0 < a <= b^2`, `0 < b <= c^2`, and `c <= 1 / 2`, certifying 3D hierarchical
    /// `beta_h >= 1/92`.
    pub hierarchical_3d_certified: bool,
    /// Exact integer LHS `536 * c_a_num^2 + 67 * (fortin_den + c_r_num)^2` of the sharpened
    /// octree Fortin radicand.
    pub sharpened_radicand_scaled: u128,
    /// Exact integer RHS `(cap_num - c_r_num)^2` (0 if `cap_num <= c_r_num`).
    pub cap_margin_sq_scaled: u128,
    /// Whether `C_R + sqrt(536 C_A^2 + 67 (1 + C_R)^2) <= cap` holds (inclusive) in exact arithmetic.
    pub sharpened_fortin_under_cap: bool,
    /// Whether the sharpened octree Fortin bound strictly beats `150` (`C_0 < 150`).
    pub sharpened_fortin_under_150: bool,
}

/// Verify anisotropic parabolic corner scaling regimes (`1/69`, `1/73`, `1/92`) and the 9x-12x
/// sharpened octree Fortin budget `C_R + sqrt(536 C_A^2 + 67 (1 + C_R)^2) <= cap`.
pub fn verify_parabolic_corner_and_sharpened_octree_fortin(
    p: ParabolicCornerOctreeFortinParams,
) -> Result<ParabolicCornerOctreeFortinAudit, UniversalRmsKypCornerSteinReject> {
    if p.corner_den == 0
        || p.corner_den > MAX_STOKES_RAT
        || p.a_num == 0
        || p.a_num > p.corner_den
        || p.b_num == 0
        || p.b_num > p.corner_den
        || p.c_num == 0
        || p.c_num > p.corner_den
        || p.fortin_den == 0
        || p.fortin_den > MAX_STOKES_RAT
        || p.c_r_num > MAX_STOKES_RAT
        || p.c_a_num > MAX_STOKES_RAT
        || p.cap_num == 0
        || p.cap_num > MAX_STOKES_RAT
    {
        return Err(UniversalRmsKypCornerSteinReject::Domain);
    }

    let a = u128::from(p.a_num);
    let b = u128::from(p.b_num);
    let c = u128::from(p.c_num);
    let d = u128::from(p.corner_den);

    // a <= b^2 <=> a_num * corner_den <= b_num^2; b <= 1/2 <=> 2 * b_num <= corner_den.
    // Max product <= 1e14 << u128::MAX.
    let a_le_b2 = a * d <= b * b;
    let b_le_half = 2u128 * b <= d;
    let b_le_c2 = b * d <= c * c;
    let c_le_half = 2u128 * c <= d;

    let parabolic_2d_and_extruded_3d_certified = a_le_b2 && b_le_half;
    let hierarchical_3d_certified = a_le_b2 && b_le_c2 && c_le_half;

    let cr = u128::from(p.c_r_num);
    let ca = u128::from(p.c_a_num);
    let cap = u128::from(p.cap_num);
    let fd = u128::from(p.fortin_den);

    // Max radicand <= 536 * 1e14 + 67 * (2e7)^2 = 8.04e16 << u128::MAX.
    let one_plus_cr = fd + cr;
    let sharpened_radicand_scaled = 536u128 * ca * ca + 67u128 * one_plus_cr * one_plus_cr;

    let (cap_margin_sq_scaled, sharpened_fortin_under_cap) = if cap >= cr {
        let margin = cap - cr;
        let margin_sq = margin * margin;
        (margin_sq, sharpened_radicand_scaled <= margin_sq)
    } else {
        (0u128, false)
    };

    let target_150 = 150u128 * fd;
    let sharpened_fortin_under_150 = if target_150 > cr {
        let m150 = target_150 - cr;
        sharpened_radicand_scaled < m150 * m150
    } else {
        false
    };

    Ok(ParabolicCornerOctreeFortinAudit {
        parabolic_2d_and_extruded_3d_certified,
        hierarchical_3d_certified,
        sharpened_radicand_scaled,
        cap_margin_sq_scaled,
        sharpened_fortin_under_cap,
        sharpened_fortin_under_150,
    })
}

/// Exact integer parameters for sonic compatibility monotonicity, non-symmetric conducting-box
/// coercivity (`135/16`), and the degree-12 mask unit-integral identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SonicAndBoxMask12Params {
    /// Positive sonic parameter numerator `k = k_num / k_den`.
    pub k_num: u64,
    /// Positive sonic parameter denominator `k_den`.
    pub k_den: u64,
    /// Sonic coordinate numerator `t = t_num / t_den in (0, 1)`.
    pub t_num: u64,
    /// Sonic coordinate denominator `t_den` (`0 < t_num < t_den`).
    pub t_den: u64,
    /// Conducting-box peak ratio `W = w_peak_num / w_peak_den > 1`.
    pub w_peak_num: u64,
    /// Conducting-box peak ratio denominator `w_peak_den` (`w_peak_num > w_peak_den > 0`).
    pub w_peak_den: u64,
    /// Numerators of the 6 basis coefficients `c_1..c_6` in `w(t) = sum_{j=1}^6 (c_j) (t(1-t))^j`.
    pub mask_nums: [i64; 6],
    /// Positive denominators of the 6 basis coefficients `c_1..c_6`.
    pub mask_dens: [u64; 6],
}

/// Exact audit outcome for [`verify_sonic_monotone_and_box_mask12`](super::verify_sonic_monotone_and_box_mask12).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SonicAndBoxMask12Audit {
    /// Exact strictly positive numerator `3 * (k_num * (t_den - t_num)^2 + k_num * t_den^2 + 7 * k_den * t_num^2)`.
    pub sonic_deriv_numerator: u128,
    /// Exact nonnegative coercivity surplus numerator `5 * (2 W_num - 3 W_den)^2 * (W_num + 3 W_den)`
    /// certifying `(5/4) W^3 / (W - 1) >= 135 / 16`.
    pub box_coercivity_surplus_num: u128,
    /// Exact whether `int_0^1 sum_{j=1}^6 (mask_nums[j-1] / mask_dens[j-1]) (t(1-t))^j dt == 1`.
    pub mask12_unit_integral_exact: bool,
}

/// Verify exact sonic compatibility derivative positivity, non-symmetric conducting-box coercivity
/// (`135 / 16`), and the exact unit integral `int_0^1 w_12(t) dt = 1` of a degree-12 mask in the
/// symmetric `z = t (1 - t)` basis using exact division-free `U256` arithmetic over the full
/// published [`MAX_MASK12_NUM`] / [`MAX_MASK12_DEN`] domain.
pub fn verify_sonic_monotone_and_box_mask12(
    p: SonicAndBoxMask12Params,
) -> Result<SonicAndBoxMask12Audit, UniversalRmsKypCornerSteinReject> {
    if p.k_num == 0
        || p.k_num > MAX_SONIC_BOX_RAT
        || p.k_den == 0
        || p.k_den > MAX_SONIC_BOX_RAT
        || p.t_den == 0
        || p.t_den > MAX_SONIC_BOX_RAT
        || p.t_num == 0
        || p.t_num >= p.t_den
        || p.w_peak_den == 0
        || p.w_peak_den > MAX_SONIC_BOX_RAT
        || p.w_peak_num <= p.w_peak_den
        || p.w_peak_num > MAX_SONIC_BOX_RAT
    {
        return Err(UniversalRmsKypCornerSteinReject::Domain);
    }

    let valid_mask_caps = p.mask_dens[0] > 0
        && p.mask_dens[0] <= MAX_MASK12_DEN
        && p.mask_dens[1] > 0
        && p.mask_dens[1] <= MAX_MASK12_DEN
        && p.mask_dens[2] > 0
        && p.mask_dens[2] <= MAX_MASK12_DEN
        && p.mask_dens[3] > 0
        && p.mask_dens[3] <= MAX_MASK12_DEN
        && p.mask_dens[4] > 0
        && p.mask_dens[4] <= MAX_MASK12_DEN
        && p.mask_dens[5] > 0
        && p.mask_dens[5] <= MAX_MASK12_DEN
        && p.mask_nums[0].unsigned_abs() <= MAX_MASK12_NUM as u64
        && p.mask_nums[1].unsigned_abs() <= MAX_MASK12_NUM as u64
        && p.mask_nums[2].unsigned_abs() <= MAX_MASK12_NUM as u64
        && p.mask_nums[3].unsigned_abs() <= MAX_MASK12_NUM as u64
        && p.mask_nums[4].unsigned_abs() <= MAX_MASK12_NUM as u64
        && p.mask_nums[5].unsigned_abs() <= MAX_MASK12_NUM as u64;
    if !valid_mask_caps {
        return Err(UniversalRmsKypCornerSteinReject::Domain);
    }

    // Sonic derivative numerator: 3 * (k_num * (t_den - t_num)^2 + k_num * t_den^2 + 7 * k_den * t_num^2).
    // Max <= 3 * (1e5 * 1e10 + 1e5 * 1e10 + 7e5 * 1e10) = 2.7e16 << u128::MAX.
    let kn = u128::from(p.k_num);
    let kd = u128::from(p.k_den);
    let tn = u128::from(p.t_num);
    let td = u128::from(p.t_den);
    let t_rem = td - tn;
    let sonic_deriv_numerator = 3u128 * (kn * t_rem * t_rem + kn * td * td + 7u128 * kd * tn * tn);

    // Non-symmetric conducting-box coercivity surplus:
    //   16 * (5/4) * W^3 - 135 * (W - 1) = 5 * (2 W - 3)^2 * (W + 3) >= 0.
    // Scaled by w_peak_den^3:
    //   20 * wn^3 - 135 * (wn - wd) * wd^2 == 5 * (2 wn - 3 wd)^2 * (wn + 3 wd).
    let wn = u128::from(p.w_peak_num);
    let wd = u128::from(p.w_peak_den);
    let diff_abs = (2u128 * wn).abs_diff(3u128 * wd);
    let box_coercivity_surplus_num = 5u128 * diff_abs * diff_abs * (wn + 3u128 * wd);
    let lhs_coerc = 20u128 * wn * wn * wn;
    let rhs_coerc = 135u128 * (wn - wd) * wd * wd + box_coercivity_surplus_num;
    if lhs_coerc != rhs_coerc {
        return Err(UniversalRmsKypCornerSteinReject::CertificateFailed);
    }

    // Exact unit integral of sum_{j=1}^6 (mask_nums[j-1] / mask_dens[j-1]) * (t(1-t))^j over [0, 1].
    // Exact Beta integrals int_0^1 (t(1-t))^j dt = 1 / BETA_DENS[j-1]:
    //   j = 1..6 -> 1/6, 1/30, 1/140, 1/630, 1/2772, 1/12012.
    // Using common Beta LCM 180_180 = lcm(6, 30, 140, 630, 2772, 12012):
    //   180_180 / BETA_DENS = [30030, 6006, 1287, 286, 65, 15].
    // Over the entire published cap (|mask_nums[i]| <= 10^9, 1 <= mask_dens[i] <= 10^8):
    //   common_den = 180_180 * prod_i mask_dens[i] <= 1.8018e53 < 2^177 << 2^256;
    //   each |term_i| <= 10^9 * 30_030 * 10^40 = 3.003e53 < 2^178;
    //   sum of all 6 |term_i| <= 1.8018e54 < 2^181 << 2^256.
    const BETA_LCM: u64 = 180_180;
    const BETA_MULTS: [u128; 6] = [30_030, 6_006, 1_287, 286, 65, 15];

    let d0 = u128::from(p.mask_dens[0]);
    let d1 = u128::from(p.mask_dens[1]);
    let d2 = u128::from(p.mask_dens[2]);
    let d3 = u128::from(p.mask_dens[3]);
    let d4 = u128::from(p.mask_dens[4]);
    let d5 = u128::from(p.mask_dens[5]);

    let p012 = d0 * d1 * d2; // <= 1e24 < u128::MAX
    let p345 = d3 * d4 * d5; // <= 1e24 < u128::MAX
    let prod_all = u256_mul_u128_exact(p012, p345);
    let common_den =
        u256_mul_u64(prod_all, BETA_LCM).ok_or(UniversalRmsKypCornerSteinReject::Domain)?;

    let scales = [
        u256_mul_u128_exact(p345, BETA_MULTS[0] * d1 * d2),
        u256_mul_u128_exact(p345, BETA_MULTS[1] * d0 * d2),
        u256_mul_u128_exact(p345, BETA_MULTS[2] * d0 * d1),
        u256_mul_u128_exact(p012, BETA_MULTS[3] * d4 * d5),
        u256_mul_u128_exact(p012, BETA_MULTS[4] * d3 * d5),
        u256_mul_u128_exact(p012, BETA_MULTS[5] * d3 * d4),
    ];

    let mut pos_sum = u256_from_u128(0);
    let mut neg_sum = u256_from_u128(0);
    let mut idx = 0usize;
    while idx < 6 {
        let mag = u256_mul_u64(scales[idx], p.mask_nums[idx].unsigned_abs())
            .ok_or(UniversalRmsKypCornerSteinReject::Domain)?;
        if p.mask_nums[idx] >= 0 {
            pos_sum = u256_add(pos_sum, mag).ok_or(UniversalRmsKypCornerSteinReject::Domain)?;
        } else {
            neg_sum = u256_add(neg_sum, mag).ok_or(UniversalRmsKypCornerSteinReject::Domain)?;
        }
        idx += 1;
    }

    let target_pos =
        u256_add(common_den, neg_sum).ok_or(UniversalRmsKypCornerSteinReject::Domain)?;
    let mask12_unit_integral_exact = pos_sum == target_pos;
    if !mask12_unit_integral_exact {
        return Err(UniversalRmsKypCornerSteinReject::CertificateFailed);
    }

    Ok(SonicAndBoxMask12Audit {
        sonic_deriv_numerator,
        box_coercivity_surplus_num,
        mask12_unit_integral_exact,
    })
}

/// Symmetric `2 x 2` integer mantissa matrix `[[m00, m01], [m01, m11]]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymMat2 {
    /// `(0, 0)` diagonal entry.
    pub m00: i64,
    /// `(0, 1) = (1, 0)` off-diagonal entry.
    pub m01: i64,
    /// `(1, 1)` diagonal entry.
    pub m11: i64,
}

/// Coordinate-diagonal dyadic-rescaled period-5 `2 x 2` Stein certificate.
///
/// Represents `T_j = (1 / d_j) * A_j` and SPD metrics `N_j = D_j * M_j * D_j` where
/// `D_j = diag(2^{e_j[0]}, 2^{e_j[1]})` and `M_j` is symmetric SPD. Verification is performed
/// entirely in the scale-free local coordinates `B_j = D_{j+1} T_j D_j^{-1}`, so absolute
/// exponents `e_j` can be arbitrarily large (`u32`) while keeping all arithmetic `O(1)`-bit as
/// long as every active nonzero entry `(r, c)` of `A_j` satisfies `|e_{(j+1)%5}[r] - e_j[c]| <= 4`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DyadicRescaledPeriod5Stein2Params {
    /// Five `2 x 2` integer propagator numerators `A_0..A_4`.
    pub prop_nums: [Mat2; 5],
    /// Five positive propagator denominators `d_0..d_4`.
    pub prop_dens: [u32; 5],
    /// Five coordinate-diagonal dyadic exponent pairs `[e_{j,0}, e_{j,1}]`.
    pub dyadic_exps: [[u32; 2]; 5],
    /// Five symmetric `2 x 2` mantissa matrices `M_0..M_4`.
    pub mantissas: [SymMat2; 5],
}

/// Exact audit outcome for [`verify_dyadic_rescaled_period5_stein2`](super::verify_dyadic_rescaled_period5_stein2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DyadicRescaledPeriod5Stein2Audit {
    /// Exact determinants `det(M_j) > 0` for `j = 0..4`.
    pub mantissa_dets: [i128; 5],
    /// Exact determinants `det(R_j) > 0` of the local scale-free Stein residuals for `j = 0..4`.
    pub residual_dets: [i128; 5],
    /// Maximum coordinate exponent imbalance `max_j |e_{j,1} - e_{j,0}|` across the 5 phases.
    pub max_anisotropy_exp_gap: u32,
    /// Maximum local active exponent jump `|e_{(j+1)%5, r} - e_{j, c}|` across nonzero `A_j[r][c]`.
    pub max_active_jump: u32,
}

fn check_mantissa_spd2(m: SymMat2) -> Result<i128, UniversalRmsKypCornerSteinReject> {
    if m.m00 <= 0
        || m.m11 <= 0
        || m.m00 > MAX_DYADIC_MANTISSA
        || m.m11 > MAX_DYADIC_MANTISSA
        || m.m01.unsigned_abs() > MAX_DYADIC_MANTISSA as u64
    {
        return Err(UniversalRmsKypCornerSteinReject::Domain);
    }
    let det = i128::from(m.m00) * i128::from(m.m11) - i128::from(m.m01) * i128::from(m.m01);
    if det <= 0 {
        return Err(UniversalRmsKypCornerSteinReject::CertificateFailed);
    }
    Ok(det)
}

fn check_dyadic_phase_step(
    a: Mat2,
    d: u32,
    e_cur: [u32; 2],
    e_next: [u32; 2],
    m_cur: SymMat2,
    m_next: SymMat2,
) -> Result<(i128, u32), UniversalRmsKypCornerSteinReject> {
    if d == 0
        || d > MAX_DYADIC_DEN
        || a[0][0].unsigned_abs() > MAX_DYADIC_A_ENTRY as u64
        || a[0][1].unsigned_abs() > MAX_DYADIC_A_ENTRY as u64
        || a[1][0].unsigned_abs() > MAX_DYADIC_A_ENTRY as u64
        || a[1][1].unsigned_abs() > MAX_DYADIC_A_ENTRY as u64
    {
        return Err(UniversalRmsKypCornerSteinReject::Domain);
    }

    // Active signed jump delta[r][c] = e_next[r] - e_cur[c] for nonzero a[r][c].
    let check_entry_jump =
        |val: i64, r: usize, c: usize| -> Result<i32, UniversalRmsKypCornerSteinReject> {
            if val == 0 {
                return Ok(0);
            }
            let diff = i64::from(e_next[r]) - i64::from(e_cur[c]);
            if diff.unsigned_abs() > u64::from(MAX_DYADIC_JUMP) {
                return Err(UniversalRmsKypCornerSteinReject::Domain);
            }
            Ok(diff as i32)
        };

    let d00 = check_entry_jump(a[0][0], 0, 0)?;
    let d01 = check_entry_jump(a[0][1], 0, 1)?;
    let d10 = check_entry_jump(a[1][0], 1, 0)?;
    let d11 = check_entry_jump(a[1][1], 1, 1)?;

    let max_jump = d00
        .unsigned_abs()
        .max(d01.unsigned_abs())
        .max(d10.unsigned_abs())
        .max(d11.unsigned_abs());

    // Choose local shift s in 0..=MAX_DYADIC_JUMP so s + delta[r][c] >= 0 for all active entries.
    let min_delta = d00.min(d01).min(d10).min(d11);
    let shift: u32 = if min_delta < 0 {
        min_delta.unsigned_abs()
    } else {
        0
    };

    // Scale active entries: b_hat[r][c] = a[r][c] * 2^(shift + delta[r][c]).
    // Max shift + delta <= 2 * MAX_DYADIC_JUMP = 8 -> factor <= 256, so |b_hat[r][c]| <= 256_000.
    let scale_entry = |val: i64, delta: i32| -> i128 {
        if val == 0 {
            0
        } else {
            let exp = (shift as i32 + delta) as u32;
            i128::from(val) << exp
        }
    };
    let b00 = scale_entry(a[0][0], d00);
    let b01 = scale_entry(a[0][1], d01);
    let b10 = scale_entry(a[1][0], d10);
    let b11 = scale_entry(a[1][1], d11);

    // Compute Q = B_hat^T * M_next * B_hat (exact symmetric 2 x 2 in i128).
    // |B_hat| <= 2.56e5, |M_next| <= 1e6 -> |Q| <= 4 * 6.56e10 * 1e6 = 2.63e17 << i128::MAX.
    let n00 = i128::from(m_next.m00);
    let n01 = i128::from(m_next.m01);
    let n11 = i128::from(m_next.m11);

    // First W = M_next * B_hat:
    let w00 = n00 * b00 + n01 * b10;
    let w01 = n00 * b01 + n01 * b11;
    let w10 = n01 * b00 + n11 * b10;
    let w11 = n01 * b01 + n11 * b11;

    // Q = B_hat^T * W:
    let q00 = b00 * w00 + b10 * w10;
    let q01 = b00 * w01 + b10 * w11;
    let q11 = b01 * w01 + b11 * w11;

    // Exact local residual R = (d * 2^shift)^2 * M_cur - Q.
    // d * 2^shift <= 1000 * 16 = 16_000 -> scale_sq <= 2.56e8 -> |R| <= 2.63e17, det(R) <= 1.4e35 < i128::MAX (1.7e38).
    let d_shifted = i128::from(d) << shift;
    let scale_sq = d_shifted * d_shifted;

    let r00 = scale_sq * i128::from(m_cur.m00) - q00;
    let r01 = scale_sq * i128::from(m_cur.m01) - q01;
    let r11 = scale_sq * i128::from(m_cur.m11) - q11;

    if r00 <= 0 || r11 <= 0 {
        return Err(UniversalRmsKypCornerSteinReject::CertificateFailed);
    }
    let det_r = r00 * r11 - r01 * r01;
    if det_r <= 0 {
        return Err(UniversalRmsKypCornerSteinReject::CertificateFailed);
    }

    Ok((det_r, max_jump))
}

/// Verify a coordinate-diagonal dyadic-rescaled `2 x 2` period-5 periodic Stein certificate
/// `N_j = D_j M_j D_j` (`D_j = diag(2^{e_{j,0}}, 2^{e_{j,1}})`) via exact scale-free local
/// conjugation `B_j = D_{j+1} T_j D_j^{-1}` without ever materializing `4^{e_j}`.
pub fn verify_dyadic_rescaled_period5_stein2(
    p: DyadicRescaledPeriod5Stein2Params,
) -> Result<DyadicRescaledPeriod5Stein2Audit, UniversalRmsKypCornerSteinReject> {
    let md0 = check_mantissa_spd2(p.mantissas[0])?;
    let md1 = check_mantissa_spd2(p.mantissas[1])?;
    let md2 = check_mantissa_spd2(p.mantissas[2])?;
    let md3 = check_mantissa_spd2(p.mantissas[3])?;
    let md4 = check_mantissa_spd2(p.mantissas[4])?;

    let (rd0, j0) = check_dyadic_phase_step(
        p.prop_nums[0],
        p.prop_dens[0],
        p.dyadic_exps[0],
        p.dyadic_exps[1],
        p.mantissas[0],
        p.mantissas[1],
    )?;
    let (rd1, j1) = check_dyadic_phase_step(
        p.prop_nums[1],
        p.prop_dens[1],
        p.dyadic_exps[1],
        p.dyadic_exps[2],
        p.mantissas[1],
        p.mantissas[2],
    )?;
    let (rd2, j2) = check_dyadic_phase_step(
        p.prop_nums[2],
        p.prop_dens[2],
        p.dyadic_exps[2],
        p.dyadic_exps[3],
        p.mantissas[2],
        p.mantissas[3],
    )?;
    let (rd3, j3) = check_dyadic_phase_step(
        p.prop_nums[3],
        p.prop_dens[3],
        p.dyadic_exps[3],
        p.dyadic_exps[4],
        p.mantissas[3],
        p.mantissas[4],
    )?;
    let (rd4, j4) = check_dyadic_phase_step(
        p.prop_nums[4],
        p.prop_dens[4],
        p.dyadic_exps[4],
        p.dyadic_exps[0],
        p.mantissas[4],
        p.mantissas[0],
    )?;

    let max_anisotropy_exp_gap = p.dyadic_exps[0][0]
        .abs_diff(p.dyadic_exps[0][1])
        .max(p.dyadic_exps[1][0].abs_diff(p.dyadic_exps[1][1]))
        .max(p.dyadic_exps[2][0].abs_diff(p.dyadic_exps[2][1]))
        .max(p.dyadic_exps[3][0].abs_diff(p.dyadic_exps[3][1]))
        .max(p.dyadic_exps[4][0].abs_diff(p.dyadic_exps[4][1]));
    let max_active_jump = j0.max(j1).max(j2).max(j3).max(j4);

    Ok(DyadicRescaledPeriod5Stein2Audit {
        mantissa_dets: [md0, md1, md2, md3, md4],
        residual_dets: [rd0, rd1, rd2, rd3, rd4],
        max_anisotropy_exp_gap,
        max_active_jump,
    })
}
