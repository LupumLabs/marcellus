//! Safe Tier-1 boundary API for:
//! - Universal all-even-dimension (`2m`) RMS single-frequency and two-frequency KYP refutation
//!   barriers.
//! - Exact `4 x 4` rational skew-eigenpair `7 / 12` spectral-weight KYP refutation.
//! - Anisotropic parabolic corner Stokes inf-sup regimes (`1/69`, `1/73`, `1/92`) and the
//!   9x-12x sharpened octree Fortin budget `C_R + sqrt(536 C_A^2 + 67 (1 + C_R)^2) <= cap`.
//! - Sonic compatibility strict monotonicity, non-symmetric conducting-box coercivity (`135/16`),
//!   and exact degree-12 mask unit-integral verification.
//! - Scale-free local verification of coordinate-diagonal dyadic-rescaled `2 x 2` period-5 Stein
//!   certificates `N_j = D_j M_j D_j` with `O(1)` mantissa bit-width.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller-premise contracts. Companion real-analytic theorems reside in
//! `Mhd.Frontiers.UniversalRmsKypCornerPowerLawAndDyadicSteinFrontiers`.

use core::fmt;

pub mod kernel;

pub use kernel::{
    DyadicRescaledPeriod5Stein2Audit, DyadicRescaledPeriod5Stein2Params, MAX_DYADIC_A_ENTRY,
    MAX_DYADIC_DEN, MAX_DYADIC_JUMP, MAX_DYADIC_MANTISSA, MAX_EIGENWEIGHT_DEN,
    MAX_EIGENWEIGHT_ENTRY, MAX_KYP_BLOCK_DIM, MAX_KYP_FROB_SQ_NUM, MAX_KYP_SCALE, MAX_MASK12_DEN,
    MAX_MASK12_NUM, MAX_SONIC_BOX_RAT, MAX_STOKES_RAT, Mat2, Mat4,
    ParabolicCornerOctreeFortinAudit, ParabolicCornerOctreeFortinParams, SkewEigenweightAudit,
    SkewEigenweightParams, SonicAndBoxMask12Audit, SonicAndBoxMask12Params, SymMat2,
    UniversalRmsKypAudit, UniversalRmsKypCornerSteinReject, UniversalRmsKypParams, Vec4,
};

/// Typed domain error returned by `universal_rms_kyp_corner_stein_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UniversalRmsKypCornerSteinError {
    /// Positivity, ordering, symmetry, skew-symmetry, or documented parameter cap failed.
    Domain,
    /// Algebraic identity, strict positivity, or certificate inequality failed.
    CertificateFailed,
}

impl From<UniversalRmsKypCornerSteinReject> for UniversalRmsKypCornerSteinError {
    fn from(reason: UniversalRmsKypCornerSteinReject) -> Self {
        match reason {
            UniversalRmsKypCornerSteinReject::Domain => Self::Domain,
            UniversalRmsKypCornerSteinReject::CertificateFailed => Self::CertificateFailed,
        }
    }
}

impl fmt::Display for UniversalRmsKypCornerSteinError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str(
                "positivity, ordering, symmetry, skew-symmetry, or parameter cap failed",
            ),
            Self::CertificateFailed => f.write_str(
                "exact eigenpair, integral, coercivity, or dyadic-rescaled Stein SPD check failed",
            ),
        }
    }
}

impl std::error::Error for UniversalRmsKypCornerSteinError {}

/// Verify the universal all-even-dimension (`2m`) RMS single-frequency and two-frequency KYP
/// refutation barriers (`128 * (||M||_F^2 / m) * W^2 > 147`, `V / W < 7 / 5`, and
/// `64 * (||M||_F^2 / m) * W^2 * (V / W) * (7 - 5 * (V / W)) > 147`).
///
/// **Fixed KYP model**: All refutation verdicts apply exclusively to the fixed-coefficient lifted
/// `6m x 6m` quadratic form
/// `Q_{2m}(C, S, t, omega; x, y, z) = x^T (4 C - I + 2 omega (C S - S C)) x - 2 x^T C y + y^T y + 2 x^T B z + 2 y^T D z + t z^T z`
/// (equivalently its `2m x 2m` Schur complement `F_t(C, S, omega)`), with fixed block couplings
/// `B = diag(2 I_m, (1/2) I_m)` and `D = diag(0_m, -I_m)`, real symmetric `C in R^{2m x 2m}`,
/// block skew-symmetric `S = [[S_11, -M], [M^T, S_22]] in so(2m)`, and `t in (1, 4 / 3)`.
/// These bounds do not apply to arbitrary parametric pencils with different `(B, D)` coefficients.
///
/// **Caller premises**: `Ok(audit)` certifies exact division-free comparisons on the caller's
/// supplied `(m, ||M||_F^2, W, V, t)` with `1 < t < 4 / 3` and `0 < W <= V`. When
/// `audit.single_freq_onset_refuted` is `true`, `kyp_all_dim_single_freq_onset_147_128` (in
/// `proofs/Mhd/Frontiers/UniversalRmsKypCornerPowerLawAndDyadicSteinFrontiers.lean`) rules out
/// `Q_{2m}(C, S, t, W) >= 0` for every real symmetric `C` and every `S in so(2m)` with that
/// off-diagonal Frobenius norm. When `audit.two_freq_barrier_refuted` is `true` (which requires
/// `V > W`), `kyp_all_dim_universal_rms_two_frequency_barrier` rules out simultaneous
/// `Q_{2m}(C, S, t, W) >= 0` and `Q_{2m}(C, S, t, V) >= 0` for all `C, S` in this fixed model.
/// Returning `false` does not by itself certify feasibility.
pub fn verify_universal_rms_kyp_barrier(
    params: UniversalRmsKypParams,
) -> Result<UniversalRmsKypAudit, UniversalRmsKypCornerSteinError> {
    Ok(kernel::verify_universal_rms_kyp_barrier(params)?)
}

/// Verify an exact `4 x 4` rational skew-eigenpair witness `S (a + i b) = i lambda (a + i b)` and
/// evaluate the `7 / 12` upper-block spectral-weight KYP refutation criterion.
///
/// **Fixed KYP model**: Applies exclusively to the fixed-coefficient `m = 2` (`d = 4`) KYP pencil
/// `Q_4(C, S, t, omega)` defined in [`verify_universal_rms_kyp_barrier`] with
/// `B = diag(2 I_2, (1/2) I_2)`, `D = diag(0_2, -I_2)`, upper-block projector
/// `P_1 = diag(I_2, 0_2)`, real symmetric `C in R^{4 x 4}`, and `t in (1, 4 / 3)`.
///
/// **Caller premises**: `Ok(audit)` unconditionally certifies `S_hat^T = -S_hat`, `(a, b) != 0`,
/// and the exact complex eigenpair equations `S a = -lambda b`, `S b = lambda a` for
/// `S = S_hat / q_s` and `lambda = lam_num / lam_den`. When `audit.all_omega_kyp_refuted` is
/// `true`, `kyp_all_dim_spectral_weight_necessity` (in
/// `proofs/Mhd/Frontiers/UniversalRmsKypCornerPowerLawAndDyadicSteinFrontiers.lean`) guarantees
/// that no real symmetric `C`, no frequency `omega in R`, and no target `t in (1, 4 / 3)` makes
/// this fixed-coefficient KYP Schur operator positive semidefinite.
pub fn verify_skew_eigenweight_kyp_refutation(
    params: SkewEigenweightParams,
) -> Result<SkewEigenweightAudit, UniversalRmsKypCornerSteinError> {
    Ok(kernel::verify_skew_eigenweight_kyp_refutation(params)?)
}

/// Audit anisotropic parabolic corner Stokes regimes (`1/69`, `1/73`, `1/92`) and the sharpened
/// octree Fortin budget `C_R + sqrt(536 C_A^2 + 67 (1 + C_R)^2) <= cap`.
///
/// **Caller premises**: `Ok(audit)` returns an exact rational audit of the supplied parameters;
/// each regime or cap bound is certified **only when its corresponding boolean flag is `true`**
/// (`audit.parabolic_2d_and_extruded_3d_certified` for `a <= b^2, b <= 1/2`,
/// `audit.hierarchical_3d_certified` for `a <= b^2, b <= c^2, c <= 1/2`,
/// `audit.sharpened_fortin_under_cap` for the inclusive `<= cap` bound, and
/// `audit.sharpened_fortin_under_150` for the strict `< 150` bound).
/// Connecting `(a, b, c)` to an actual anisotropic mesh family or `(C_R, C_A)` to a concrete
/// quasi-interpolant (with directional velocity orthogonality and face energy ceiling `67`) relies
/// on the companion theorems `parabolic_corner_rational_majorants_and_power_law`,
/// `one_d_endpoint_trace_sharp`, and `sharpened_octree_fortin_reduction_536_67` in
/// `proofs/Mhd/Frontiers/UniversalRmsKypCornerPowerLawAndDyadicSteinFrontiers.lean`.
pub fn verify_parabolic_corner_and_sharpened_octree_fortin(
    params: ParabolicCornerOctreeFortinParams,
) -> Result<ParabolicCornerOctreeFortinAudit, UniversalRmsKypCornerSteinError> {
    Ok(kernel::verify_parabolic_corner_and_sharpened_octree_fortin(
        params,
    )?)
}

/// Verify sonic compatibility derivative positivity, non-symmetric conducting-box coercivity
/// (`135 / 16`), and the exact unit integral `int_0^1 w_12(t) dt = 1` of a degree-12 mask in the
/// `z = t (1 - t)` basis.
///
/// **Caller premises**: `Ok(audit)` unconditionally certifies positivity of the sonic
/// compatibility derivative numerator (`sonic_compatible_A_strictly_increasing`), exact non-negative
/// surplus for `(5 / 4) W^3 / (W - 1) >= 135 / 16` (`conducting_box_nonsymmetric_coercivity_135_16`),
/// and exact unit integral of the supplied degree-12 mask coefficients. Checking pointwise
/// nonnegativity and Bernstein upper-bound certificates for `R_box(w_12)` remain separate checks.
pub fn verify_sonic_monotone_and_box_mask12(
    params: SonicAndBoxMask12Params,
) -> Result<SonicAndBoxMask12Audit, UniversalRmsKypCornerSteinError> {
    Ok(kernel::verify_sonic_monotone_and_box_mask12(params)?)
}

/// Verify a coordinate-diagonal dyadic-rescaled `2 x 2` period-5 periodic Stein certificate
/// `N_j = D_j M_j D_j` (`D_j = diag(2^{e_{j,0}}, 2^{e_{j,1}})`) in exact scale-free local
/// coordinates `B_j = D_{j+1} T_j D_j^{-1}`.
///
/// **Caller premises**: `Ok(audit)` unconditionally certifies strict positive definiteness of all
/// five mantissa matrices `M_0..M_4` and strict positive definiteness of all five scale-free local
/// Stein residuals `(d_j * 2^{s_j})^2 M_j - B_hat_j^T M_{(j+1)%5} B_hat_j`, which is algebraically
/// equivalent to strict period-5 Stein contraction `T_j^T N_{(j+1)%5} T_j < N_j` for
/// `T_j = (1 / d_j) A_j` and `N_j = D_j M_j D_j`, independent of absolute exponent magnitude.
/// Relating `T_0..T_4` to a physical periodic propagator remains an external caller premise.
pub fn verify_dyadic_rescaled_period5_stein2(
    params: DyadicRescaledPeriod5Stein2Params,
) -> Result<DyadicRescaledPeriod5Stein2Audit, UniversalRmsKypCornerSteinError> {
    Ok(kernel::verify_dyadic_rescaled_period5_stein2(params)?)
}

#[cfg(test)]
mod tests;
