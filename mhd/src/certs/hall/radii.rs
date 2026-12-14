//! Safe Tier-1 boundary API for periodic Yee Cartan ideal/Hodge coercivity,
//! two-sided Woodbury-Schur margins, and nonlinear radii-polynomial step
//! enclosures, two-endpoint propagation, compatible solenoidal cardinal-spline
//! Miranda/Krawczyk null certification, and scalar `|J|^2` persistence bar survival.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain
//! errors and sealed receipts borrowing their verified inputs.

use core::fmt;

pub mod kernel;

pub use kernel::{
    ALPHA_F32_CAP, CartanSummary, CertReject, DRIFT_F56_CAP, DeterminantSignEnclosure, EPS_F32_CAP,
    FaceInterval, GAMMA_F32_CAP, HALL_K_F24_CAP, HallDiscriminantParams, HorizonStepParams,
    MAX_CARTAN_GRID_N, MAX_HALL_GRID_N, MirandaDegreeSummary, POT_F32_CAP, PRECOND_ENTRY_CAP,
    PeriodicGridSpec, PersistenceBarParams, RadiiBallParams, RadiiBallSummary, TAU_F44_CAP,
    TwoEndpointParams, TwoSidedWoodburyParams,
};

/// Typed domain error returned by `hall_radii_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertError {
    /// Grid dimensions, exponents, or input slice lengths violated the static profile.
    Shape,
    /// Positivity, strict-ordering (`n >= 3`, `alpha > nu`, `a*s < 1`), or entry bound failed.
    Domain,
    /// Intermediate F56 drift exceeded [`DRIFT_F56_CAP`].
    DriftRange,
    /// Margin, radii-polynomial, step-enclosure, contraction, or persistence threshold failed.
    MarginFailed,
    /// Discrete divergence `D_2 f = 0` or trace-zero consistency failed on a stencil/Jacobian.
    DivergenceFailed,
    /// Failed to establish strictly opposite Miranda face signs or a nonzero `3x3` Jacobian
    /// determinant sign.
    SignAmbiguous,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<CertReject> for CertError {
    fn from(reason: CertReject) -> Self {
        match reason {
            CertReject::Shape => Self::Shape,
            CertReject::Domain => Self::Domain,
            CertReject::DriftRange => Self::DriftRange,
            CertReject::MarginFailed => Self::MarginFailed,
            CertReject::DivergenceFailed => Self::DivergenceFailed,
            CertReject::SignAmbiguous => Self::SignAmbiguous,
            CertReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for CertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Shape => f.write_str("invalid grid shape, exponent, or slice length"),
            Self::Domain => f.write_str("positivity, strict ordering, or entry bound failed"),
            Self::DriftRange => f.write_str("intermediate F56 Hall drift exceeded static cap"),
            Self::MarginFailed => {
                f.write_str("margin, radii-polynomial, step-enclosure, or bar threshold failed")
            }
            Self::DivergenceFailed => {
                f.write_str("discrete divergence D_2 f = 0 or trace-zero consistency failed")
            }
            Self::SignAmbiguous => f.write_str(
                "failed to establish strictly opposite Miranda face signs or a nonzero 3x3 Jacobian determinant sign",
            ),
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for CertError {}

/// Sealed receipt certifying an Regime-I rank-0 physical-subspace singular margin
/// `sigma_{min, W}(A|_V) >= gamma_f32 / 2^32` for any nonnegative resistivity `eta >= 0`, under
/// the operator, subspace `V = ker(D_2)`, and flux Hodge metric `||.||_W` contract documented on
/// [`certify_periodic_cartan_ideal`], bound to the verified component-major (`axis * n^3 + site`)
/// magnetic-field-unit potential and x-fastest Hall slices.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CartanIdealReceipt<'a> {
    a_pot_f32: &'a [i64],
    k_f24: &'a [i64],
    tau_f44: u64,
    gamma_f32: u64,
    summary: CartanSummary,
}

impl<'a> CartanIdealReceipt<'a> {
    /// Verified x-fastest F32 magnetic-field-unit vector potential (`3 * n^3`).
    pub const fn potential_f32(&self) -> &'a [i64] {
        self.a_pot_f32
    }

    /// Verified x-fastest F24 Hall coefficient (`n^3`).
    pub const fn hall_coeff_f24(&self) -> &'a [i64] {
        self.k_f24
    }

    /// Certified F44 time step (`tau = tau_f44 / 2^44`).
    pub const fn tau_f44(&self) -> u64 {
        self.tau_f44
    }

    /// Certified F32 physical-subspace singular margin (`gamma = gamma_f32 / 2^32`).
    pub const fn gamma_f32(&self) -> u64 {
        self.gamma_f32
    }

    /// Verified Cartan commutator summary (`c_row_f64`, `g2_f112`, `gamma_f56`).
    pub const fn summary(&self) -> CartanSummary {
        self.summary
    }
}

/// Sealed receipt certifying the free-`alpha` ambient Hodge penalty
/// `tau^2 * G_*^2 <= 256 * (alpha - nu_hi) * eps` AND exact upper bound
/// `nu_hi_f32 / 2^32 >= (tau_f44 / 2^44) * (eta_num / eta_den) / 2`, bound to the verified
/// potential and Hall-coefficient slices.
///
/// `nu_hi_f32` is valid ONLY as an upper bound for this penalty; callers must use exact
/// `tau * eta / 2` or a separately certified lower bound for the retained Laplacian term `ell`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CartanHodgeReceipt<'a> {
    a_pot_f32: &'a [i64],
    k_f24: &'a [i64],
    tau_f44: u64,
    alpha_f32: u64,
    nu_hi_f32: u64,
    eta_num: u64,
    eta_den: u64,
    eps_f32: u64,
    summary: CartanSummary,
}

impl<'a> CartanHodgeReceipt<'a> {
    /// Verified x-fastest F32 magnetic-field-unit vector potential (`3 * n^3`).
    pub const fn potential_f32(&self) -> &'a [i64] {
        self.a_pot_f32
    }

    /// Verified x-fastest F24 Hall coefficient (`n^3`).
    pub const fn hall_coeff_f24(&self) -> &'a [i64] {
        self.k_f24
    }

    /// Certified F44 time step (`tau = tau_f44 / 2^44`).
    pub const fn tau_f44(&self) -> u64 {
        self.tau_f44
    }

    /// Certified F32 ambient Hodge weight (`alpha = alpha_f32 / 2^32`).
    pub const fn alpha_f32(&self) -> u64 {
        self.alpha_f32
    }

    /// Certified F32 upper bound on `tau * eta / 2` used for this penalty check only.
    pub const fn nu_hi_f32(&self) -> u64 {
        self.nu_hi_f32
    }

    /// Exact resistivity ratio `(eta_num, eta_den)` verified against `nu_hi_f32`.
    pub const fn eta_ratio(&self) -> (u64, u64) {
        (self.eta_num, self.eta_den)
    }

    /// Certified F32 ambient Hodge penalty budget (`eps = eps_f32 / 2^32`).
    pub const fn eps_f32(&self) -> u64 {
        self.eps_f32
    }

    /// Verified Cartan commutator summary.
    pub const fn summary(&self) -> CartanSummary {
        self.summary
    }
}

/// Sealed receipt certifying the Miranda opposite-sign face-degree certificate, bound to the
/// verified face-interval slice.
///
/// Conditionally certifies `deg(R f, K, 0) = self.summary().degree` given that `face_bounds`
/// encloses `(P R f)` on the six faces of the box `K` for a continuous field `R f`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MirandaDegreeReceipt<'a> {
    p_mat: [[i64; 3]; 3],
    face_bounds: &'a [[FaceInterval; 2]; 3],
    summary: MirandaDegreeSummary,
}

impl<'a> MirandaDegreeReceipt<'a> {
    /// Nonsingular integer preconditioner `P`.
    pub const fn preconditioner(&self) -> [[i64; 3]; 3] {
        self.p_mat
    }

    /// Verified face-interval enclosures bound to this receipt.
    pub const fn face_bounds(&self) -> &'a [[FaceInterval; 2]; 3] {
        self.face_bounds
    }

    /// Verified determinant and nonzero topological degree (`-1` or `+1`).
    pub const fn summary(&self) -> MirandaDegreeSummary {
        self.summary
    }
}

/// Sealed receipt certifying exact discrete `D_2 f = 0` on all 27 cells of a `4 x 3 x 3`
/// compatible `C^0` solenoidal cardinal-spline stencil, bound to all three face-flux slices.
///
/// Unweighted differences assume unit-cell/isotropic face means or face-integrated fluxes; on an
/// anisotropic physical mesh `(hx, hy, hz)`, inputs must be scaled as `(hy * hz * mean_x,
/// hx * hz * mean_y, hx * hy * mean_z)` before using this receipt to establish exact `tr(J) == 0`
/// alongside [`verify_interval_jacobian_det_sign`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SolenoidalStencilReceipt<'a> {
    fx: &'a [i128; 36],
    fy: &'a [i128; 36],
    fz: &'a [i128; 36],
}

impl<'a> SolenoidalStencilReceipt<'a> {
    /// Borrowed `x`-face stencil values (`4 x 3 x 3`) in the supplied units (on anisotropic meshes
    /// `(hx, hy, hz)`, divide face-integrated fluxes by `hy * hz` to obtain physical face means).
    pub const fn fx(&self) -> &'a [i128; 36] {
        self.fx
    }

    /// Borrowed `y`-face stencil values (`3 x 4 x 3`) in the supplied units (on anisotropic meshes
    /// `(hx, hy, hz)`, divide face-integrated fluxes by `hx * hz` to obtain physical face means).
    pub const fn fy(&self) -> &'a [i128; 36] {
        self.fy
    }

    /// Borrowed `z`-face stencil values (`3 x 3 x 4`) in the supplied units (on anisotropic meshes
    /// `(hx, hy, hz)`, divide face-integrated fluxes by `hx * hy` to obtain physical face means).
    pub const fn fz(&self) -> &'a [i128; 36] {
        self.fz
    }
}

/// Summarize and certify Regime-I rank-0 physical-subspace singular margin
/// `sigma_{min, W}(A|_V) >= gamma_f32 / 2^32` from an immutable component-major
/// (`axis * n^3 + x + n * (y + n * z)`) physical magnetic-field-unit potential `a_pot_f32`
/// (`3 * n^3`, F32) and x-fastest Hall coefficient `k_f24` (`n^3`, F24).
///
/// **Operator, subspace, metric, and resistivity contract**: On the periodic `n^3` Yee grid with
/// exact rational spacings `h_a = 2^{exponents[a]} / n` and cell volume `V_cell = h_0 h_1 h_2`,
/// let `V = ker(D_2)` be the discrete divergence-free face-flux subspace equipped with the flux
/// Hodge / energy inner product `<u, v>_W = (1 / V_cell) * sum_{q,a} h_a^2 u_a[q] v_a[q]`. The
/// kernel reconstructs the physical face-mean magnetic field `B = C^+ a_phys` and maps it to the
/// divergence-free face-integrated midpoint flux `m_a = (V_cell / h_a) * B_a in V = ker(D_2)`
/// (matching `HallCtModel::flux_from_potential` on `A_tilde_a = h_a * A_a`). Let
/// `A = DF(m) = I + (tau / 2) * (eta * Delta_h + M_1(m) + M_2(m))` be the implicit-midpoint
/// Jacobian in face-flux coordinates at `m`. Because `(tau / 2) eta Delta_h` is positive
/// semidefinite in `||.||_W`, this receipt covers every nonnegative resistivity `eta >= 0`
/// (including the ideal limit `eta = 0`).
///
/// **Layout and units**: `crate::hall_ct` stores edge-integrated potentials `A_tilde_a = h_a * A_a`
/// in site-major `[site][axis]` order. Callers converting from `hall_ct` must divide each
/// component by its edge length `h_a = 2^{exponents[a]} / n` before exact F32 encoding and repack
/// as `a_pot_f32[axis * n^3 + site] = exact_f32(native_edge_pot[site][axis] / h_a)` (do NOT copy
/// edge-integrated potentials directly).
///
/// **Exact-field scope**: The receipt certifies the exact face-integrated midpoint flux
/// `m_a = (V_cell / h_a) * (C^+ a_phys)_a` (with physical face-mean field `B = C^+ a_phys` and
/// drift `g = 4 k U B`) reconstructed in exact integer arithmetic from `a_pot_f32` and `k_f24` on
/// the exact rational spacings `h_a = 2^{exponents[a]} / n`. Applying it to a live floating-point
/// `crate::hall_ct` flux field (for example from `HallCtModel::flux_from_potential`, which rounds
/// face fluxes after adding guide flux) requires independently verifying correspondence of the
/// face-flux field `m` (up to a constant guide flux), native grid spacings, and Hall samples, or
/// certifying a bound that accounts for their discrepancies and rounding.
pub fn certify_periodic_cartan_ideal<'a>(
    grid: PeriodicGridSpec,
    a_pot_f32: &'a [i64],
    k_f24: &'a [i64],
    tau_f44: u64,
    gamma_f32: u64,
) -> Result<CartanIdealReceipt<'a>, CertError> {
    kernel::validate_cartan_ideal_scalars(tau_f44, gamma_f32)?;
    let summary = kernel::summarize_periodic_cartan_from_potential(grid, a_pot_f32, k_f24)?;
    kernel::certify_cartan_rank_zero_ideal(summary, tau_f44, gamma_f32)?;
    Ok(CartanIdealReceipt {
        a_pot_f32,
        k_f24,
        tau_f44,
        gamma_f32,
        summary,
    })
}

/// Summarize and certify free-`alpha` ambient Hodge penalty together with exact verification
/// that `nu_hi_f32 / 2^32 >= (tau_f44 / 2^44) * (eta_num / eta_den) / 2`.
///
/// **Layout and units**: `a_pot_f32` (`3 * n^3`) is component-major (`axis * n^3 + site`) in
/// physical magnetic-field potential units `A_a`. When converting from `crate::hall_ct`'s
/// site-major edge-integrated potentials `A_tilde_a = h_a * A_a`, divide each component by
/// `h_a = 2^{exponents[a]} / n` before exact F32 encoding and repack as
/// `a_pot_f32[axis * n^3 + site] = exact_f32(native_edge_pot[site][axis] / h_a)`. Callers must
/// not reuse `nu_hi_f32` as a lower bound for the retained Laplacian coefficient `ell`.
///
/// **Exact-field scope**: The receipt certifies the exact face-integrated midpoint flux
/// `m_a = (V_cell / h_a) * (C^+ a_phys)_a` (with physical face-mean field `B = C^+ a_phys` and
/// drift `g = 4 k U B`) reconstructed in exact integer arithmetic from `a_pot_f32` and `k_f24` on
/// the exact rational spacings `h_a = 2^{exponents[a]} / n`. Applying it to a live floating-point
/// `crate::hall_ct` flux field (for example from `HallCtModel::flux_from_potential`, which rounds
/// face fluxes after adding guide flux) requires independently verifying correspondence of the
/// face-flux field `m` (up to a constant guide flux), native grid spacings, and Hall samples, or
/// certifying a bound that accounts for their discrepancies and rounding.
#[allow(clippy::too_many_arguments)]
pub fn certify_periodic_cartan_hodge<'a>(
    grid: PeriodicGridSpec,
    a_pot_f32: &'a [i64],
    k_f24: &'a [i64],
    tau_f44: u64,
    alpha_f32: u64,
    nu_hi_f32: u64,
    eta_num: u64,
    eta_den: u64,
    eps_f32: u64,
) -> Result<CartanHodgeReceipt<'a>, CertError> {
    kernel::validate_cartan_hodge_scalars(
        tau_f44, alpha_f32, nu_hi_f32, eta_num, eta_den, eps_f32,
    )?;
    let summary = kernel::summarize_periodic_cartan_from_potential(grid, a_pot_f32, k_f24)?;
    kernel::certify_cartan_hodge_penalty(
        summary, tau_f44, alpha_f32, nu_hi_f32, eta_num, eta_den, eps_f32,
    )?;
    Ok(CartanHodgeReceipt {
        a_pot_f32,
        k_f24,
        tau_f44,
        alpha_f32,
        nu_hi_f32,
        eta_num,
        eta_den,
        eps_f32,
        summary,
    })
}

/// Verify the division-free two-sided Woodbury singular-margin inequality
/// `gamma * (m * s + beta * p_Y * p_Z) <= m^2 * s`.
///
/// Conditionally certifies `gamma * ||A^{-1}|| <= 1` given that the caller has independently
/// established the two-sided Woodbury inverse estimate
/// `||A^{-1}|| <= 1 / m + (beta * p_Y * p_Z) / (m^2 * s)` (from `||B^{-1}|| <= 1 / m`,
/// `||S^{-1}|| <= 1 / s`, and the coupling bound `beta * p_Y * p_Z`) for the same operator `A`
/// and norm.
pub fn verify_two_sided_woodbury_margin(params: TwoSidedWoodburyParams) -> Result<(), CertError> {
    Ok(kernel::verify_two_sided_woodbury_margin(params)?)
}

/// Verify the division-free quadratic radii-polynomial ball conditions
/// `Y + A r^2 <= (1 - Z) r` and `Z + 2 A r < 1` for the preconditioned fixed-point map
/// `T(e) = e - P F(x + e)`, returning the exact Lipschitz contraction ratio
/// `Z + 2 A r = lipschitz_num / lipschitz_den < 1`.
///
/// Checks the scalar self-mapping and strict contraction inequalities given externally verified
/// bounds `Y`, `Z`, and `A` on `T`. Existence and uniqueness of a fixed point `e*` in `bar B_r(0)`
/// follows via the Banach fixed-point theorem when `bar B_r(0)` is a **complete** metric space
/// (for example, a closed ball in a Banach space). Concluding that `x + e*` is a root of `F`
/// (`F(x + e*) = 0`) additionally requires an independent proof that fixed points of `T` are roots
/// of `F` (for example, injectivity of the preconditioner `P`).
pub fn verify_general_radii_ball(params: RadiiBallParams) -> Result<RadiiBallSummary, CertError> {
    Ok(kernel::verify_general_radii_ball(params)?)
}

/// Verify the division-free exact `U640` Hall-CT energy discriminant
/// `81 * n^7 * (tau * ||k||_inf * Y)^2 < 128 * gamma^4` with mandatory `n >= 3` guard.
///
/// **Residual equation, preconditioning, and metric**: For the unpreconditioned periodic unit-torus
/// (`[0, 1]^3`, `h = 1 / n`) face-flux implicit-midpoint equation
/// `F(m) = m - B^- + (tau / 2) * (eta * Delta_h m + Q(m, m)) = 0` on `V = ker(D_2)` with discrete
/// Hodge / energy inner product `<u, v>_W = (1 / h) * sum_{q,a} u_a[q] v_a[q]`
/// (`||u||_W = sqrt(n) * ||u||_2`, matching `crate::hall_ct`'s Hodge metric on the unit torus):
/// - `gamma = gamma_num / gamma_den > 0` must lower-bound `sigma_{min, W}(DF(m)|_V)` in `||.||_W`
///   (equivalently `||(DF(m)|_V)^{-1}||_{W -> W} <= 1 / gamma`);
/// - `Y = y_num / y_den >= 0` must upper-bound the **unpreconditioned** midpoint residual
///   `||F(m)||_W` in the **same** Hodge / energy norm `||.||_W` (do NOT pass a raw face-flux
///   infinity norm `||F(m)||_inf` directly; on `[0, 1]^3`, `||r||_W <= sqrt(3) * n^2 * ||r||_inf`).
///
/// Checks only the scalar discriminant inequality. Concluding existence of a radii-polynomial
/// contraction ball `bar B_r(m) subset V` for the exact-inverse Newton map `T(e) = e - (DF(m)|_V)^{-1} F(m + e)`
/// additionally requires independent verification that `m` lies in `V = ker(D_2)`, the discrete
/// Hall-CT midpoint map preserves `V`, and `gamma`, `tau * ||k||_inf`, and `Y` satisfy the bounds
/// above on `V`.
pub fn verify_hall_ct_energy_discriminant(params: HallDiscriminantParams) -> Result<(), CertError> {
    Ok(kernel::verify_hall_ct_energy_discriminant(params)?)
}

/// Verify the two-endpoint multi-step induction inequalities
/// `4 * gamma * ell * u + 4 * Y + tau * C_Q * (u + v)^2 <= 4 * gamma * v` and
/// `tau * C_Q * (u + v) < 2 * gamma`.
///
/// **Independently verified premises and residual normalization**: For an implicit-midpoint step
/// from `B^-` to `B^+ = 2 m - B^-` on `V = ker(D_2)` (assuming the trial endpoints, exact
/// endpoints, and midpoint step preserve `V`, so endpoint corrections lie in `V`) with midpoint
/// equation `F(m) = m - B^- + (tau / 2) * (eta * Delta_h m + Q(m, m))`, midpoint Jacobian
/// `A = DF(m) = I + (tau / 2) * L`, and full endpoint defect
/// `G(B^+, B^-) = B^+ - B^- + tau * (eta * Delta_h m + Q(m, m)) = 2 F(m)`, all bounds must be
/// verified in the same discrete Hodge / energy norm `||.||_W`:
/// - `gamma <= sigma_{min, W}(A|_V)` (`||(A|_V)^{-1}||_{W -> W} <= 1 / gamma`);
/// - `ell >= ||(I + (tau / 2) L)^{-1} (I - (tau / 2) L)||_{W -> W}` bounds the inverse-preconditioned
///   Cayley endpoint gain of the **same** midpoint linearization `A = DF(m)` used for `gamma`;
/// - `C_Q` satisfies the quadratic difference bound
///   `||Q(m + w_1, m + w_1) - Q(m + w_2, m + w_2) - DQ(m)(w_1 - w_2)||_W <= C_Q (||w_1||_W + ||w_2||_W) ||w_1 - w_2||_W`
///   over the midpoint correction ball `||w||_W <= (u + v) / 2` (not a pointwise estimate at `m`);
/// - `Y = y_num / y_den` upper-bounds the full endpoint defect `||2 F(m)||_W = 2 ||F(m)||_W`
///   (do NOT pass the unscaled midpoint residual `||F(m)||_W` without doubling).
pub fn verify_two_endpoint_step_enclosure(params: TwoEndpointParams) -> Result<(), CertError> {
    Ok(kernel::verify_two_endpoint_step_enclosure(params)?)
}

/// Verify the sharp one-sided Cayley step-gain bound `ell >= (1 + a * s) / (1 - a * s)`
/// (`a > 0`, `s >= 0`, `a * s < 1`).
///
/// **Sign convention and caller premises**: With midpoint half-step `a = tau / 2 = a_num / a_den > 0`,
/// `s = s_num / s_den >= 0` must be an independently verified **lower** symmetric-part form bound
/// `L_sym = (L + L^*) / 2 >= -s * I` (equivalently `<w, L w>_W >= -s * ||w||_W^2` for all `w` in
/// the propagation subspace) in the propagation norm `||.||_W` (not an upper bound on `L_sym`).
/// Under `a * s < 1`, this certifies `||(I + a L)^{-1} (I - a L)||_{W -> W} <= (1 + a s) / (1 - a s) <= ell`.
pub fn verify_one_sided_cayley_gain(
    a_num: u64,
    a_den: u64,
    s_num: u64,
    s_den: u64,
    ell_num: u64,
    ell_den: u64,
) -> Result<(), CertError> {
    Ok(kernel::verify_one_sided_cayley_gain(
        a_num, a_den, s_num, s_den, ell_num, ell_den,
    )?)
}

/// Verify one scalar horizon-propagation step `v <= budget` and
/// `q_den * v >= p_num * u + q_den * eps + c_num * (u + v)^2` for `u = u_num / step_den`,
/// `v = v_num / step_den`, `eps = eps_num / step_den`, `budget = budget_num / step_den`.
pub fn verify_horizon_step(params: HorizonStepParams) -> Result<(), CertError> {
    Ok(kernel::verify_horizon_step(params)?)
}

/// Certify exact discrete `D_2 f = 0` on all 27 cells of a `4 x 3 x 3` compatible `C^0`
/// solenoidal cardinal-spline stencil.
///
/// Unweighted differences assume unit-cell/isotropic face means or face-integrated fluxes; on an
/// anisotropic physical mesh `(hx, hy, hz)`, physical face means must be converted to face fluxes
/// `(hy * hz * mean_x, hx * hz * mean_y, hx * hy * mean_z)` before passing them here or using the
/// returned receipt to establish exact `tr(J) == 0` alongside [`verify_interval_jacobian_det_sign`].
pub fn verify_cardinal_spline_div_free_stencil<'a>(
    fx: &'a [i128; 36],
    fy: &'a [i128; 36],
    fz: &'a [i128; 36],
) -> Result<SolenoidalStencilReceipt<'a>, CertError> {
    kernel::verify_cardinal_spline_div_free_stencil(fx, fy, fz)?;
    Ok(SolenoidalStencilReceipt { fx, fy, fz })
}

/// Certify the Miranda opposite-sign face-degree certificate on caller-supplied face interval
/// enclosures of `(P R f)`.
///
/// Conditionally certifies `deg(R f, K, 0) = receipt.summary().degree` given that `face_bounds`
/// encloses `(P R f)` on the six faces of the box `K` for a continuous field `R f`.
pub fn verify_miranda_face_degree<'a>(
    p_mat: [[i64; 3]; 3],
    face_bounds: &'a [[FaceInterval; 2]; 3],
) -> Result<MirandaDegreeReceipt<'a>, CertError> {
    let summary = kernel::verify_miranda_face_degree(p_mat, face_bounds)?;
    Ok(MirandaDegreeReceipt {
        p_mat,
        face_bounds,
        summary,
    })
}

/// Verify the Krawczyk/Banach null-uniqueness inequality `|c_i| + q * s < s` (`q < 1`,
/// `i in {0, 1, 2}`) for `c_i = center_abs[i] / center_den`, `q = q_num / q_den`, and box
/// half-width `s = radius_num / radius_den`.
///
/// **Caller premises**: This function checks only the three scalar inequalities. Concluding
/// existence and uniqueness of a zero of `R f` inside the box `K = [x_0 - s, x_0 + s]^3` (for
/// nonsingular `P`) additionally requires independently verifying both:
/// - componentwise center bounds `|(P R f(x_0))_i| <= center_abs[i] / center_den` (`i = 0, 1, 2`), and
/// - a box-wide **induced infinity-norm** (maximum absolute row sum) contraction bound
///   `sup_{x in K} ||I - P D(R f)(x)||_inf = sup_{x in K} max_i sum_j |(I - P D(R f)(x))_{ij}| <= q_num / q_den < 1`
///   (not an entrywise max bound; across a mesh face, `q` must bound the hull of one-sided Jacobians).
pub fn verify_krawczyk_null_uniqueness(
    center_abs: [u64; 3],
    center_den: u64,
    q_num: u64,
    q_den: u64,
    radius_num: u64,
    radius_den: u64,
) -> Result<(), CertError> {
    Ok(kernel::verify_krawczyk_null_uniqueness(
        center_abs, center_den, q_num, q_den, radius_num, radius_den,
    )?)
}

/// Certify nonzero determinant sign and trace-zero consistency (`tr_lo <= 0 <= tr_hi`) on an
/// interval `3 x 3` Jacobian enclosure `[jac_lo, jac_hi]`.
///
/// Returns only a [`DeterminantSignEnclosure`] (positive or negative determinant). Concluding
/// hyperbolicity and spine-fan polarity requires an independent proof that the actual Jacobian
/// has exact trace `tr(J) == 0` (e.g., from a solenoidal field certified via
/// [`verify_cardinal_spline_div_free_stencil`]); the trace-interval check is only a necessary
/// consistency check.
pub fn verify_interval_jacobian_det_sign(
    jac_lo: [[i64; 3]; 3],
    jac_hi: [[i64; 3]; 3],
) -> Result<DeterminantSignEnclosure, CertError> {
    Ok(kernel::verify_interval_jacobian_det_sign(jac_lo, jac_hi)?)
}

/// Verify the bottleneck-stability survival inequality for a discrete Yee-curl scalar
/// `|J|^2` `H_0` superlevel bar (`birth_sq - death_sq > 2 * (2 * S_J * d_J + d_J^2)`,
/// `d_J <= 7 * eps_f / min(h_x, h_y, h_z)`).
///
/// Requires an independently verified **pointwise Euclidean maximum** bound
/// `S_J >= max_q ||J_nom(q)||_2` over all samples used to construct the bar (NOT an `L^2` norm).
/// Certifies scalar `|J|^2` feature persistence only; does not certify magnetic nulls or chaos.
pub fn verify_current_persistence_bar_threshold(
    params: PersistenceBarParams,
) -> Result<(), CertError> {
    Ok(kernel::verify_current_persistence_bar_threshold(params)?)
}

#[cfg(test)]
mod tests;
