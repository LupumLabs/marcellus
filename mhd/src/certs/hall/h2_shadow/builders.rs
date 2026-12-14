//! Tier-2 runtime premise builders for sharp `H^2` mixed-inverse certification:
//!
//! 1. [`compute_certified_q2_upper`] / [`compute_certified_q2_sinusoidal_upper`]:
//!    exact outward-rounded `O((n/2 + 3 choose 3))` integer evaluation of `(E7)/(E9)`
//!    sharpening the certified `X_2` nonlinear constant `q_2` from the all-grid `1690` envelope
//!    down to `<= 606` (`n = 16`) .. `<= 591` (`n = 256`) for the exact sinusoidal Hall profile
//!    `k(q) = 1 + (1/100) sin(2 pi (q_0 + q_1 + q_2) / n)`.
//! 2. [`verify_fourier_shift_contract`]:
//!    exact grouped modulo-`n` `3 x 3` Fourier-shift residual contract `(C1)-(C2)` with explicit
//!    `P`-`Pi` commutation, subspace invariance, and sparse two-weight `U256` Schur contraction checks.
//! 3. [`verify_ideal_hall_negative_energy_n8_boxed`]:
//!    heap-backed wrapper around Tier-1 [`crate::certs::hall::h2_shadow::kernel::verify_ideal_hall_negative_energy_n8`].

mod fourier_shift;
mod q2_upper;

use core::fmt;

use super::ShadowCertError;
use super::kernel::{
    IDEAL_WITNESS_CELLS, IDEAL_WITNESS_LEN, IdealNegativeEnergySummary, ShadowCertReject,
    verify_ideal_hall_negative_energy_n8_buffers,
};

#[cfg(test)]
pub(super) use fourier_shift::ceil_sqrt_u512_to_u256;
pub use fourier_shift::{
    FourierShiftContractSummary, FourierShiftOperator, ScaledMat3, verify_fourier_shift_contract,
};
pub use q2_upper::{
    CertifiedQ2Bound, compute_certified_q2_sinusoidal_upper, compute_certified_q2_upper,
};

/// Typed domain error returned by Tier-2 allocating builders in [`crate::certs::hall::h2_shadow::builders`].
///
/// Mirrors [`ShadowCertError`] while adding fallible scratch-allocation reporting (`Allocation`)
/// without altering the existing Tier-1 [`ShadowCertError`] enum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShadowBuilderError {
    /// Positivity, grid-size, uniqueness, commutation, invariance, or domain check failed.
    Domain,
    /// Fixed-width input bit cap or synchronous Fourier-shift work cap
    /// ([`MAX_FOURIER_SHIFT_BLOCK_PRODUCTS`]) exceeded.
    CapExceeded,
    /// Margin, contraction, or negative-energy sign check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
    /// Fallible scratch buffer reservation failed to allocate memory.
    Allocation,
}

impl From<ShadowCertReject> for ShadowBuilderError {
    fn from(reason: ShadowCertReject) -> Self {
        match reason {
            ShadowCertReject::Domain => Self::Domain,
            ShadowCertReject::CapExceeded => Self::CapExceeded,
            ShadowCertReject::MarginFailed => Self::MarginFailed,
            ShadowCertReject::Overflow => Self::Overflow,
        }
    }
}

impl From<ShadowCertError> for ShadowBuilderError {
    fn from(err: ShadowCertError) -> Self {
        match err {
            ShadowCertError::Domain => Self::Domain,
            ShadowCertError::CapExceeded => Self::CapExceeded,
            ShadowCertError::MarginFailed => Self::MarginFailed,
            ShadowCertError::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for ShadowBuilderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => {
                f.write_str("positivity, grid-size, invariance, or domain check failed")
            }
            Self::CapExceeded => {
                f.write_str("fixed-width input bit cap or Fourier operator work cap exceeded")
            }
            Self::MarginFailed => {
                f.write_str("margin, contraction, or negative-energy sign check failed")
            }
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
            Self::Allocation => f.write_str("fallible builder scratch buffer allocation failed"),
        }
    }
}

impl std::error::Error for ShadowBuilderError {}

pub(super) fn try_vec_filled<T: Clone>(len: usize, value: T) -> Result<Vec<T>, ShadowBuilderError> {
    let mut out = Vec::new();
    out.try_reserve_exact(len)
        .map_err(|_| ShadowBuilderError::Allocation)?;
    out.resize(len, value);
    Ok(out)
}

pub(super) fn try_vec_with_capacity<T>(cap: usize) -> Result<Vec<T>, ShadowBuilderError> {
    let mut out = Vec::new();
    out.try_reserve_exact(cap)
        .map_err(|_| ShadowBuilderError::Allocation)?;
    Ok(out)
}

pub(super) fn try_push<T>(vec: &mut Vec<T>, value: T) -> Result<(), ShadowBuilderError> {
    vec.try_reserve(1)
        .map_err(|_| ShadowBuilderError::Allocation)?;
    vec.push(value);
    Ok(())
}

/// Maximum even grid size supported by [`compute_certified_q2_upper`].
pub const MAX_Q2_BUILDER_GRID_N: usize = 512;

/// Maximum total `3 x 3` block-multiplication work count
/// `3 * dim + 2 * dim * (a.terms.len() + m.terms.len()) + dim * a.terms.len() * m.terms.len()`
/// (covering `P`-`Pi` commutation, `Pi` idempotence, subspace-invariance checks, and grouped
/// products) admitted by [`verify_fourier_shift_contract`].
pub const MAX_FOURIER_SHIFT_BLOCK_PRODUCTS: usize = 65_536;

/// Fallibly allocate a zeroed `[i128; IDEAL_WITNESS_LEN]` directly on the heap via
/// `try_reserve_exact` without materializing a 24 KiB array on the caller's stack.
fn alloc_zeroed_witness_buf() -> Result<Box<[i128; IDEAL_WITNESS_LEN]>, ShadowBuilderError> {
    try_vec_filled(IDEAL_WITNESS_LEN, 0_i128)?
        .into_boxed_slice()
        .try_into()
        .map_err(|_| ShadowBuilderError::Allocation)
}

/// Heap-backed wrapper around Tier-1 [`crate::certs::hall::h2_shadow::kernel::verify_ideal_hall_negative_energy_n8`].
///
/// Certifies the exact `n = 8` unit-torus (`h = 1/8`) quantized ideal Hall-CT benchmark at
/// half-step factor `t = tau / 2 = 15` (full implicit-midpoint timestep `tau = 30`, giving
/// `t * n^2 = 960` and common denominator `2^65`).
///
/// **Scaling and layout conversion to `crate::hall_ct`**:
/// - Integer curl array: `m_int = 8 * curl_+(a_int)` in component-major, `z`-fastest storage
///   `idx(c, x, y, z) = c * 512 + 64 * x + 8 * y + z` (and `k_int` at `64 * x + 8 * y + z`);
/// - Physical face field: `m_phys = 2^-32 * m_int` (from `a_int` in `2^-32` units and `h = 1/8`),
///   with physical Hall profile `k_phys = 2^-24 * k_int`;
/// - `crate::hall_ct` face-integrated flux (`h^2 = 1/64 = 2^-6`): `m_flux = h^2 * m_phys = 2^-38 * m_int`,
///   repacked from `c * 512 + 64 * x + 8 * y + z` into `hall_ct`'s `x`-fastest site index
///   `site(x, y, z) = x + 8 * y + 64 * z`.
/// - **Floating-point transfer premise**: The negative-energy sign transfers to a `f64`-backed
///   `HallCtSpec`/`HallCtModel` only when the scaled fluxes (`m_flux`, `w_flux`) and coefficients
///   (`k_phys`) are represented exactly in IEEE-754 `f64` (without mantissa rounding) or an
///   independent certified rounding-error bound preserves the strict negative margin.
///
/// Fallibly allocates all seven `[i128; IDEAL_WITNESS_LEN]` workspace buffers (~168 KiB total)
/// directly on the heap via `try_reserve_exact` without materializing a large stack temporary,
/// returning [`ShadowBuilderError::Allocation`] on allocation failure and staying safe on
/// small-stack worker threads even in unoptimized builds.
pub fn verify_ideal_hall_negative_energy_n8_boxed(
    a_int: &[i64; IDEAL_WITNESS_LEN],
    k_int: &[i64; IDEAL_WITNESS_CELLS],
    potential_int: &[i64; IDEAL_WITNESS_LEN],
) -> Result<IdealNegativeEnergySummary, ShadowBuilderError> {
    let mut m = alloc_zeroed_witness_buf()?;
    let mut w = alloc_zeroed_witness_buf()?;
    let mut v = alloc_zeroed_witness_buf()?;
    let mut uw = alloc_zeroed_witness_buf()?;
    let mut ww = alloc_zeroed_witness_buf()?;
    let mut tmp1 = alloc_zeroed_witness_buf()?;
    let mut tmp2 = alloc_zeroed_witness_buf()?;
    verify_ideal_hall_negative_energy_n8_buffers(
        a_int,
        k_int,
        potential_int,
        &mut m,
        &mut w,
        &mut v,
        &mut uw,
        &mut ww,
        &mut tmp1,
        &mut tmp2,
    )
    .map_err(ShadowBuilderError::from)
}
