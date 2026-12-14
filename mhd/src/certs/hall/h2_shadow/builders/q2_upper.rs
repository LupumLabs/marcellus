//! Exact outward-rounded `O((n/2 + 3 choose 3))` integer evaluation of the per-grid
//! `X_2` nonlinear constant `q_2` (`(E7)/(E9)`).

use crate::exact_limbs::{U256, u256_mul_u128_exact, u512_from_u256, u512_le, u512_mul_u64};

use super::super::kernel::PreconditionedX2RadiiParams;
use super::{MAX_Q2_BUILDER_GRID_N, ShadowBuilderError, try_vec_filled};

/// Sealed outward-certified per-grid `X_2` nonlinear constant `q_2 <= q2_upper_num / q2_upper_den`.
///
/// Private fields prevent callers from mutating the computed bound or its provenance metadata.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertifiedQ2Bound {
    n: usize,
    s_num: u64,
    s_den: u64,
    k_bracket_num: u64,
    k_bracket_den: u64,
    q2_upper_num: u64,
    q2_upper_den: u64,
}

impl CertifiedQ2Bound {
    /// Even periodic grid size `n`.
    pub const fn n(self) -> usize {
        self.n
    }

    /// Viscosity / stiffness parameter numerator `s_num`.
    pub const fn s_num(self) -> u64 {
        self.s_num
    }

    /// Viscosity / stiffness parameter denominator `s_den`.
    pub const fn s_den(self) -> u64 {
        self.s_den
    }

    /// Fourier multiplier bracket numerator `k_bracket_num`.
    pub const fn k_bracket_num(self) -> u64 {
        self.k_bracket_num
    }

    /// Fourier multiplier bracket denominator `k_bracket_den`.
    pub const fn k_bracket_den(self) -> u64 {
        self.k_bracket_den
    }

    /// Outward-certified numerator of `q_2 <= q2_upper_num / q2_upper_den`.
    pub const fn q2_upper_num(self) -> u64 {
        self.q2_upper_num
    }

    /// Fixed denominator (`1_000_000`) of `q_2 <= q2_upper_num / q2_upper_den`.
    pub const fn q2_upper_den(self) -> u64 {
        self.q2_upper_den
    }

    /// Assemble a Tier-1 [`PreconditionedX2RadiiParams`] from this certified `q_2` bound and
    /// caller-supplied `(t, beta, delta, Y)`.
    ///
    /// **Caller premises**: The target Hall-CT problem must be on the periodic **unit torus**
    /// `[0, 1]^3` with mesh spacing `h = 1 / n` matching [`Self::n`], stiffness
    /// [`Self::s_num`]/[`Self::s_den`], a Hall coefficient profile whose full `(E9)` Fourier
    /// multiplier expression `2 * sum_l |k_hat(l)| + sum_l |k_hat(l)| * (sqrt(s) * |kappa(l)|)`
    /// (with unit-torus symbol `kappa(l)`) is bounded by [`Self::k_bracket_num`]/[`Self::k_bracket_den`],
    /// and all bounds (`Y`, remainder output, `||P w||` with `P = I + s Delta_h`) measured in the
    /// same base norm: either the Hodge norm `||u_flux||_W = sqrt(n) * ||u_flux||_2` on
    /// face-integrated flux entries, or equivalently the volume-weighted `L^2` norm
    /// `||u_field||_{2,h} = n^(-3/2) * ||u_field||_2` after dividing face-integrated entries by
    /// face area `h^2 = n^(-2)` (`u_field = n^2 u_flux`).
    #[allow(clippy::too_many_arguments)]
    pub const fn into_preconditioned_radii_params(
        self,
        t_num: u64,
        t_den: u64,
        beta_num: u64,
        beta_den: u64,
        delta_num: u64,
        delta_den: u64,
        y_num: u64,
        y_den: u128,
    ) -> PreconditionedX2RadiiParams {
        PreconditionedX2RadiiParams {
            t_num,
            t_den,
            q_num: self.q2_upper_num,
            q_den: self.q2_upper_den,
            beta_num,
            beta_den,
            delta_num,
            delta_den,
            y_num,
            y_den,
        }
    }
}

/// Exact `ceil(num / den)` as `u64` for `U256` operands (`den > 0`), returning `None` if the
/// exact ceiling exceeds `u64::MAX`. Uses `U512` products so `mid * den` never overflows.
fn ceil_div_u256_to_u64(num: U256, den: U256) -> Option<u64> {
    if den == [0; 4] {
        return None;
    }
    if num == [0; 4] {
        return Some(0);
    }
    let num_512 = u512_from_u256(num);
    let den_512 = u512_from_u256(den);
    let max_prod = u512_mul_u64(den_512, u64::MAX)?;
    if !u512_le(num_512, max_prod) {
        return None;
    }
    let mut lo = 0_u64;
    let mut hi = u64::MAX;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let prod = u512_mul_u64(den_512, mid)?;
        if u512_le(num_512, prod) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Some(lo)
}

/// Exact integer `ceil(sqrt(x))` for `u128`.
pub(super) fn ceil_sqrt_u128(x: u128) -> u128 {
    if x == 0 {
        return 0;
    }
    let mut r = x.isqrt();
    if r * r < x {
        r += 1;
    }
    r
}

/// Outward lower bound on `sin(pi * p / n)` scaled by `S = 2^30` (`p in 0..=n/2`, even `n`).
///
/// Uses `[0, pi/4]` alternating Taylor reduction with strict integer enclosures
/// `pi_lo < pi < pi_hi`, so the returned integer `lo` satisfies `lo / 2^30 <= sin(pi * p / n)`.
fn sin_lower_f30(p: usize, n: usize) -> u128 {
    const SHIFT: u32 = 30;
    const S: u128 = 1_u128 << SHIFT;
    // Exact strict rational enclosure: PI_LO / 10^12 < pi < PI_HI / 10^12.
    const PI_LO: u128 = 3_141_592_653_589;
    const PI_HI: u128 = 3_141_592_653_590;
    const PI_DEN: u128 = 1_000_000_000_000;

    if p == 0 {
        return 0;
    }
    if 2 * p == n {
        return S; // sin(pi/2) = 1 exactly
    }
    let n128 = n as u128;
    let p128 = p as u128;

    if 4 * p <= n {
        let x = (S * PI_LO * p128) / (PI_DEN * n128);
        let x2_hi = (x * x).div_ceil(S);
        let x3_hi = (x2_hi * x).div_ceil(S);
        let t3_hi = x3_hi.div_ceil(6);

        let x2_lo = (x * x) / S;
        let x4_lo = (x2_lo * x2_lo) / S;
        let x5_lo = (x4_lo * x) / S;
        let t5_lo = x5_lo / 120;

        let x4_hi = (x2_hi * x2_hi).div_ceil(S);
        let x7_hi = (x4_hi * x3_hi).div_ceil(S);
        let t7_hi = x7_hi.div_ceil(5040);

        x.saturating_add(t5_lo)
            .saturating_sub(t3_hi.saturating_add(t7_hi))
    } else {
        let m128 = (n - 2 * p) as u128;
        let phi = (S * PI_HI * m128).div_ceil(PI_DEN * 2 * n128);
        let p2_hi = (phi * phi).div_ceil(S);
        let t2_hi = p2_hi.div_ceil(2);

        let p2_lo = (phi * phi) / S;
        let p4_lo = (p2_lo * p2_lo) / S;
        let t4_lo = p4_lo / 24;

        let p4_hi = (p2_hi * p2_hi).div_ceil(S);
        let p6_hi = (p4_hi * p2_hi).div_ceil(S);
        let t6_hi = p6_hi.div_ceil(720);

        S.saturating_add(t4_lo)
            .saturating_sub(t2_hi.saturating_add(t6_hi))
    }
}

/// Compute an outward-certified per-grid `X_2` nonlinear upper bound `q_2 <= q2_upper_num / 10^6`
/// on the periodic **unit torus** `[0, 1]^3` (`h = 1 / n`) using `(E7)/(E9)`:
///
/// `q_{2,n} <= (k_bracket / s) * E_{2,n}`, where
/// `E_{2,n}^2 = sum_{p in Z_n^3} (1 + 4 * s * n^2 * (sin^2(pi p_0/n) + sin^2(pi p_1/n) + sin^2(pi p_2/n)))^{-2}`.
///
/// Symmetry reduces `n^3` modes to `((n/2 + 3) choose 3)` terms with exact integer multiplicity
/// verification (`sum multiplicities == n^3`). Uses pure outward integer arithmetic (zero floats).
///
/// **Caller premise**: Applies strictly to unit-torus spacing `h = 1 / n` (not `h = 1`), and
/// `k_bracket_num / k_bracket_den` must be an independently verified upper bound on the full
/// `(E9)` Fourier multiplier expression
/// `2 * sum_l |k_hat(l)| + sum_l |k_hat(l)| * (sqrt(s) * |kappa(l)|)` for the target Hall profile.
pub fn compute_certified_q2_upper(
    n: usize,
    s_num: u64,
    s_den: u64,
    k_bracket_num: u64,
    k_bracket_den: u64,
) -> Result<CertifiedQ2Bound, ShadowBuilderError> {
    if !(2..=MAX_Q2_BUILDER_GRID_N).contains(&n)
        || !n.is_multiple_of(2)
        || s_num == 0
        || s_den == 0
        || k_bracket_num == 0
        || k_bracket_den == 0
    {
        return Err(ShadowBuilderError::Domain);
    }

    const SIN_SCALE: u128 = 1_u128 << 30;
    const OMEGA_SCALE: u128 = 1_u128 << 40;
    const TERM_SCALE: u128 = 1_u128 << 40;
    const OUT_DEN: u64 = 1_000_000;

    let half = n / 2;
    let mut sin2_lo = try_vec_filled(half + 1, 0_u128)?;
    for (p, slot) in sin2_lo.iter_mut().enumerate() {
        let s_lo = sin_lower_f30(p, n);
        // s_lo^2 / 2^60 <= sin^2(pi p / n), scaled to OMEGA_SCALE (2^40): floor(s_lo^2 / 2^20).
        *slot = (s_lo * s_lo) >> 20;
        debug_assert!(*slot <= OMEGA_SCALE);
        let _ = SIN_SCALE;
    }

    let n_sq = (n as u128) * (n as u128);
    let s_num_128 = s_num as u128;
    let s_den_128 = s_den as u128;
    let mut e2_accum: u128 = 0; // scaled by TERM_SCALE
    let mut total_modes: u128 = 0;

    for a in 0..=half {
        let ma = if a == 0 || a == half { 1_u128 } else { 2_u128 };
        for b in a..=half {
            let mb = if b == 0 || b == half { 1_u128 } else { 2_u128 };
            for c in b..=half {
                let mc = if c == 0 || c == half { 1_u128 } else { 2_u128 };
                let perm = if a == c {
                    1_u128
                } else if a == b || b == c {
                    3_u128
                } else {
                    6_u128
                };
                let mult = ma * mb * mc * perm;
                total_modes += mult;

                let sum_sin2 = sin2_lo[a] + sin2_lo[b] + sin2_lo[c];
                let scaled_lap = (4_u128 * s_num_128)
                    .checked_mul(n_sq)
                    .and_then(|v| v.checked_mul(sum_sin2))
                    .ok_or(ShadowBuilderError::Overflow)?
                    / s_den_128;
                let w_lo = OMEGA_SCALE
                    .checked_add(scaled_lap)
                    .ok_or(ShadowBuilderError::Overflow)?;

                let num_120: u128 = TERM_SCALE * OMEGA_SCALE * OMEGA_SCALE;
                let term_hi = if w_lo >= (1_u128 << 60) {
                    1_u128
                } else {
                    num_120.div_ceil(w_lo * w_lo)
                };
                e2_accum = e2_accum
                    .checked_add(
                        mult.checked_mul(term_hi)
                            .ok_or(ShadowBuilderError::Overflow)?,
                    )
                    .ok_or(ShadowBuilderError::Overflow)?;
            }
        }
    }
    debug_assert_eq!(total_modes, (n as u128) * (n as u128) * (n as u128));

    let e2_scaled = e2_accum
        .checked_mul(1_u128 << 20)
        .ok_or(ShadowBuilderError::Overflow)?;
    let e_hi_f30 = ceil_sqrt_u128(e2_scaled); // e_hi_f30 / 2^30 >= E_{2,n}
    let num_a = (k_bracket_num as u128) * (s_den as u128);
    let num_b = (OUT_DEN as u128)
        .checked_mul(e_hi_f30)
        .ok_or(ShadowBuilderError::Overflow)?;
    let num_256 = u256_mul_u128_exact(num_a, num_b);
    let den_256 = u256_mul_u128_exact((k_bracket_den as u128) * (s_num as u128), 1_u128 << 30);
    let q2_upper_num =
        ceil_div_u256_to_u64(num_256, den_256).ok_or(ShadowBuilderError::Overflow)?;

    Ok(CertifiedQ2Bound {
        n,
        s_num,
        s_den,
        k_bracket_num,
        k_bracket_den,
        q2_upper_num,
        q2_upper_den: OUT_DEN,
    })
}

/// Outward-certified per-grid `q_2` bound for the exact sinusoidal Hall coefficient
/// `k(q) = 1 + (1/100) sin(2 pi (q_0 + q_1 + q_2) / n)` at `s = 1/64`, using the exact
/// Fourier multiplier bracket `1627 / 800` (`(E9)`).
pub fn compute_certified_q2_sinusoidal_upper(
    n: usize,
) -> Result<CertifiedQ2Bound, ShadowBuilderError> {
    compute_certified_q2_upper(n, 1, 64, 1627, 800)
}
