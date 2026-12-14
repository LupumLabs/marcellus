//! Polynomial surrogate of the drift coefficients on the reference's depth
//! mesh: per element, the `L2(ds)` projection of each mode-free kernel of
//! `profile` onto degree six in the local coordinate, stored as low-to-high
//! monomials (the convention of `basis::local`). The rounded monomials, not
//! the projection, define the surrogate.
use super::super::super::{T9_DEGREE, T9_ELEMENTS, basis};
use super::profile::{Kernels, StepProfile};
use crate::free_surface::response::basis::GAUSS;

/// Coefficients of one surrogate kernel: per element, degree six in the
/// local coordinate `sigma = (s - s_e) / width_e`, low to high.
pub type KernelPieces = [[f64; T9_DEGREE + 1]; T9_ELEMENTS];

/// Number of Lean kernels of `DriftCoefficients` read by the volume terms.
pub const LEAN_KERNELS: usize = 8;

/// Positions of the Lean kernels in [`ModeSurrogate::kernels`]: speed `U`,
/// shear `g`, jet `(J_x, U chi)`, lift `(Re C_x, Im C_x)` and
/// `(Re C_z/alpha, Im C_z/alpha)`.
pub mod kernel {
    pub const SPEED: usize = 0;
    pub const SHEAR: usize = 1;
    pub const JET: usize = 2;
    pub const JET_CARRY: usize = 3;
    pub const LIFT_REAL: usize = 4;
    pub const LIFT_IMAG: usize = 5;
    pub const VERTICAL_REAL: usize = 6;
    pub const VERTICAL_IMAG: usize = 7;
}

/// The Lean coefficient kernels of one along-wind mode at one time, in
/// physical units (the model point multiplies speed, `U chi`, `C_z/alpha`
/// and the surface speed by `k0`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ModeSurrogate {
    pub kernels: [KernelPieces; LEAN_KERNELS],
}

impl ModeSurrogate {
    pub const ZERO: Self = Self {
        kernels: [[[0.0; T9_DEGREE + 1]; T9_ELEMENTS]; LEAN_KERNELS],
    };

    /// All kernels at local coordinate `sigma` of element `e`.
    pub(super) fn at(&self, e: usize, sigma: f64) -> [f64; LEAN_KERNELS] {
        std::array::from_fn(|k| basis::evaluate(&self.kernels[k][e], sigma))
    }

    pub(super) fn is_zero(&self) -> bool {
        self.kernels.iter().flatten().flatten().all(|v| *v == 0.0)
    }
}

/// Mode-free fit of one time, with the relative `L2(ds)` error of each
/// mode-free kernel (zero for a zero kernel).
#[derive(Clone, Copy, Debug)]
pub(super) struct Fit {
    pub pieces: [KernelPieces; Kernels::COUNT],
    pub relative_error: [f64; Kernels::COUNT],
}

/// Panels per profile thickness `delta` and the depth beyond which the
/// profile is below `erfc(20) ~ 5e-176` and treated as zero.
const PANELS_PER_DELTA: f64 = 2.0;
const SUPPORT: f64 = 40.0;
const MAXIMUM_PANELS: usize = 4096;

/// Monomial coefficients of the shifted Legendre polynomials `P_k(2 s - 1)`.
fn shifted_legendre() -> [[f64; T9_DEGREE + 1]; T9_DEGREE + 1] {
    let mut p = [[0.0; T9_DEGREE + 1]; T9_DEGREE + 1];
    p[0][0] = 1.0;
    p[1][0] = -1.0;
    p[1][1] = 2.0;
    for k in 1..T9_DEGREE {
        let a = (2 * k + 1) as f64 / (k + 1) as f64;
        let b = k as f64 / (k + 1) as f64;
        for j in 0..=T9_DEGREE {
            let shifted = if j > 0 { 2.0 * p[k][j - 1] } else { 0.0 };
            p[k + 1][j] = a * (shifted - p[k][j]) - b * p[k - 1][j];
        }
    }
    p
}

fn legendre_values(x: f64) -> [f64; T9_DEGREE + 1] {
    let mut p = [0.0; T9_DEGREE + 1];
    p[0] = 1.0;
    p[1] = x;
    for k in 1..T9_DEGREE {
        p[k + 1] = ((2 * k + 1) as f64 * x * p[k] - k as f64 * p[k - 1]) / (k + 1) as f64;
    }
    p
}

/// Composite 16-point Gauss quadrature of the profile over element `e`, in
/// the element's local coordinate: `(sigma, weight in ds)` nodes covering the
/// part of the element above `SUPPORT` thicknesses, finer than `delta / 2`.
pub(super) fn element_nodes(profile: &StepProfile, e: usize) -> Vec<(f64, f64)> {
    let h = profile.depth;
    let origin = left(e);
    let width = basis::width(e);
    let top = h * (1.0 - (origin + width));
    let bottom = h * (1.0 - origin);
    let cutoff = SUPPORT * profile.delta;
    if profile.delta == 0.0 || top >= cutoff {
        return Vec::new();
    }
    let end = bottom.min(cutoff);
    let panels =
        (((end - top) * PANELS_PER_DELTA / profile.delta).ceil() as usize).clamp(1, MAXIMUM_PANELS);
    let step = (end - top) / panels as f64;
    let mut out = Vec::with_capacity(panels * 2 * GAUSS.len());
    for panel in 0..panels {
        let start = top + panel as f64 * step;
        for &(x, w) in &GAUSS {
            for sign in [-1.0, 1.0] {
                let y = start + 0.5 * step * (1.0 + sign * x);
                let s = 1.0 - y / h;
                out.push(((s - origin) / width, 0.5 * step * w / h));
            }
        }
    }
    out
}

/// Left native node of element `e`: the descriptor's exact Q32 fraction.
pub(super) fn left(e: usize) -> f64 {
    super::super::super::DepthDescriptorV1::NODES_Q32[e] as f64 / 4_294_967_296.0
}

/// The mode-free fit of the profile at one time.
pub(super) fn fit(profile: &StepProfile) -> Fit {
    let monomials = shifted_legendre();
    let mut pieces = [[[0.0; T9_DEGREE + 1]; T9_ELEMENTS]; Kernels::COUNT];
    let mut norm = [0.0; Kernels::COUNT];
    let mut projected = [0.0; Kernels::COUNT];
    for (e, element) in (0..T9_ELEMENTS).map(|e| (e, element_nodes(profile, e))) {
        let width = basis::width(e);
        let mut legendre = [[0.0; T9_DEGREE + 1]; Kernels::COUNT];
        for &(sigma, weight) in &element {
            let values = profile.at(left(e) + width * sigma).to_array();
            let p = legendre_values(2.0 * sigma - 1.0);
            for (k, value) in values.iter().enumerate() {
                norm[k] += weight * value * value;
                for (j, pj) in p.iter().enumerate() {
                    // `weight` is in ds; the local coordinate has dsigma = ds / width.
                    legendre[k][j] += weight / width * value * pj;
                }
            }
        }
        for k in 0..Kernels::COUNT {
            for j in 0..=T9_DEGREE {
                let a = (2 * j + 1) as f64 * legendre[k][j];
                projected[k] += width * a * a / (2 * j + 1) as f64;
                for (i, c) in monomials[j].iter().enumerate() {
                    pieces[k][e][i] += a * c;
                }
            }
        }
    }
    let relative_error = std::array::from_fn(|k| {
        if norm[k] > 0.0 {
            ((norm[k] - projected[k]).max(0.0) / norm[k]).sqrt()
        } else {
            0.0
        }
    });
    Fit {
        pieces,
        relative_error,
    }
}

/// Which volume terms of Lean `driftVolume` a reference solves and declares.
/// Advection and shear are always in; the jet and the lift are optional. The
/// tangential traction is never declared (it is a separate kernel word).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DriftTerms {
    pub jet: bool,
    pub lift: bool,
}

impl DriftTerms {
    /// Advection, shear, jet and lift: the whole kinetic channel.
    pub const KINETIC: Self = Self {
        jet: true,
        lift: true,
    };
    /// Advection and shear only.
    pub const TRANSPORT: Self = Self {
        jet: false,
        lift: false,
    };
}

/// The Lean kernels of the mode `(alpha, q^2)` from the mode-free values
/// `[U, g, J_x, U chi, A0, A2, B0, a, c]`, a linear map:
/// `C_x = A0 + q^2 A2 + i alpha a`, `C_z/alpha = alpha c + i (B0 - nu q^2 f)`;
/// terms left out have zero kernels.
pub(super) fn combine(
    values: [f64; Kernels::COUNT],
    alpha: f64,
    square: f64,
    nu: f64,
    terms: DriftTerms,
) -> [f64; LEAN_KERNELS] {
    let [u, g, jet, carry, lift0, lift2, vertical0, slope2, value2] = values;
    let mut out = [0.0; LEAN_KERNELS];
    out[kernel::SPEED] = u;
    out[kernel::SHEAR] = g;
    if terms.jet {
        out[kernel::JET] = jet;
        out[kernel::JET_CARRY] = carry;
    }
    if terms.lift {
        out[kernel::LIFT_REAL] = lift0 + square * lift2;
        out[kernel::LIFT_IMAG] = alpha * slope2;
        out[kernel::VERTICAL_REAL] = alpha * value2;
        out[kernel::VERTICAL_IMAG] = vertical0 - nu * square * carry;
    }
    out
}

/// The Lean kernels of one mode from the mode-free fit, coefficient by
/// coefficient through [`combine`].
pub(super) fn mode_kernels(
    fit: &Fit,
    alpha: f64,
    square: f64,
    nu: f64,
    terms: DriftTerms,
) -> ModeSurrogate {
    let mut out = ModeSurrogate::ZERO;
    for e in 0..T9_ELEMENTS {
        for i in 0..=T9_DEGREE {
            let values = std::array::from_fn(|k| fit.pieces[k][e][i]);
            for (k, v) in combine(values, alpha, square, nu, terms)
                .into_iter()
                .enumerate()
            {
                out.kernels[k][e][i] = v;
            }
        }
    }
    out
}
