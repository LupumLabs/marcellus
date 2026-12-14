//! The volume terms of Lean `driftVolume` (advection, shear, jet, lift) of
//! one along-wind mode at one time, tested on the T9 test velocities.
//!
//! A test `x` of phase `p` with slope `v_i` and value `w_i = K v_i`, a state
//! of slopes `(f_0, f_1)`, values `F = K f`, top values `z = F(1)` and height
//! `eta`; `J P = (P_1, -P_0)`, `omega = rho / (q^2 h)`. The `_apply` lemmas of
//! `DriftLoad.lean` read, with the quadratures below exact for the surrogate:
//!
//! ```text
//! b_0 = alpha (-D c_1 + L_a eta_0 - L_b eta_1)
//! b_1 = alpha ( D c_0 + L_b eta_0 + L_a eta_1)
//! D_ij = int rho h U w_i w_j + omega U v_i v_j + (rho/q^2) g (w_j(1) - w_j) v_i
//!        + [int (rho/q^2) J_x v_i + rho h (U chi) w_i] w_j(1)
//! L_a  = int (rho/q^2) Im C_x v_i + rho h Re(C_z/alpha) w_i
//! L_b  = int (rho/q^2) Re C_x v_i - rho h Im(C_z/alpha) w_i
//! ```
//!
//! `b_p[i]` is `driftVolume c (stateInclusion C) x` for the test of phase
//! `p` and coordinate `i`: advection (`U`), shear (`g` on the tail of the
//! state slope), jet (`(J_x, U chi)` on `-J z`) and lift (on `eta`).
use super::super::super::{PiecewiseOperator, T9_DOF, linalg};
use super::surrogate::{ModeSurrogate, kernel};
use crate::free_surface::response::Phase;

/// Galerkin drift operator of one mode at one time, unnormalized: physical
/// units of the mass form times a rate.
#[derive(Clone, Debug)]
pub(super) struct DriftOperator {
    pub alpha: f64,
    /// `D`, row-major `T9_DOF x T9_DOF`.
    pub kinetic: Vec<f64>,
    pub in_phase: [f64; T9_DOF],
    pub turned: [f64; T9_DOF],
}

impl DriftOperator {
    pub fn assemble(operator: &PiecewiseOperator, mode: usize, surrogate: &ModeSurrogate) -> Self {
        let [h, rho, ..] = operator.parameters.values();
        let mat = &operator.matrices[mode];
        let alpha = mat.wave[0];
        let mass = rho * h;
        let omega = rho * h / mat.relative;
        let slope = rho / mat.square;
        let top = &operator.geometry.top_w;
        let n = T9_DOF;
        let mut kinetic = vec![0.0; n * n];
        let mut jet = [0.0; T9_DOF];
        let mut in_phase = [0.0; T9_DOF];
        let mut turned = [0.0; T9_DOF];
        if !surrogate.is_zero() {
            for point in &operator.geometry.points {
                let k = surrogate.at(point.element, point.s);
                let (u, g) = (k[kernel::SPEED], k[kernel::SHEAR]);
                for i in 0..n {
                    let (vi, wi) = (point.v[i], point.w[i]);
                    let row = &mut kinetic[i * n..(i + 1) * n];
                    let speed_value = point.weight * mass * u * wi;
                    let speed_slope = point.weight * omega * u * vi;
                    let shear_tail = point.weight * slope * g * vi;
                    for (j, entry) in row.iter_mut().enumerate() {
                        *entry += speed_value * point.w[j]
                            + speed_slope * point.v[j]
                            + shear_tail * (top[j] - point.w[j]);
                    }
                    jet[i] += point.weight
                        * (slope * k[kernel::JET] * vi + mass * k[kernel::JET_CARRY] * wi);
                    in_phase[i] += point.weight
                        * (slope * k[kernel::LIFT_IMAG] * vi
                            + mass * k[kernel::VERTICAL_REAL] * wi);
                    turned[i] += point.weight
                        * (slope * k[kernel::LIFT_REAL] * vi
                            - mass * k[kernel::VERTICAL_IMAG] * wi);
                }
            }
            for i in 0..n {
                for j in 0..n {
                    kinetic[i * n + j] += jet[i] * top[j];
                }
            }
        }
        Self {
            alpha,
            kinetic,
            in_phase,
            turned,
        }
    }

    pub fn is_zero(&self) -> bool {
        self.alpha == 0.0
            || (self.kinetic.iter().all(|v| *v == 0.0)
                && self.in_phase.iter().chain(&self.turned).all(|v| *v == 0.0))
    }

    /// `b_p`, the drift volume tested on every coordinate of both phases.
    pub fn load(&self, slopes: &[Phase; T9_DOF], height: Phase) -> [[f64; T9_DOF]; 2] {
        let n = T9_DOF;
        let product = |phase: usize, i: usize| -> f64 {
            self.kinetic[i * n..(i + 1) * n]
                .iter()
                .zip(slopes)
                .map(|(d, c)| d * c[phase])
                .sum()
        };
        let a = self.alpha;
        let mut out = [[0.0; T9_DOF]; 2];
        let [real, imaginary] = &mut out;
        for (i, (real, imaginary)) in real.iter_mut().zip(imaginary).enumerate() {
            *real =
                a * (-product(1, i) + self.in_phase[i] * height[0] - self.turned[i] * height[1]);
            *imaginary =
                a * (product(0, i) + self.turned[i] * height[0] + self.in_phase[i] * height[1]);
        }
        out
    }

    /// The operator in the mass-normalized coordinates `y = L^T c`,
    /// `zeta = sqrt(R) eta` of the Radau plan: `alpha L^-1 D L^-T` and
    /// `alpha L^-1 L_a / sqrt(R)`, `alpha L^-1 L_b / sqrt(R)`.
    pub fn normalized(&self, cholesky: &[f64], restoring: f64) -> NormalizedDrift {
        let n = T9_DOF;
        let mut right = vec![0.0; n * n];
        for i in 0..n {
            let row: [f64; T9_DOF] = std::array::from_fn(|j| self.kinetic[i * n + j]);
            let solved = linalg::lower(cholesky, &row);
            right[i * n..(i + 1) * n].copy_from_slice(&solved);
        }
        let mut kinetic = vec![0.0; n * n];
        for j in 0..n {
            let column: [f64; T9_DOF] = std::array::from_fn(|i| right[i * n + j]);
            let solved = linalg::lower(cholesky, &column);
            for i in 0..n {
                kinetic[i * n + j] = self.alpha * solved[i];
            }
        }
        let scale = self.alpha / restoring.sqrt();
        NormalizedDrift {
            kinetic,
            in_phase: linalg::lower(cholesky, &self.in_phase).map(|v| scale * v),
            turned: linalg::lower(cholesky, &self.turned).map(|v| scale * v),
        }
    }
}

/// The drift operator in the plan's normalized coordinates.
#[derive(Clone, Debug)]
pub(super) struct NormalizedDrift {
    pub kinetic: Vec<f64>,
    pub in_phase: [f64; T9_DOF],
    pub turned: [f64; T9_DOF],
}

impl NormalizedDrift {
    /// No drift at a stage time (before the onset).
    pub fn zero() -> Self {
        Self {
            kinetic: vec![0.0; T9_DOF * T9_DOF],
            in_phase: [0.0; T9_DOF],
            turned: [0.0; T9_DOF],
        }
    }
}
