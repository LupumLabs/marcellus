//! The half-space step profile of a wind stress switched on at the layer's
//! onset and the mode-free coefficient kernels of the drift load,
//! as functions of native depth `s` (bottom `0`), with
//! `y = h (1 - s)` the depth below the surface, `delta = sqrt(nu tau)`,
//! `x = y / (2 delta)`:
//!
//! ```text
//! G = S erfc(x)    U = 2 S delta ierfc(x)    H = U_zz = S exp(-x^2) / (sqrt(pi) delta)
//! chi = 1 - (y/h)^3, chi' = 3 y^2/h^3, chi'' = -6 y/h^3, chi''' = 6/h^3   (d/dz = -d/dy)
//! J_x = (chi - 1) G + U chi'                  f = U chi
//! A0 = nu (-2 H chi' - 3 G chi'' - U chi''')   A2 = nu (G chi + U chi')
//! B0 = nu (2 G chi' + U chi'')                 a = U^2 chi'      c = U^2 chi
//! ```
//!
//! Per mode `(alpha, q)` the Lean kernels are `C_x = A0 + q^2 A2 + i alpha a`
//! and `C_z / alpha = (B0 - nu q^2 f) i + alpha c`. Floats; no bound is claimed.
use std::f64::consts::PI;

/// Continued-fraction depth of `erfc` for `x >= 1.5`: relative error below
/// `2e-15` there (checked against an independent `erfc` in the tests).
const FRACTION_DEPTH: usize = 80;
/// Below this argument the Taylor series of `erf` is used.
const SERIES_LIMIT: f64 = 1.5;

/// `(erfc(x), ierfc(x))` for `x >= 0`, `ierfc(x) = exp(-x^2)/sqrt(pi) - x erfc(x)`.
/// Above the series limit both come from one continued fraction
/// `erfc = e/t0`, `t0 = x + (1/2)/t1`, so `ierfc = e/(2 t0 t1)` has no
/// cancellation (`e = exp(-x^2)/sqrt(pi)`).
pub(super) fn erfc_pair(x: f64) -> (f64, f64) {
    debug_assert!(x >= 0.0);
    let e = (-x * x).exp() / PI.sqrt();
    if x < SERIES_LIMIT {
        let mut sum = 0.0;
        let mut term = x;
        let mut n = 0.0;
        loop {
            let add = term / (2.0 * n + 1.0);
            sum += add;
            if add.abs() <= 1e-17 * sum.abs() {
                break;
            }
            n += 1.0;
            term *= -x * x / n;
        }
        let erfc = 1.0 - 2.0 / PI.sqrt() * sum;
        return (erfc, e - x * erfc);
    }
    let mut t = x;
    for k in (2..=FRACTION_DEPTH).rev() {
        t = x + 0.5 * k as f64 / t;
    }
    let t1 = t;
    let t0 = x + 0.5 / t1;
    (e / t0, e / (2.0 * t0 * t1))
}

/// Mode-free kernel values at one depth.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(super) struct Kernels {
    /// Drift speed `U`, m/s.
    pub speed: f64,
    /// Drift shear `g = G`, 1/s.
    pub shear: f64,
    /// `J_x`, 1/s.
    pub jet: f64,
    /// `f = U chi`, m/s.
    pub carry: f64,
    /// `A0`, 1/s^2: `Re C_x = A0 + q^2 A2`.
    pub lift0: f64,
    /// `A2`, m^2/s^2.
    pub lift2: f64,
    /// `B0`, m/s^2: `Im (C_z / alpha) = B0 - nu q^2 f`.
    pub vertical0: f64,
    /// `a = U^2 chi'`, m/s^2: `Im C_x = alpha a`.
    pub square_slope: f64,
    /// `c = U^2 chi`, m^2/s^2: `Re (C_z / alpha) = alpha c`.
    pub square_value: f64,
}

impl Kernels {
    pub const COUNT: usize = 9;

    pub(super) fn to_array(self) -> [f64; Self::COUNT] {
        [
            self.speed,
            self.shear,
            self.jet,
            self.carry,
            self.lift0,
            self.lift2,
            self.vertical0,
            self.square_slope,
            self.square_value,
        ]
    }
}

/// The step profile of one layer at one profile age `tau = t - onset`.
#[derive(Clone, Copy, Debug)]
pub(super) struct StepProfile {
    pub shear: f64,
    pub nu: f64,
    pub depth: f64,
    /// `delta = sqrt(nu tau)`; zero at and before the onset.
    pub delta: f64,
}

impl StepProfile {
    pub fn new(shear: f64, nu: f64, depth: f64, age: f64) -> Self {
        Self {
            shear,
            nu,
            depth,
            delta: (nu * age.max(0.0)).sqrt(),
        }
    }

    /// Surface speed `U_s = 2 S delta / sqrt(pi)`; zero for a layer of zero
    /// thickness, whatever the shear.
    pub fn surface_speed(&self) -> f64 {
        if self.delta == 0.0 || self.shear == 0.0 {
            return 0.0;
        }
        2.0 * self.shear * self.delta / PI.sqrt()
    }

    /// The kernels at native depth `s`; zero for a layer of zero thickness.
    pub fn at(&self, s: f64) -> Kernels {
        if self.delta == 0.0 || self.shear == 0.0 {
            return Kernels::default();
        }
        let h = self.depth;
        let y = h * (1.0 - s);
        let x = y / (2.0 * self.delta);
        let (erfc, ierfc) = erfc_pair(x);
        let g = self.shear * erfc;
        let u = 2.0 * self.shear * self.delta * ierfc;
        let curvature = self.shear * (-x * x).exp() / (PI.sqrt() * self.delta);
        let h3 = h * h * h;
        let chi = 1.0 - y * y * y / h3;
        let chi1 = 3.0 * y * y / h3;
        let chi2 = -6.0 * y / h3;
        let chi3 = 6.0 / h3;
        let nu = self.nu;
        Kernels {
            speed: u,
            shear: g,
            jet: (chi - 1.0) * g + u * chi1,
            carry: u * chi,
            lift0: nu * (-2.0 * curvature * chi1 - 3.0 * g * chi2 - u * chi3),
            lift2: nu * (g * chi + u * chi1),
            vertical0: nu * (2.0 * g * chi1 + u * chi2),
            square_slope: u * u * chi1,
            square_value: u * u * chi,
        }
    }
}
