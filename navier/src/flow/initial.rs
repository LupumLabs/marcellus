//! Initial velocities, as closures of a component and a position.
//!
//! Each suits [`Flow::new`](super::Flow::new), which removes the divergence that
//! sampling leaves. Those that solve the equations also serve as references.

use std::f64::consts::TAU;

use super::{Length, Viscosity, WallSpeed};

/// The Taylor-Green vortex carried by a `mean` flow, at `time`: an exact
/// solution on a periodic box of side `2 pi`.
///
/// `u = U + e sin(x - U t) cos(y - V t)`, `v = V - e cos(x - U t) sin(y - V t)`
/// with `e = exp(-2 nu t)`.
pub fn taylor_green(
    mean: [f64; 2],
    viscosity: Viscosity,
    time: f64,
) -> impl Fn(usize, [f64; 2]) -> f64 {
    let decay = (-2.0 * (viscosity.get() * time)).exp();
    move |axis, position| {
        let [x, y] = [0, 1].map(|b| position[b] - mean[b] * time);
        let vortex = if axis == 0 {
            x.sin() * y.cos()
        } else {
            -x.cos() * y.sin()
        };
        mean[axis] + decay * vortex
    }
}

/// The classical three-dimensional Taylor-Green vortex on a periodic box of side
/// `2 pi`. It breaks down into small scales; no closed form follows it.
///
/// `u = sin x cos y cos z`, `v = -cos x sin y cos z`, `w = 0`.
pub fn taylor_green_3d() -> impl Fn(usize, [f64; 3]) -> f64 {
    |axis, [x, y, z]| match axis {
        0 => x.sin() * y.cos() * z.cos(),
        1 => -x.cos() * y.sin() * z.cos(),
        _ => 0.0,
    }
}

/// The Arnold-Beltrami-Childress flow on a periodic box of side `2 pi`. Its
/// vorticity equals its velocity, so convection is a gradient and the flow only
/// decays, by `exp(-nu t)`.
///
/// `u = a sin z + c cos y`, `v = b sin x + a cos z`, `w = c sin y + b cos x`.
pub fn abc([a, b, c]: [f64; 3]) -> impl Fn(usize, [f64; 3]) -> f64 {
    move |axis, [x, y, z]| match axis {
        0 => a * z.sin() + c * y.cos(),
        1 => b * x.sin() + a * z.cos(),
        _ => c * y.sin() + b * x.cos(),
    }
}

/// A vortex with a Gaussian core.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Vortex {
    pub centre: [f64; 2],
    /// In m²/s, positive if counterclockwise.
    pub circulation: f64,
    /// The radius at which the vorticity has fallen to `1/e` of its peak.
    /// Viscosity widens it as `core² + 4 nu t`.
    pub core: Length,
}

/// Two Lamb-Oseen vortices, each with the azimuthal speed
/// `circulation / (2 pi r) (1 - exp(-r² / core²))`.
///
/// Suits a box much wider than the pair. Opposite circulations make the pair
/// travel, equal ones make it turn. The field is not periodic: what does not
/// match across the ends is removed as divergence or stays as a weak shear, and
/// both fall with the width of the box.
pub fn lamb_oseen_pair(pair: [Vortex; 2]) -> impl Fn(usize, [f64; 2]) -> f64 {
    move |axis, position| {
        pair.iter()
            .map(|vortex| vortex.velocity(axis, position))
            .sum()
    }
}

impl Vortex {
    fn velocity(&self, axis: usize, position: [f64; 2]) -> f64 {
        let [x, y] = [0, 1].map(|b| position[b] - self.centre[b]);
        let (radius, core) = (x.hypot(y), self.core.get());
        let square = (radius / core).powi(2);
        let share = -(-square).exp_m1();
        // Outside the core the radius sets the speed, since the square can overflow.
        // Inside, `(1 - exp(-s)) / s` tends to one at the centre.
        let (length, profile) = if square > 1.0 {
            (radius, share)
        } else if square > 0.0 {
            (core, share / square)
        } else {
            (core, 1.0)
        };
        let arm = if axis == 0 { -y } else { x };
        self.circulation / (TAU * length) * (arm / length) * profile
    }
}

/// Two shear layers that roll up by the Kelvin-Helmholtz instability.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct ShearLayers {
    /// Half the speed difference across a layer, in m/s.
    pub speed: f64,
    /// The length over which `tanh` turns the flow around.
    pub thickness: Length,
    /// Amplitude in m/s of the sinusoidal cross flow that seeds the instability.
    pub seed: f64,
    /// Periods of the seed along axis 0.
    pub waves: u32,
}

/// `u = speed tanh((y - H/4) / thickness)` in the lower half, its mirror image in
/// the upper half, and `v = seed sin(2 pi waves x / L)`.
///
/// Suits a periodic box of the given `lengths`, with `thickness` well below
/// `H/4`: the profile then meets itself across the ends.
pub fn shear_layers(lengths: [Length; 2], layers: ShearLayers) -> impl Fn(usize, [f64; 2]) -> f64 {
    let [length, height] = lengths.map(Length::get);
    move |axis, [x, y]| {
        if axis == 0 {
            let above = y.min(height - y) - 0.25 * height;
            layers.speed * (above / layers.thickness.get()).tanh()
        } else {
            layers.seed * (TAU * f64::from(layers.waves) * x / length).sin()
        }
    }
}

/// The steady flow that a `force` along axis 0 drives between still walls a
/// `height` apart: `u = force y (height - y) / (2 nu)`.
///
/// Suits [`Domain::channel`](super::Domain::channel) with that force and a
/// viscosity above zero. The discrete steady flow is faster by
/// `force h² / (8 nu)` everywhere, where `h` is the spacing across the channel.
pub fn poiseuille<const D: usize>(
    height: Length,
    force: f64,
    viscosity: Viscosity,
) -> impl Fn(usize, [f64; D]) -> f64 {
    along_axis_0(move |y| 0.5 * (force * y) / viscosity.get() * (height.get() - y))
}

/// The steady flow between a still wall and one a `height` above it that slides
/// along axis 0: `u = speed y / height`. Steady on the grid as well.
///
/// Suits [`Domain::couette`](super::Domain::couette).
pub fn couette<const D: usize>(
    height: Length,
    speed: WallSpeed,
) -> impl Fn(usize, [f64; D]) -> f64 {
    along_axis_0(move |y| speed.get() * (y / height.get()))
}

fn along_axis_0<const D: usize>(profile: impl Fn(f64) -> f64) -> impl Fn(usize, [f64; D]) -> f64 {
    move |axis, position| if axis == 0 { profile(position[1]) } else { 0.0 }
}
