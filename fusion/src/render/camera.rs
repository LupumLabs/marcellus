//! Orthographic projection shared by the fixed geometry passes.

use super::MAX_DIMENSION;
use crate::geom::TraceError;
use crate::geom::vector::{cross, dot};
use alloc::vec::Vec;
use core::fmt;
use hce::{BudgetExceeded, ExactSum64, WorkUsage};

/// A right-handed orthographic camera with a centered depth interval.
/// Positions are projected about the center before binary32 upload.
#[derive(Clone, Copy, Debug)]
pub struct Orthographic {
    center: [f64; 3],
    axes: [[f32; 3]; 3],
    gain: [f32; 3],
    extent: [u32; 2],
}

/// Reasons to refuse a geometry pass before submission.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum DrawError {
    /// A viewport dimension is zero or exceeds [`MAX_DIMENSION`].
    Extent,
    /// The camera contains an invalid center or projection span.
    Camera,
    /// The supplied camera axes are not right-handed orthonormal vectors.
    Basis,
    /// Material parameters exceed their domain.
    Material,
    /// Sample counts do not match the mesh.
    Shape,
    /// Invalid or unrepresentable sample at the given vertex.
    Sample(usize),
    /// Two different vertices coincide after conversion.
    Coincident,
    /// An oriented triangle is inverted or unresolved after conversion.
    Winding(usize),
    /// A ribbon batch must have at least one seed and at most [`super::MAX_RIBBONS`].
    Seeds,
    /// A signed step or step count exceeds the tracer's limits.
    Step,
    /// The narrowest nonzero taper can collapse in clip space.
    Width,
    /// A fieldline could not be traced from the given seed index.
    Trace {
        /// Zero-based seed index.
        seed: usize,
        /// Validation, visibility or integration failure.
        reason: TraceError,
    },
    /// A segment is unresolved or its expanded triangles could fold.
    Segment {
        /// Zero-based seed index.
        seed: usize,
        /// Zero-based point index within the expanded path.
        point: usize,
    },
    /// The meter could not reserve a complete pass.
    Budget(BudgetExceeded),
    /// Bounded scratch or result storage was unavailable.
    Allocation,
}

impl fmt::Display for DrawError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Extent => f.write_str("invalid viewport dimensions"),
            Self::Camera => f.write_str("invalid camera center or span"),
            Self::Basis => f.write_str("invalid camera basis"),
            Self::Material => f.write_str("invalid material parameters"),
            Self::Shape => f.write_str("inconsistent mesh samples"),
            Self::Sample(i) => write!(f, "unrepresentable geometry sample {i}"),
            Self::Coincident => f.write_str("distinct vertices coincide on upload"),
            Self::Winding(i) => write!(f, "unresolved winding at triangle {i}"),
            Self::Seeds => f.write_str("invalid ribbon seed count"),
            Self::Step => f.write_str("invalid ribbon step or count"),
            Self::Width => f.write_str("ribbon width below projection precision"),
            Self::Trace { seed, reason } => write!(f, "fieldline {seed}: {reason}"),
            Self::Segment { seed, point } => write!(f, "unresolved ribbon {seed} at point {point}"),
            Self::Budget(reason) => reason.fmt(f),
            Self::Allocation => f.write_str("geometry staging allocation failed"),
        }
    }
}

impl core::error::Error for DrawError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Budget(error) => Some(error),
            Self::Trace { reason, .. } => Some(reason),
            _ => None,
        }
    }
}

impl Orthographic {
    /// Use physical units for the center and full width, height and depth.
    /// The basis rows are right, up and toward the eye. Squared lengths and
    /// mutual dot products must be within eight binary32 epsilons of ideal.
    /// Nonzero axis components must remain normal on upload.
    ///
    /// # Errors
    ///
    /// Rejects non-finite centers, invalid axes, unrepresentable scales and
    /// viewport dimensions outside 1 through [`MAX_DIMENSION`] pixels.
    pub fn new(
        center: [f64; 3],
        axes: [[f32; 3]; 3],
        span: [f32; 3],
        extent: [u32; 2],
    ) -> Result<Self, DrawError> {
        if !extent.into_iter().all(|x| (1..=MAX_DIMENSION).contains(&x)) {
            return Err(DrawError::Extent);
        }
        let gain = [2. / span[0], 2. / span[1], 1. / span[2]];
        if !center.into_iter().all(f64::is_finite) || !gain.into_iter().all(positive) {
            return Err(DrawError::Camera);
        }
        let unit = axes.map(|a| a.map(f64::from));
        let tolerance = 8. * f64::from(f32::EPSILON);
        for (i, &u) in unit.iter().enumerate() {
            if !axes[i].into_iter().all(|x| x == 0. || x.is_normal())
                || (dot(u, u) - 1.).abs() > tolerance
                || unit[..i].iter().any(|&v| dot(u, v).abs() > tolerance)
            {
                return Err(DrawError::Basis);
            }
        }
        let [right, up, eye] = unit;
        if dot(cross(right, up), eye) <= 0. {
            return Err(DrawError::Basis);
        }
        Ok(Self {
            center,
            axes,
            gain,
            extent,
        })
    }

    /// Admitted pixels per view. A pass may use up to four coverage samples per pixel.
    pub const fn extent(self) -> [u32; 2] {
        self.extent
    }

    pub(super) fn uniform(self, material: [f32; 4]) -> [[f32; 4]; 4] {
        let axis = |i: usize| {
            let [x, y, z] = self.axes[i];
            [x, y, z, self.gain[i]]
        };
        [axis(0), axis(1), axis(2), material]
    }

    pub(super) fn planar_gain(self) -> [f32; 2] {
        [self.gain[0], self.gain[1]]
    }

    pub(super) fn plane(self) -> [[f64; 3]; 2] {
        [self.axes[0], self.axes[1]].map(|row| row.map(f64::from))
    }

    pub(super) fn rotate(self, vector: [f64; 3]) -> [f64; 3] {
        self.axes.map(|axis| dot(axis.map(f64::from), vector))
    }

    // Subtract uploaded endpoints before dividing. Unscaling absolute
    // coordinates can bury an edge in the rounding of a large offset.
    pub(super) fn unscale_edge(self, edge: [f64; 3]) -> [f64; 3] {
        core::array::from_fn(|i| edge[i] / f64::from(self.gain[i]))
    }

    pub(super) fn position(
        self,
        point: [f64; 3],
        planar_padding: f32,
        index: usize,
    ) -> Result<[f32; 3], DrawError> {
        self.project(point, [1.; 3], planar_padding, index)
    }

    pub(super) fn project(
        self,
        point: [f64; 3],
        spacing: [f64; 3],
        planar_padding: f32,
        index: usize,
    ) -> Result<[f32; 3], DrawError> {
        let mut xyz = [0.; 3];
        for (i, word) in xyz.iter_mut().enumerate() {
            // The product of two binary32 coefficients fits in binary64.
            // Sum before rounding so even a deep, rotated view keeps its
            // transverse offsets when the large terms cancel.
            let mut sum = ExactSum64::ZERO;
            let gain = f64::from(self.gain[i]);
            for (((p, c), a), step) in point
                .into_iter()
                .zip(self.center)
                .zip(self.axes[i])
                .zip(spacing)
            {
                let coefficient = f64::from(a) * gain;
                // The two binary32 factors give at most 48 significant bits.
                // Split into two 24-bit parts before multiplying by the
                // binary32 spacing. Both products are exact in binary64.
                let hi = f64::from_bits(coefficient.to_bits() & (!0_u64 << 29));
                let lo = coefficient - hi;
                sum.add_product(p, hi * step)
                    .and_then(|()| sum.add_product(p, lo * step))
                    .map_err(|_| DrawError::Sample(index))?;
                sum.sub_product(c, coefficient)
                    .map_err(|_| DrawError::Sample(index))?;
            }
            *word = sum.to_f64() as f32;
            let padding = if i < 2 { planar_padding } else { 0. };
            if (!sum.is_zero() && !word.is_normal())
                || f64::from(word.abs()) + gain * f64::from(padding) > f64::from(f32::MAX) / 8.
            {
                return Err(DrawError::Sample(index));
            }
        }
        Ok(xyz)
    }

    // No occlusion assumptions. Even a sliver can cross the entire viewport.
    pub(super) fn work(self, reads: u64, actions: u64, rounds: u64, triangles: usize) -> WorkUsage {
        let [w, h] = self.extent.map(u64::from);
        WorkUsage {
            read_words: reads,
            actions: actions + 4 * w * h * triangles as u64,
            rounds,
        }
    }
}

// Shoelace sum over unrounded coordinate expansions.
pub(super) fn screen_sign<const N: usize>([a, b, c]: [[[f64; N]; 2]; 3]) -> i8 {
    let mut sum = ExactSum64::ZERO;
    for ([x, y], [s, t]) in [(a, b), (b, c), (c, a)] {
        for i in 0..N {
            for j in 0..N {
                sum.add_product(x[i], t[j]).expect("bounded screen area");
                sum.sub_product(y[i], s[j]).expect("bounded screen area");
            }
        }
    }
    sum.signum()
}

pub(super) fn positive(value: f32) -> bool {
    value > 0. && value.is_normal()
}

pub(super) fn unit(value: f32) -> bool {
    value == 0. || (positive(value) && value <= 1.)
}

pub(super) fn storage<T>(count: usize) -> Result<Vec<T>, DrawError> {
    let mut v = Vec::new();
    v.try_reserve_exact(count)
        .map_err(|_| DrawError::Allocation)?;
    Ok(v)
}
