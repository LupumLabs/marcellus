//! Host staging for a fixed Beer-Lambert view of the Hall packet.

mod readback;

pub use readback::{OpticalPixel, VolumeImage, WalkError};

use super::MAX_DIMENSION;
use crate::{
    geom::{Ray, vector::dot},
    mhd::{Frame, Samples},
};
use affectio::Computation;
use alloc::vec::Vec;
use core::fmt;
use hce::{BudgetExceeded, WorkMeter, WorkUsage};

/// Compute entry point `volume`, one 8 × 8 workgroup per tile.
/// Bind the uniform, sample pairs, brick ranges, rays and output in
/// that order at group zero. Encode each word little-endian.
pub const VOLUME_WGSL: &str = include_str!("volumetric.wgsl");
/// A 48-byte result and a 32-byte ray per pixel, up to 1080p.
pub const MAX_VOLUME_PIXELS: u32 = 1920 * 1080;
/// Combined brick or cell visits and quadrature trials per pixel.
pub const MAX_RAY_WORK: u16 = 512;

const SHAPE: [u32; 3] = [32, 16, 16];
const CELLS: usize = 32 * 16 * 16;
const BRICKS: usize = 8 * 4 * 4;
const TRANSFER: [f32; 3] = [0.055, 0.04, 0.53];

/// A forward ray in the packet's dual lattice. The first cell center is
/// the origin. The last is (31, 15, 15). Rays stop at the box boundary.
#[derive(Debug, Clone, Copy)]
pub struct OpticalRay {
    /// Dual coordinates within 128 unit spacings of zero on each axis.
    pub origin: [f32; 3],
    /// Unit direction. A component is zero or at least 2^-48 in magnitude.
    pub direction: [f32; 3],
}

/// A reusable, host-clipped screen in row-major order.
pub struct PacketView {
    extent: [u32; 2],
    rays: Vec<[f32; 8]>,
}

/// How each linear density chord emits light. Both paths use the same
/// analytic integrated density to attenuate subsequent chords.
#[derive(Debug, Clone, Copy)]
pub enum Integration {
    /// One density-weighted source sample per nonempty chord.
    Fixed,
    /// Bisect on estimated error in linear RGB. The target is a local
    /// control in (0, 1], not a certified bound on the image.
    Adaptive {
        /// Relative allocation by emitted mass and chord length.
        target: f32,
    },
}

/// Controls for one packet dispatch.
#[derive(Debug, Clone, Copy)]
pub struct VolumeStyle {
    /// Visit plus trial cap, from one through [`MAX_RAY_WORK`].
    pub max_work: u16,
    /// Emission quadrature.
    pub integration: Integration,
    /// Jump across a brick only if its complete density support is zero.
    pub skip_empty: bool,
}

/// A refused volume pass. Failure never yields partial pixel data.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum VolumeError {
    /// Image size or ray count is out of bounds.
    Extent,
    /// A ray or its clipped interval is unrepresentable.
    Ray(usize),
    /// Invalid visit cap or adaptive target.
    Style,
    /// Expected the packet grid and its two recorded channels.
    Packet,
    /// Unrepresentable or out-of-range current or axial field.
    Sample(usize),
    /// The dispatch or view exceeds the host budget.
    Budget(BudgetExceeded),
    /// Storage was unavailable.
    Allocation,
    /// The host returned the wrong number of bytes.
    Size,
    /// A ray failed or its returned record was inconsistent.
    Pixel {
        /// Row-major index of the first failed pixel.
        index: usize,
        /// Traversal or validation failure.
        reason: WalkError,
    },
}

impl fmt::Display for VolumeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Extent => f.write_str("invalid volume extent or ray count"),
            Self::Ray(i) => write!(f, "invalid volume ray {i}"),
            Self::Style => f.write_str("invalid volume integration controls"),
            Self::Packet => {
                f.write_str("expected a unit Hall packet with current and magnetic channels")
            }
            Self::Sample(i) => write!(f, "invalid optical sample at cell {i}"),
            Self::Budget(e) => e.fmt(f),
            Self::Allocation => f.write_str("volume staging allocation failed"),
            Self::Size => f.write_str("wrong volume readback size"),
            Self::Pixel { index, reason } => write!(f, "volume pixel {index}: {reason}"),
        }
    }
}
impl core::error::Error for VolumeError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Budget(e) => Some(e),
            Self::Pixel { reason, .. } => Some(reason),
            _ => None,
        }
    }
}

fn storage<T>(len: usize) -> Result<Vec<T>, VolumeError> {
    let mut v = Vec::new();
    v.try_reserve_exact(len)
        .map_err(|_| VolumeError::Allocation)?;
    Ok(v)
}

impl PacketView {
    /// Reserve all ray tests before reading origins. Clip with the same
    /// slab ordering as [`Ray`], then narrow the entry position and
    /// duration separately. Interior crossings may coalesce in binary32.
    ///
    /// # Errors
    ///
    /// Refuses excessive dimensions, a nonportable component, a squared
    /// direction norm outside eight binary32 epsilons of one, or an
    /// unrepresentable interval. A later ray error retains the charge.
    pub fn new(
        extent: [u32; 2],
        rays: &[OpticalRay],
        meter: &mut WorkMeter,
    ) -> Result<Self, VolumeError> {
        if !extent.into_iter().all(|d| (1..=MAX_DIMENSION).contains(&d))
            || extent[0] * extent[1] > MAX_VOLUME_PIXELS
            || rays.len() != (extent[0] * extent[1]) as usize
        {
            return Err(VolumeError::Extent);
        }
        let count = rays.len() as u64;
        meter
            .charge(WorkUsage {
                read_words: 3 * count,
                rounds: 1,
                actions: count,
            })
            .map_err(VolumeError::Budget)?;
        let mut output = storage(rays.len())?;
        for (i, ray) in rays.iter().enumerate() {
            output.push(ray.pack().ok_or(VolumeError::Ray(i))?);
        }
        Ok(Self {
            extent,
            rays: output,
        })
    }
    /// Group zero, binding three. Each row holds the clipped origin,
    /// time span, direction and one padding word. Misses have zero span.
    pub fn rays(&self) -> &[[f32; 8]] {
        &self.rays
    }
    /// Width and height in physical pixels.
    pub const fn extent(&self) -> [u32; 2] {
        self.extent
    }
}

impl OpticalRay {
    fn pack(self) -> Option<[f32; 8]> {
        let ray = Ray::new(self.origin, self.direction).ok()?;
        let d = self.direction.map(f64::from);
        // Keep axis and pairwise crossing quotients in binary32 range,
        // including the difference of adjacent direction components.
        if self
            .origin
            .into_iter()
            .any(|x| x.is_subnormal() || x.abs() > 128.)
            || self
                .direction
                .into_iter()
                .any(|x| x != 0. && x.abs() < 1. / (1_u64 << 48) as f32)
            || (dot(d, d) - 1.).abs() > 8. * f64::from(f32::EPSILON)
        {
            return None;
        }
        let Some((entry, duration)) = ray.clipped_span(SHAPE.map(|n| n - 1)) else {
            return Some([0.; 8]);
        };
        let origin = entry.map(|v| v as f32);
        let span = duration as f32;
        if !span.is_normal()
            || entry
                .into_iter()
                .zip(origin)
                .any(|(v, x)| v != 0. && !x.is_normal())
        {
            return None;
        }
        let [x, y, z] = origin;
        let [u, v, w] = self.direction;
        Some([x, y, z, span, u, v, w, 0.])
    }
}

/// One paid dispatch. Keep it until the host has copied its output.
pub struct VolumeDraw<'a> {
    view: &'a PacketView,
    style: VolumeStyle,
    samples: Vec<[f32; 2]>,
    bricks: Vec<[f32; 2]>,
}

impl VolumeDraw<'_> {
    /// Group zero, binding zero, three 16-byte rows.
    pub fn uniform(&self) -> [u32; 12] {
        let [x, y, z] = SHAPE;
        let [j, b, s] = TRANSFER.map(f32::to_bits);
        let [w, h] = self.view.extent;
        let (adapt, target) = match self.style.integration {
            Integration::Fixed => (0, 0),
            Integration::Adaptive { target } => (1, target.to_bits()),
        };
        [
            x,
            y,
            z,
            u32::from(self.style.max_work),
            j,
            b,
            s,
            target,
            w,
            h,
            adapt,
            u32::from(self.style.skip_empty),
        ]
    }
    /// Group zero, binding one. Current magnitude and signed axial field.
    pub fn samples(&self) -> &[[f32; 2]] {
        &self.samples
    }
    /// Group zero, binding two. Minimum and maximum density per brick.
    pub fn bricks(&self) -> &[[f32; 2]] {
        &self.bricks
    }
    /// The camera and target extent bound to this dispatch.
    pub const fn view(&self) -> &PacketView {
        self.view
    }
    /// Exact length of the output storage binding, in bytes.
    pub fn output_bytes(&self) -> usize {
        self.view.rays.len() * 48
    }
}

impl VolumeStyle {
    /// Plan a Beer-Lambert view from recorded current magnitude in `[0, 1]`
    /// A/m² and signed Bz in `[-0.15, 0.15]` T. The transfer uses reference
    /// levels 0.055 A/m², 0.04 T and extinction 0.53 per unit distance.
    ///
    /// Reserve staging, worst-case traversal and complete readback before
    /// reading a sample. Each visit reserves a brick and up to five
    /// four-corner interpolations. Each pixel also pays for the packed
    /// ray, the six returned words and the host's recheck of its ray.
    /// Later errors retain this charge.
    ///
    /// Once prepared, the draw owns the converted field and borrows
    /// only the camera. The recording may advance before readback.
    pub fn draw<'a, 'view: 'a>(
        self,
        frame: &'a Frame,
        view: &'view PacketView,
    ) -> Computation<'a, (), WorkMeter, Result<VolumeDraw<'view>, VolumeError>> {
        Computation::defer(move |(), meter| self.prepare(frame, view, meter))
    }
    fn prepare<'a>(
        self,
        frame: &Frame,
        view: &'a PacketView,
        meter: &mut WorkMeter,
    ) -> Result<VolumeDraw<'a>, VolumeError> {
        if !(1..=MAX_RAY_WORK).contains(&self.max_work)
            || matches!(self.integration, Integration::Adaptive{target} if !target.is_normal() || target<=0. || target>1.)
        {
            return Err(VolumeError::Style);
        }
        if frame.grid().extents() != SHAPE
            || frame.origin() != [0.; 3]
            || frame.spacing() != [1.; 3]
        {
            return Err(VolumeError::Packet);
        }
        let Some(Samples::Vector(b)) = frame.samples("magnetic_field") else {
            return Err(VolumeError::Packet);
        };
        let Some(Samples::Scalar(j)) = frame.samples("current_density_magnitude") else {
            return Err(VolumeError::Packet);
        };
        let pixels = view.rays.len() as u64;
        let cap = u64::from(self.max_work);
        let support = (125 * BRICKS) as u64;
        meter
            .charge(WorkUsage {
                read_words: 2 * CELLS as u64 + support + pixels * (4 + 21 * cap + 6 + 4),
                actions: CELLS as u64 + support + pixels * (2 + 5 * cap),
                rounds: 3 + cap,
            })
            .map_err(VolumeError::Budget)?;
        let mut samples = storage(CELLS)?;
        for (index, (&density, field)) in j.iter().zip(b).enumerate() {
            let tint = field[2];
            let pair = [density as f32, tint as f32];
            if !(0.0..=1.).contains(&density)
                || tint.abs() > 0.15
                || (density != 0. && !pair[0].is_normal())
                || (tint != 0. && !pair[1].is_normal())
            {
                return Err(VolumeError::Sample(index));
            }
            samples.push(pair);
        }
        let mut bricks = storage(BRICKS)?;
        // The last cube in a brick also uses the next brick's low face.
        let [nx, ny, nz] = SHAPE.map(|v| v as usize);
        for z in (0..nz - 1).step_by(4) {
            for y in (0..ny - 1).step_by(4) {
                for x in (0..nx - 1).step_by(4) {
                    let mut lo = 1_f32;
                    let mut hi = 0_f32;
                    for k in z..=(z + 4).min(nz - 1) {
                        for j in y..=(y + 4).min(ny - 1) {
                            for i in x..=(x + 4).min(nx - 1) {
                                let value = samples[i + nx * (j + ny * k)][0];
                                lo = lo.min(value);
                                hi = hi.max(value);
                            }
                        }
                    }
                    bricks.push([lo, hi]);
                }
            }
        }
        Ok(VolumeDraw {
            view,
            style: self,
            samples,
            bricks,
        })
    }
}
