//! Bounded triangle uploads for translucent, oriented isosurfaces.

use super::camera::{DrawError, Orthographic, positive, screen_sign, storage, unit};
use crate::geom::{
    Surface,
    vector::{cross, delta, dot},
};
use affectio::Computation;
use alloc::vec::Vec;
use hce::{ExactSum64, WorkMeter};

/// Triangle list with `shell_vertex` and `shell_fragment`. Blend straight alpha
/// in linear light with counterclockwise fronts, culling off and no depth writes.
pub const SHELL_WGSL: &str = concat!(
    include_str!("camera.wgsl"),
    "\n",
    include_str!("marching_tets.wgsl")
);

/// Material for a signed, linearly interpolated tint over an oriented surface.
#[derive(Clone, Copy, Debug)]
pub struct ShellStyle {
    /// Symmetric saturation level of the secondary channel.
    pub limit: f32,
    /// Fraction of the shader's glass opacity to retain, in the unit interval.
    pub opacity: f32,
}

/// A complete triangle list. An empty list requires no upload or draw.
pub struct ShellDraw {
    extent: [u32; 2],
    uniform: [[f32; 4]; 4],
    vertices: Vec<[f32; 7]>,
    triangles: Vec<[u32; 3]>,
}

impl ShellDraw {
    /// Admitted target dimensions in pixels.
    pub const fn extent(&self) -> [u32; 2] {
        self.extent
    }

    /// Group zero, binding zero. Encode each of the four rows little-endian.
    pub fn uniform(&self) -> &[[f32; 4]; 4] {
        &self.uniform
    }

    /// Projected x and y, signed depth toward the eye in full spans,
    /// increasing-field world normal and tint divided by its saturation
    /// level. Saturation follows interpolation at covered locations.
    /// Use Float32x3, Float32x3, Float32 at locations 0, 1, 2 with stride 28.
    pub fn vertices(&self) -> &[[f32; 7]] {
        &self.vertices
    }

    /// Back-to-front centroid order with original winding and source-order ties.
    /// This is a transparency approximation for intersecting depth intervals.
    pub fn triangles(&self) -> &[[u32; 3]] {
        &self.triangles
    }
}

impl ShellStyle {
    /// Plan one draw with one tint sample per extracted surface vertex.
    /// The meter reserves staging, logarithmic sort passes, and four
    /// coverage samples per pixel per triangle without assuming occlusion.
    /// A sample or winding refusal retains the reservation.
    pub fn draw<'a>(
        self,
        camera: Orthographic,
        surface: &'a Surface,
        tint: &'a [f32],
    ) -> Computation<'a, (), WorkMeter, Result<ShellDraw, DrawError>> {
        Computation::defer(move |(), meter| self.prepare(camera, surface, tint, meter))
    }

    fn prepare(
        self,
        camera: Orthographic,
        surface: &Surface,
        tint: &[f32],
        meter: &mut WorkMeter,
    ) -> Result<ShellDraw, DrawError> {
        if !positive(self.limit) || !unit(self.opacity) {
            return Err(DrawError::Material);
        }
        let n = surface.vertices().len();
        let m = surface.triangles().len();
        if tint.len() != n {
            return Err(DrawError::Shape);
        }
        let passes = |n: usize| u64::from(n.max(1).next_power_of_two().ilog2());
        let rounds = passes(n) + passes(m) + 2;
        // Seven vertex words and three indices plus a second read of
        // the original positions for each triangle's orientation test.
        let reads = 7 * n as u64 + 12 * m as u64;
        let actions = (1 + passes(n)) * n as u64 + (2 + passes(m)) * m as u64;
        meter
            .charge(camera.work(reads, actions, rounds, m))
            .map_err(DrawError::Budget)?;
        let mut vertices = storage(n)?;
        for (index, (v, &color)) in surface.vertices().iter().zip(tint).enumerate() {
            let [x, y, z] = camera.position(v.position, 0., index)?;
            let [nx, ny, nz] = v.normal.map(|v| v as f32);
            // Normalize before interpolation. A device may flush a small
            // interpolated signal to zero even with normal endpoints.
            let tint = color / self.limit;
            if color != 0.
                && (!color.is_normal() || !tint.is_normal() || tint.abs() > f32::MAX / 8.)
            {
                return Err(DrawError::Sample(index));
            }
            vertices.push([x, y, z, nx, ny, nz, tint]);
        }
        check_unique(&vertices)?;
        let mut order = storage(m)?;
        for (index, &tri) in surface.triangles().iter().enumerate() {
            let original = tri.map(|i| surface.vertices()[i as usize].position);
            let uploaded = tri.map(|i| position(&vertices[i as usize]));
            let source = winding(original, |d| d);
            let staged = winding(uploaded.map(|p| p.map(f64::from)), |d| {
                camera.unscale_edge(d)
            });
            // The physical normal of the staged triangle is proportional
            // to the transpose basis times its camera-space normal.
            if !agrees(camera.rotate(source), staged) || !facing(camera, original, source, uploaded)
            {
                return Err(DrawError::Winding(index));
            }
            order.push((depth_key(uploaded), index));
        }
        order.sort_unstable_by(|a, b| a.partial_cmp(b).expect("finite centroid keys"));
        let mut triangles = storage(m)?;
        triangles.extend(order.into_iter().map(|(_, i)| surface.triangles()[i]));
        Ok(ShellDraw {
            extent: camera.extent(),
            uniform: camera.uniform([0., 0., 0., self.opacity]),
            vertices,
            triangles,
        })
    }
}

fn position(v: &[f32; 7]) -> [f32; 3] {
    [v[0], v[1], v[2]]
}

fn check_unique(vertices: &[[f32; 7]]) -> Result<(), DrawError> {
    let mut keys = storage(vertices.len())?;
    keys.extend(
        vertices
            .iter()
            .map(|v| position(v).map(|x| if x == 0. { 0 } else { x.to_bits() })),
    );
    keys.sort_unstable();
    if keys.windows(2).any(|k| k[0] == k[1]) {
        return Err(DrawError::Coincident);
    }
    Ok(())
}

// Each scaled edge has maximum component one. Bound absolute roundoff
// in both cross products before deciding the sign of their dot product.
fn agrees(a: [f64; 3], b: [f64; 3]) -> bool {
    let norm = |v: [f64; 3]| v.into_iter().fold(0_f64, |s, x| s.max(x.abs()));
    let error = 256. * f64::EPSILON;
    dot(a, b) > error * (norm(a) + norm(b) + error)
}

// A projection can reverse even when its physical normal is sound.
// Translation cancels and both planar gains are positive. Use the
// projected area only outside the cross-product error bound.
fn facing(
    camera: Orthographic,
    original: [[f64; 3]; 3],
    normal: [f64; 3],
    uploaded: [[f32; 3]; 3],
) -> bool {
    let staged = screen_sign(uploaded.map(|[x, y, _]| [[f64::from(x)], [f64::from(y)]]));
    let [right, up] = camera.plane();
    let area = dot(normal, cross(right, up));
    if area.abs() > 256. * f64::EPSILON {
        return f64::from(staged) * area > 0.;
    }
    let projected = original.map(|point| {
        camera.plane().map(|axis| {
            // Split 53 bits into 26 and 27. Each piece times a binary32
            // axis is exact. A nonzero contour coordinate has magnitude at
            // least 2^-427 (a 2^-298 numerator over a span below 2^129).
            let mut terms = [0.; 6];
            for (i, x) in point.into_iter().enumerate() {
                let top = f64::from_bits(x.to_bits() & !((1 << 27) - 1));
                terms[2 * i] = top * axis[i];
                terms[2 * i + 1] = (x - top) * axis[i];
            }
            terms
        })
    });
    screen_sign(projected) == staged
}

// Store an exact sortable sum without retaining a full superaccumulator
// per triangle. Three binary32 terms span bits -149 through 129. Each
// rounded leading word removes at least 53 bits from the residual.
fn depth_key(points: [[f32; 3]; 3]) -> [f64; 6] {
    let mut sum = ExactSum64::ZERO;
    sum.add_slice(&points.map(|p| f64::from(p[2])))
        .expect("finite uploaded depths");
    let mut key = [0.; 6];
    for part in &mut key {
        if sum.is_zero() {
            break;
        }
        *part = sum.to_f64();
        sum.sub(*part).expect("bounded depth residual");
    }
    debug_assert!(sum.is_zero());
    key
}

// Scale the edges separately. This keeps the orientation check insensitive
// to the display units and rejects numerically unresolved slivers.
fn winding([a, b, c]: [[f64; 3]; 3], transform: impl Fn([f64; 3]) -> [f64; 3]) -> [f64; 3] {
    let direction = |p| {
        let d = transform(delta(a, p));
        let scale = d.into_iter().fold(0_f64, |s, x| s.max(x.abs()));
        d.map(|x| x / scale)
    };
    cross(direction(b), direction(c))
}
