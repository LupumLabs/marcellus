//! Tapered camera-facing strips from bounded fieldline traces.
use super::camera::{DrawError, Orthographic, positive, screen_sign, storage, unit};
use crate::geom::{
    Axis, Tracer,
    vector::{cross, delta, dot, normalize},
};
use affectio::Computation;
use alloc::vec::Vec;
use hce::{WorkBudget, WorkMeter};

/// Maximum seeds per draw. Each seed can contribute at most 512 segments.
pub const MAX_RIBBONS: usize = 128;

/// Triangle list with `ribbon_vertex` and `ribbon_fragment`. Blend straight
/// alpha in linear light without culling or depth writes.
pub const RIBBON_WGSL: &str = concat!(
    include_str!("camera.wgsl"),
    "\n",
    include_str!("field_ribbons.wgsl")
);

/// Geometry and lighting for a fieldline batch.
#[derive(Clone, Copy, Debug)]
pub struct RibbonStyle {
    /// Half-width in the same physical units as the field spacing.
    /// Even the first taper must survive a binary32 clip-space offset.
    pub half_width: f32,
    /// Pulse phase in cycles, from zero to one.
    pub phase: f32,
    /// Opacity multiplier in the unit interval.
    pub opacity: f32,
    /// Tint and pulse emphasis in the unit interval.
    pub salience: f32,
    /// Positive axis about which to measure local signed turn.
    pub axis: Axis,
}

/// Complete ribbons in seed order. Stationary seeds emit no geometry.
pub struct RibbonDraw {
    extent: [u32; 2],
    uniform: [[f32; 4]; 4],
    vertices: Vec<[f32; 7]>,
    triangles: Vec<[u32; 3]>,
}

impl RibbonDraw {
    /// Admitted target dimensions in pixels.
    pub const fn extent(&self) -> [u32; 2] {
        self.extent
    }

    /// Group zero, binding zero. Encode each of the four rows little-endian.
    pub fn uniform(&self) -> &[[f32; 4]; 4] {
        &self.uniform
    }

    /// Expanded clip x and y, signed depth toward the eye in full spans,
    /// then step fraction, side, signed turn and seed phase. Use
    /// Float32x3 and Float32x4 at locations 0 and 1 with stride 28.
    pub fn vertices(&self) -> &[[f32; 7]] {
        &self.vertices
    }

    /// Triangle indices. Skip the draw if all paths are stationary.
    pub fn triangles(&self) -> &[[u32; 3]] {
        &self.triangles
    }
}

impl RibbonStyle {
    /// Trace from one through [`MAX_RIBBONS`] lattice seeds. Step units and
    /// stopping rules are those of [`Tracer::trace`]. Physical coordinates
    /// have origin zero. Pulses follow the chosen integration direction.
    ///
    /// Reserve all traces, staging and four samples per pixel per candidate
    /// triangle before reading a seed. A failed trace refuses the whole batch
    /// and retains that charge. A single visible segment has a midpoint for
    /// taper. End-on segments emit no triangles. Reject folds and collapsed
    /// sections using the actual binary32 corners before upload.
    pub fn draw<'a>(
        self,
        camera: Orthographic,
        tracer: &'a Tracer<'_>,
        seeds: &'a [[f64; 3]],
        step: f64,
        steps: u16,
    ) -> Computation<'a, (), WorkMeter, Result<RibbonDraw, DrawError>> {
        Computation::defer(move |(), meter| self.prepare(camera, tracer, seeds, step, steps, meter))
    }

    fn prepare(
        self,
        camera: Orthographic,
        tracer: &Tracer<'_>,
        seeds: &[[f64; 3]],
        step: f64,
        steps: u16,
        meter: &mut WorkMeter,
    ) -> Result<RibbonDraw, DrawError> {
        if !(1..=MAX_RIBBONS).contains(&seeds.len()) {
            return Err(DrawError::Seeds);
        }
        if !positive(self.half_width)
            || ![self.phase, self.salience, self.opacity]
                .into_iter()
                .all(unit)
        {
            return Err(DrawError::Material);
        }
        let trace = tracer.reservation(step, steps).ok_or(DrawError::Step)?;
        let count = seeds.len() as u64;
        let segments = usize::from(steps).max(2);
        // The first interior pair has the smallest smoothstep taper. At
        // least one component of a unit side exceeds one half. Leave two
        // binary32 ulps of separation at the edge of the clip rectangle.
        let [a, b] = camera.planar_gain();
        let width = f64::from(self.half_width) * f64::from(a.min(b));
        if width * f64::from(taper(1, segments)) < 4. * f64::from(f32::EPSILON) {
            return Err(DrawError::Width);
        }
        let vertices = seeds.len() * 2 * segments;
        let triangles = seeds.len() * 2 * (segments - 1);
        // A single charge keeps failure atomic even at the last seed.
        let usage = camera.work(
            count * (trace.read_words + 3),
            count * trace.actions + (vertices + triangles) as u64,
            count * (trace.rounds + 1),
            triangles,
        );
        meter.charge(usage).map_err(DrawError::Budget)?;
        let mut batch = RibbonDraw {
            extent: camera.extent(),
            uniform: camera.uniform([self.salience, self.half_width, self.phase, self.opacity]),
            vertices: storage(vertices)?,
            triangles: storage(triangles)?,
        };
        for (seed, &point) in seeds.iter().enumerate() {
            let mut local = WorkMeter::new(WorkBudget::new(
                trace.read_words,
                trace.rounds,
                trace.actions,
            ));
            let path = tracer
                .trace(step, steps)
                .run(point, &mut local)
                .map_err(|reason| DrawError::Trace { seed, reason })?;
            self.strip(camera, seed, &path, tracer.spacing(), &mut batch)?;
        }
        Ok(batch)
    }

    fn strip(
        self,
        camera: Orthographic,
        seed: usize,
        path: &[[f64; 3]],
        spacing: [f64; 3],
        batch: &mut RibbonDraw,
    ) -> Result<(), DrawError> {
        if path.len() < 2 {
            return Ok(());
        }
        let centers = project_path(camera, seed, path, spacing, self.half_width)?;
        if centers.is_empty() {
            return Ok(());
        }
        let last = centers.len() - 1;
        let phase = seed as f32 * 0.618034;
        let offset = phase - (phase as u32) as f32;
        let mut incoming = None;
        let mut previous: Option<Section> = None;
        for (point, &[x, y, z]) in centers.iter().enumerate() {
            let before = point.saturating_sub(1);
            let after = (point + 1).min(last);
            let edge = |a: usize, b: usize| {
                let delta = delta(centers[a].map(f64::from), centers[b].map(f64::from));
                let [dx, dy, _] = camera.unscale_edge(delta);
                [dx, dy, 0.]
            };
            // Transport the side labels along the strip. A reversal in the
            // camera plane changes neither the labels nor pulse progress.
            let mut outgoing = normalize(edge(point, after));
            if let (Some(u), Some(v)) = (incoming, outgoing)
                && dot(u, v) < 0.
            {
                outgoing = Some(v.map(|c| -c));
            }
            let tangent = match (incoming, outgoing) {
                (Some(u), Some(v)) => normalize(core::array::from_fn(|k| u[k] + v[k]))
                    .ok_or(DrawError::Segment { seed, point })?,
                (Some(t), None) | (None, Some(t)) => t,
                (None, None) => [1., 0., 0.],
            };
            let section =
                if point == 0 || point == last || (incoming.is_none() && outgoing.is_none()) {
                    Section([[x, y]; 2])
                } else {
                    let radius = self.half_width * taper(point, last);
                    Section::expand(camera, [x, y], tangent, radius)
                        .ok_or(DrawError::Segment { seed, point })?
                };
            let visible = incoming.is_some();
            if let (Some(prior), Some(direction)) = (previous, incoming) {
                let forward = dot(direction, edge(before, point)) > 0.;
                let sign = if forward { 1 } else { -1 };
                if !prior.separates(section, -sign) || !section.separates(prior, sign) {
                    return Err(DrawError::Segment { seed, point });
                }
            }
            previous = Some(section);
            incoming = outgoing;
            let bend = if path.len() == 2 {
                0.
            } else {
                turn(
                    delta(path[before], path[point]),
                    delta(path[point], path[after]),
                    spacing,
                    self.axis,
                )
            };
            let index = batch.vertices.len() as u32;
            let fraction = point as f32 / last as f32;
            let row = |[x, y]: [f32; 2], side| [x, y, z, fraction, side, bend, offset];
            // A single center vertex at each tip avoids zero-area cap triangles.
            if point == 0 {
                batch.vertices.push(row([x, y], 0.));
            } else if point == last {
                batch.vertices.push(row([x, y], 0.));
                if visible {
                    batch.triangles.push([index - 2, index - 1, index]);
                }
            } else {
                let Section([a, b]) = section;
                batch.vertices.extend([row(a, -1.), row(b, 1.)]);
                if !visible {
                    continue;
                }
                if point == 1 {
                    batch.triangles.push([index - 1, index + 1, index]);
                } else {
                    batch
                        .triangles
                        .extend([[index - 2, index - 1, index], [index, index - 1, index + 1]]);
                }
            }
        }
        Ok(())
    }
}

// Measure from the nearer tip before division so both ends round alike.
fn taper(point: usize, last: usize) -> f32 {
    let u = point.min(last - point) as f64 / last as f64;
    let x = (u / 0.09).min(1.);
    (x * x * (3. - 2. * x)) as f32
}

// Oriented from negative to positive side. Only tips and unused points
// can have identical endpoints.
#[derive(Clone, Copy)]
struct Section([[f32; 2]; 2]);

impl Section {
    fn expand(
        camera: Orthographic,
        [x, y]: [f32; 2],
        tangent: [f64; 3],
        radius: f32,
    ) -> Option<Self> {
        let [a, b] = camera.planar_gain();
        let [tx, ty, _] = tangent.map(|c| c as f32);
        let dx = -ty * (a * radius);
        let dy = tx * (b * radius);
        let pair = [[x - dx, y - dy], [x + dx, y + dy]];
        let valid = pair
            .as_flattened()
            .iter()
            .all(|&v| v == 0. || v.is_normal());
        (valid && pair[0] != pair[1]).then_some(Self(pair))
    }

    // Both corners must lie strictly on the expected side of the line.
    // Testing both directions excludes concavity even at a rounded join.
    fn separates(self, other: Self, sign: i8) -> bool {
        let [a, b] = self.0;
        a == b
            || other
                .0
                .into_iter()
                .all(|c| screen_sign([a, b, c].map(|p| p.map(|v| [f64::from(v)]))) == sign)
    }
}

fn project_path(
    camera: Orthographic,
    seed: usize,
    path: &[[f64; 3]],
    spacing: [f64; 3],
    width: f32,
) -> Result<Vec<[f32; 3]>, DrawError> {
    let mut centers = storage(path.len().max(3))?;
    for (point, &p) in path.iter().enumerate() {
        let point = if path.len() == 2 { 2 * point } else { point };
        let center = camera
            .project(p, spacing, width, point)
            .map_err(|_| DrawError::Segment { seed, point })?;
        centers.push(center);
    }
    if let &[a, b] = centers.as_slice() {
        if a == b {
            return Err(DrawError::Segment { seed, point: 2 });
        }
        if a[..2] == b[..2] {
            return Ok(Vec::new());
        }
        // The taper belongs on the uploaded chord. A rounded lattice
        // midpoint can move off that chord under high magnification.
        let mid: [f64; 3] = core::array::from_fn(|k| (f64::from(a[k]) + f64::from(b[k])) * 0.5);
        let center = mid.map(|x| x as f32);
        if mid
            .into_iter()
            .zip(center)
            .any(|(x, v)| x != 0. && !v.is_normal())
            || center[..2] == a[..2]
            || center[..2] == b[..2]
        {
            return Err(DrawError::Segment { seed, point: 1 });
        }
        centers.insert(1, center);
    }
    if let Some(i) = centers.windows(2).position(|p| p[0] == p[1]) {
        return Err(DrawError::Segment { seed, point: i + 1 });
    }
    Ok(centers)
}

// Signed sine between successive transverse displacements. Purely axial
// motion has no transverse turn. This diagnostic does not measure helicity.
fn turn(a: [f64; 3], b: [f64; 3], spacing: [f64; 3], axis: Axis) -> f32 {
    let k = axis.index();
    // Subtract in lattice space. Scaling absolute positions first can
    // change the direction of a small transverse displacement.
    let transverse = |mut d: [f64; 3]| {
        d[k] = 0.;
        let size = d.into_iter().map(f64::abs).fold(0., f64::max);
        if size == 0. {
            return None;
        }
        normalize(core::array::from_fn(|i| (d[i] / size) * spacing[i]))
    };
    match (transverse(a), transverse(b)) {
        (Some(u), Some(v)) => cross(u, v)[k].clamp(-1., 1.) as f32,
        _ => 0.,
    }
}
