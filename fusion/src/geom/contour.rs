//! Marching tetrahedra on a positively oriented, conforming volume.
//!
//! A level vertex belongs to the low side. Coincident, oppositely oriented
//! level faces cancel. Intersections use the same endpoint order on every
//! occurrence of an edge, including across differently numbered tetrahedra.

mod blend;
mod integrate;

pub use integrate::SurfaceFlux;

use super::vector::{dot, gradient, length, normalize, positive};
use affectio::Computation;
use alloc::vec::Vec;
use blend::Crossing;
use core::fmt;
use hce::{BudgetExceeded, ExactSum64, ExactSumError, WorkMeter, WorkUsage};

/// Maximum candidate triangles, including level faces before cancellation.
pub const MAX_TRIANGLES: usize = 131_072;

/// A vertex-sampled scalar field on an already assembled tetrahedral complex.
/// Incidence belongs to the mesh owner. Extraction checks local geometry,
/// sample spans, indices and winding before using the data.
pub struct Volume<'a> {
    /// Vertex coordinates in physical space.
    pub positions: &'a [[f32; 3]],
    /// Positively oriented indices into the vertex table.
    pub tetrahedra: &'a [[u32; 4]],
    /// Scalar coordinate of each vertex.
    pub values: &'a [f32],
    /// Optional physical vectors to integrate over the oriented surface.
    pub vectors: Option<&'a [[f32; 3]]>,
}

/// One shared intersection with enough provenance to color another channel.
pub struct SurfaceVertex {
    /// Linearly interpolated physical position.
    pub position: [f64; 3],
    /// Area-weighted unit normals toward larger values. At exact cancellation
    /// the first incident normal in canonical key order breaks the tie.
    pub normal: [f64; 3],
    /// Oriented source edge. A level vertex repeats its index.
    pub edge: [u32; 2],
    /// Approximate fraction from the first endpoint, for display attributes.
    /// Positions use the unrounded scalar weights.
    pub fraction: f64,
}

/// A bounded, indexed surface with integrals over the computed triangles.
pub struct Surface {
    vertices: Vec<SurfaceVertex>,
    triangles: Vec<[u32; 3]>,
    area: ExactSum64,
    flux: Option<SurfaceFlux>,
}

impl Surface {
    /// Intersections shared by all incident triangles.
    pub fn vertices(&self) -> &[SurfaceVertex] {
        &self.vertices
    }

    /// Indices in increasing-scalar winding order.
    pub fn triangles(&self) -> &[[u32; 3]] {
        &self.triangles
    }

    /// Exact accumulation of the binary64 triangle areas.
    pub const fn area(&self) -> &ExactSum64 {
        &self.area
    }

    /// Signed flux of the supplied linear vectors, if present. Uses the
    /// stored positions and original scalar weights. Products are exact
    /// before division by the common scalar span on each triangle.
    pub const fn flux(&self) -> Option<&SurfaceFlux> {
        self.flux.as_ref()
    }
}

/// A refused contour produces no partial surface.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum ContourError {
    /// Empty or excessive input, or channel lengths differ from the mesh.
    Shape,
    /// A non-finite threshold.
    Threshold,
    /// A non-finite position or sample at the given vertex.
    Sample(usize),
    /// A vertex reference in the indicated tetrahedron is invalid.
    Index(usize),
    /// An inverted, degenerate or numerically unresolved tetrahedron.
    Orientation(usize),
    /// A nontrivial cut is unresolved at binary64 precision.
    Singular,
    /// The local incidence at a coincident cut is inconsistent.
    Incidence,
    /// The requested surface exceeds the output ceiling.
    Limit,
    /// Scratch or output storage could not be reserved.
    Allocation,
    /// Work reservation refused.
    Budget(BudgetExceeded),
    /// An exact integral failed.
    Arithmetic(ExactSumError),
}

impl fmt::Display for ContourError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Shape => f.write_str("invalid contour input shape"),
            Self::Threshold => f.write_str("non-finite contour threshold"),
            Self::Sample(i) => write!(f, "invalid contour vertex {i}"),
            Self::Index(i) => write!(f, "invalid index in tetrahedron {i}"),
            Self::Orientation(i) => write!(f, "unresolved orientation at tetrahedron {i}"),
            Self::Singular => f.write_str("unresolved contour intersection"),
            Self::Incidence => f.write_str("inconsistent coincident contour faces"),
            Self::Limit => f.write_str("contour triangle limit exceeded"),
            Self::Allocation => f.write_str("could not reserve contour storage"),
            Self::Budget(reason) => reason.fmt(f),
            Self::Arithmetic(reason) => reason.fmt(f),
        }
    }
}

impl core::error::Error for ContourError {}

impl From<BudgetExceeded> for ContourError {
    fn from(e: BudgetExceeded) -> Self {
        Self::Budget(e)
    }
}
impl From<ExactSumError> for ContourError {
    fn from(e: ExactSumError) -> Self {
        Self::Arithmetic(e)
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Key(u32, u32);

struct Cut {
    source: [u32; 4],
    keys: [Key; 3],
    reverse: bool,
    reference_area: f64,
    normal: [f64; 3],
}

// An intersection strictly inside an edge must stay on the interior
// side of both tetrahedron faces opposite the edge endpoints.
impl Cut {
    fn check_separation(
        &self,
        positions: &[[f32; 3]],
        points: [[f64; 3]; 3],
    ) -> Result<(), ContourError> {
        let source = self.source.map(|i| positions[i as usize].map(f64::from));
        for (Key(lo, hi), p) in self.keys.into_iter().zip(points) {
            if lo == hi {
                continue;
            }
            for (i, v) in self.source.into_iter().enumerate() {
                if v != lo && v != hi {
                    continue;
                }
                // Keep the sole binary64 point first in the determinant.
                let mut test = source;
                if i != 0 {
                    test.swap(0, i);
                    test.swap(1, 2);
                }
                test[0] = p;
                if !positive(test)? {
                    return Err(ContourError::Singular);
                }
            }
        }
        Ok(())
    }
}

// Vertices are already unique by edge key. Signed zeros have one location.
fn distinct(vertices: &[SurfaceVertex]) -> Result<(), ContourError> {
    let mut order = storage(vertices.len())?;
    order.extend(0..vertices.len() as u32);
    order.sort_unstable_by_key(|&i| {
        vertices[i as usize]
            .position
            .map(|v| if v == 0. { 0 } else { v.to_bits() })
    });
    if order
        .windows(2)
        .any(|w| vertices[w[0] as usize].position == vertices[w[1] as usize].position)
    {
        return Err(ContourError::Singular);
    }
    Ok(())
}

fn odd(items: &[impl Ord]) -> bool {
    let mut parity = false;
    for (i, item) in items.iter().enumerate() {
        for later in &items[i + 1..] {
            parity ^= item > later;
        }
    }
    parity
}

fn storage<T>(count: usize) -> Result<Vec<T>, ContourError> {
    let mut result = Vec::new();
    result
        .try_reserve_exact(count)
        .map_err(|_| ContourError::Allocation)?;
    Ok(result)
}

impl<'a> Volume<'a> {
    /// Plans a single extraction. Reservations account for admission and
    /// classification, then the actual bounded candidate list and its sorts.
    /// The first pass costs 4V + 10T reads, 1 + T rounds and 2T actions.
    /// For C nonzero candidates, assembly uses 31C reads, 7C actions and
    /// C(8 + 10b) rounds, where b is the bit length of 3C. Empty cuts cost
    /// no assembly work. Each accepted reservation survives later failure.
    /// Refuses rounded facets whose areas disagree with the barycentric
    /// prediction beyond the source precision or whose normals disagree.
    pub fn contour(
        self,
        level: f32,
    ) -> Computation<'a, (), WorkMeter, Result<Surface, ContourError>> {
        Computation::defer(move |(), meter| {
            let cuts = self.classify(level, meter)?;
            self.assemble(level, cuts, meter)
        })
    }

    fn classify(&self, level: f32, meter: &mut WorkMeter) -> Result<Vec<Cut>, ContourError> {
        let count = self.positions.len();
        let n = self.tetrahedra.len();
        if !(1..=super::MAX_VERTICES as usize).contains(&count)
            || !(1..=super::MAX_TETRAHEDRA as usize).contains(&n)
            || self.values.len() != count
            || self.vectors.is_some_and(|v| v.len() != count)
        {
            return Err(ContourError::Shape);
        }
        if !level.is_finite() {
            return Err(ContourError::Threshold);
        }
        meter.charge(WorkUsage {
            read_words: 4 * count as u64 + 10 * n as u64,
            rounds: 1 + n as u64,
            actions: 2 * n as u64,
        })?;
        for (i, p) in self.positions.iter().enumerate() {
            if !p.iter().all(|x| x.is_finite())
                || !self.values[i].is_finite()
                || self
                    .vectors
                    .is_some_and(|v| !v[i].iter().all(|x| x.is_finite()))
            {
                return Err(ContourError::Sample(i));
            }
        }
        let mut cuts = storage((n * 2).min(MAX_TRIANGLES))?;
        for (index, &tet) in self.tetrahedra.iter().enumerate() {
            if tet.iter().any(|&i| i as usize >= count) {
                return Err(ContourError::Index(index));
            }
            let points = tet.map(|i| self.positions[i as usize].map(f64::from));
            if !positive(points)? {
                return Err(ContourError::Orientation(index));
            }
            let samples = tet.map(|i| self.values[i as usize]);
            if samples.iter().all(|v| *v <= level) || samples.iter().all(|v| *v > level) {
                continue;
            }
            let direction = gradient(points, samples.map(f64::from))?;
            self.cut(tet, level, direction, &mut cuts)?;
        }
        Ok(cuts)
    }

    fn cut(
        &self,
        mut tet: [u32; 4],
        level: f32,
        direction: [f64; 3],
        out: &mut Vec<Cut>,
    ) -> Result<(), ContourError> {
        // The sign cases below assume positive order. Preserve parity
        // through both sorts, so a quad always uses its diagonal twice
        // in opposite directions, independently of rounded positions.
        let normal = normalize(direction).ok_or(ContourError::Singular)?;
        let source = tet;
        let original = odd(&tet);
        tet.sort_unstable_by_key(|&i| (self.values[i as usize] > level, i));
        let reversed = original ^ odd(&tet);
        let low = tet.partition_point(|&i| self.values[i as usize] <= level);
        let samples = tet.map(|v| f64::from(self.values[v as usize]));
        let mut emit = |edges: [[usize; 2]; 3]| {
            let mut keys = edges.map(|[i, j]| {
                let lo = tet[i];
                if samples[i] == f64::from(level) {
                    Key(lo, lo)
                } else {
                    Key(lo, tet[j])
                }
            });
            let reverse = reversed ^ odd(&keys);
            keys.sort_unstable();
            if keys[0] == keys[1] || keys[1] == keys[2] {
                return Ok(());
            }
            if out.len() == MAX_TRIANGLES {
                return Err(ContourError::Limit);
            }
            // In barycentric coordinates the area multiplier is the
            // product of distances at the two repeated endpoints divided
            // by the three edge spans. The determinant is in direction.
            let mut seen = [false; 4];
            let mut numerator = 0.5 * length(direction);
            let mut denominator = 1.;
            for [i, j] in edges {
                denominator *= samples[j] - samples[i];
                for v in [i, j] {
                    if seen[v] {
                        numerator *= (samples[v] - f64::from(level)).abs();
                    }
                    seen[v] = true;
                }
            }
            out.push(Cut {
                source,
                reference_area: numerator / denominator,
                keys,
                reverse,
                normal,
            });
            Ok(())
        };
        match low {
            1 => emit([[0, 1], [0, 2], [0, 3]]),
            2 => {
                emit([[0, 2], [0, 3], [1, 3]])?;
                emit([[0, 2], [1, 3], [1, 2]])
            }
            3 => emit([[0, 3], [1, 3], [2, 3]]),
            _ => Ok(()),
        }
    }
}

impl Volume<'_> {
    fn assemble(
        &self,
        level: f32,
        mut cuts: Vec<Cut>,
        meter: &mut WorkMeter,
    ) -> Result<Surface, ContourError> {
        let count = cuts.len() as u64;
        let sort_rounds = (3 * count).checked_ilog2().map_or(0, |n| u64::from(n) + 1);
        meter.charge(WorkUsage {
            read_words: count * 31,
            rounds: count * (8 + 10 * sort_rounds),
            actions: count * 7,
        })?;
        cuts.sort_unstable_by_key(|cut| cut.keys);
        let mut kept = storage(cuts.len())?;
        // Keep each flattened triangle slot with its edge. The same
        // grouping assigns indices and reduces one vertex normal at a time.
        let mut corners = storage(cuts.len() * 3)?;
        for group in cuts.chunk_by(|a, b| a.keys == b.keys) {
            match group {
                [cut] => {
                    for key in cut.keys {
                        corners.push((key, corners.len()));
                    }
                    kept.push(cut);
                }
                [a, b] if a.keys.iter().all(|k| k.0 == k.1) && a.reverse != b.reverse => {}
                _ => return Err(ContourError::Incidence),
            }
        }
        corners.sort_unstable();
        let incident = || corners.chunk_by(|a, b| a.0 == b.0);
        let mut vertices = storage(incident().count())?;
        let mut triangles = storage(kept.len())?;
        triangles.resize(kept.len(), [0_u32; 3]);
        for group in incident() {
            let index = vertices.len() as u32;
            let crossing = Crossing::new(group[0].0, self.values, level);
            vertices.push(crossing.vertex(self.positions)?);
            for &(_, slot) in group {
                triangles[slot / 3][slot % 3] = index;
            }
        }
        distinct(&vertices)?;
        let mut measures = storage(kept.len())?;
        let mut area = ExactSum64::ZERO;
        let mut flux = self.vectors.map(|_| SurfaceFlux::ZERO);
        for (cut, tri) in kept.iter().zip(&mut triangles) {
            cut.check_separation(self.positions, tri.map(|i| vertices[i as usize].position))?;
            if cut.reverse {
                tri.swap(1, 2);
            }
            let weights = integrate::twice_area(tri.map(|i| vertices[i as usize].position))?;
            let twice_area = weights.each_ref().map(ExactSum64::to_f64);
            let measure = 0.5 * length(twice_area);
            let direction = normalize(twice_area).ok_or(ContourError::Singular)?;
            let normal = cut.normal;
            // A resolved triangle has the gradient's direction. A fold or
            // a numerically tilted facet cannot be repaired by flipping it.
            if measure == 0.
                || dot(direction, normal) < 1. - 64. * f64::EPSILON
                || (measure - cut.reference_area).abs() > f64::from(f32::EPSILON) * measure
            {
                return Err(ContourError::Singular);
            }
            measures.push(measure);
            area.add(measure)?;
            if let (Some(vectors), Some(sum)) = (self.vectors, &mut flux) {
                let edges = cut.keys.map(|key| Crossing::new(key, self.values, level));
                integrate::accumulate_flux(sum, &weights, edges, vectors)?;
            }
        }
        for (vertex, group) in vertices.iter_mut().zip(incident()) {
            let mut sum = [ExactSum64::ZERO; 3];
            for &(_, slot) in group {
                let index = slot / 3;
                for (s, component) in sum.iter_mut().zip(kept[index].normal) {
                    s.add_product(measures[index], component)?;
                }
            }
            vertex.normal = if sum.iter().all(ExactSum64::is_zero) {
                kept[group[0].1 / 3].normal
            } else {
                normalize(sum.map(|v| v.to_f64())).ok_or(ContourError::Singular)?
            };
        }
        Ok(Surface {
            vertices,
            triangles,
            area,
            flux,
        })
    }
}
