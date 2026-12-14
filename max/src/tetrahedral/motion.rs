use std::{fmt, num::NonZeroU16};

use super::TickTetrahedron;

/// Refusal to certify the orientation of an affine tetrahedron motion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TetrahedronMotionError {
    /// The initial tetrahedron has zero signed volume.
    DegenerateStart,
    /// The signed volume is zero or has the opposite sign at a grid point.
    OrientationAtGridPoint {
        /// Numerator of the time over the supplied subdivision count.
        point: u16,
    },
    /// A mixed determinant could not certify this interval.
    UncertifiedInterval {
        /// Lower time numerator over the supplied subdivision count.
        interval: u16,
    },
}

impl fmt::Display for TetrahedronMotionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::DegenerateStart => f.write_str("tetrahedron motion starts at zero volume"),
            Self::OrientationAtGridPoint { point } => {
                write!(
                    f,
                    "tetrahedron motion loses its starting orientation at grid point {point}"
                )
            }
            Self::UncertifiedInterval { interval } => {
                write!(
                    f,
                    "tetrahedron motion could not certify grid interval {interval}"
                )
            }
        }
    }
}

impl std::error::Error for TetrahedronMotionError {}

/// A single material tetrahedron certified to retain its starting orientation
/// throughout affine interpolation in common Cartesian ticks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TetrahedronMotion {
    start: TickTetrahedron,
    end: TickTetrahedron,
    subdivisions: NonZeroU16,
}

impl TetrahedronMotion {
    /// Pair start and end vertices by array position. The caller supplies the
    /// material correspondence. Either starting orientation is accepted.
    ///
    /// The checker tests the endpoints, then the uniform grid intervals in
    /// increasing time order. An uncertified interval can be retried with a
    /// finer grid. A strictly oriented motion can exceed the `u16` grid limit.
    pub fn new(
        start: TickTetrahedron,
        end: TickTetrahedron,
        subdivisions: NonZeroU16,
    ) -> Result<Self, TetrahedronMotionError> {
        replay(start, end, subdivisions.get())?;
        Ok(Self {
            start,
            end,
            subdivisions,
        })
    }

    /// Initial vertices in material order.
    pub const fn start(&self) -> &TickTetrahedron {
        &self.start
    }

    /// Final vertices in the same material order.
    pub const fn end(&self) -> &TickTetrahedron {
        &self.end
    }

    /// Number of verified uniform intervals on the unit time range.
    pub const fn subdivisions(&self) -> NonZeroU16 {
        self.subdivisions
    }
}

type Edge = (i128, i128, i128);
type Edges = (Edge, Edge, Edge);

fn edge(base: [i16; 3], tip: [i16; 3]) -> Edge {
    let [ax, ay, az] = base;
    let [bx, by, bz] = tip;
    (
        bx as i128 - ax as i128,
        by as i128 - ay as i128,
        bz as i128 - az as i128,
    )
}

fn edges(vertices: TickTetrahedron) -> Edges {
    let [base, a, b, c] = vertices;
    (edge(base, a), edge(base, b), edge(base, c))
}

fn scale_edge(a: Edge, b: Edge, left: i128, right: i128) -> Edge {
    let (ax, ay, az) = a;
    let (bx, by, bz) = b;
    (
        left * ax + right * bx,
        left * ay + right * by,
        left * az + right * bz,
    )
}

fn edges_at(start: Edges, end: Edges, subdivisions: u16, point: u16) -> Edges {
    let right = point as i128;
    let left = subdivisions as i128 - right;
    (
        scale_edge(start.0, end.0, left, right),
        scale_edge(start.1, end.1, left, right),
        scale_edge(start.2, end.2, left, right),
    )
}

fn determinant(a: Edge, b: Edge, c: Edge) -> i128 {
    let (ax, ay, az) = a;
    let (bx, by, bz) = b;
    let (cx, cy, cz) = c;
    // Scaled edge coordinates are sums of two products of magnitudes below
    // 2^16. Each coordinate is below 2^33 and the determinant uses six triple
    // products, so all intermediates fit i128.
    ax * (by * cz - bz * cy) + ay * (bz * cx - bx * cz) + az * (bx * cy - by * cx)
}

fn has_orientation(volume: i128, positive: bool) -> bool {
    if positive { volume > 0 } else { volume < 0 }
}

fn mixed_pass(lower: Edges, upper: Edges, positive: bool) -> bool {
    let (a, b, c) = lower;
    let (u, v, w) = upper;
    has_orientation(determinant(u, b, c), positive)
        && has_orientation(determinant(a, v, c), positive)
        && has_orientation(determinant(a, b, w), positive)
        && has_orientation(determinant(a, v, w), positive)
        && has_orientation(determinant(u, b, w), positive)
        && has_orientation(determinant(u, v, c), positive)
}

fn replay(
    start: TickTetrahedron,
    end: TickTetrahedron,
    subdivisions: u16,
) -> Result<(), TetrahedronMotionError> {
    let start = edges(start);
    let end = edges(end);
    let initial = determinant(start.0, start.1, start.2);
    if initial == 0 {
        return Err(TetrahedronMotionError::DegenerateStart);
    }
    let positive = initial > 0;
    if !has_orientation(determinant(end.0, end.1, end.2), positive) {
        return Err(TetrahedronMotionError::OrientationAtGridPoint {
            point: subdivisions,
        });
    }

    let mut interval = 0;
    let mut lower = edges_at(start, end, subdivisions, interval);
    let mut result = Ok(());
    while interval < subdivisions {
        let point = interval + 1;
        let upper = edges_at(start, end, subdivisions, point);
        if !has_orientation(determinant(upper.0, upper.1, upper.2), positive) {
            result = Err(TetrahedronMotionError::OrientationAtGridPoint { point });
            break;
        }
        if !mixed_pass(lower, upper, positive) {
            result = Err(TetrahedronMotionError::UncertifiedInterval { interval });
            break;
        }
        lower = upper;
        interval = point;
    }
    result
}
