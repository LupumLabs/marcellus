use std::fmt;

use super::{
    Damping, PolygonInteger, PolygonReplayError, PolygonRotationRow, PolygonVertex, PolygonWeight,
    PolygonWitness, PolygonWord, RotationResetPolygon, replay,
};

/// An exact polygon certificate produced from a shared integer grid.
#[derive(Clone, Debug)]
pub struct CompiledPolygonWitness {
    precision: u8,
    vertices: Vec<PolygonVertex>,
    rotation: Vec<PolygonRotationRow>,
}

impl CompiledPolygonWitness {
    /// Borrow the vertex directory and rows in the exact replay format.
    pub fn witness(&self) -> PolygonWitness<'_> {
        PolygonWitness {
            precision: self.precision,
            vertices: &self.vertices,
            rotation: &self.rotation,
        }
    }
}

/// Refusal to compile an exact polygon certificate from a shared integer grid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolygonCompileError {
    /// The shared grid denominator is zero.
    ZeroDenominator,
    /// The original points do not span the plane.
    LowerDimensional,
    /// The transported vertex at this original index lies outside the convex hull.
    OutsideHull(usize),
    /// A directory or coefficient violates the registered replay checks.
    Replay(PolygonReplayError),
}

impl fmt::Display for PolygonCompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroDenominator => f.write_str("polygon grid denominator is zero"),
            Self::LowerDimensional => f.write_str("polygon grid vertices do not span the plane"),
            Self::OutsideHull(vertex) => {
                write!(
                    f,
                    "transported polygon vertex {vertex} lies outside the convex hull"
                )
            }
            Self::Replay(error) => fmt::Display::fmt(error, f),
        }
    }
}

impl std::error::Error for PolygonCompileError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Replay(error) => Some(error),
            _ => None,
        }
    }
}

impl RotationResetPolygon {
    /// Compile and replay a sparse certificate for vertices on one rational grid.
    ///
    /// Each pair `(x, y)` represents `(x / denominator, y / denominator)`. The
    /// vertex directory and source row order retain every input entry, including
    /// duplicates and interior points. The convex hull and each fan lookup use
    /// exact arithmetic. Replay applies the registered width limits to the raw
    /// grid coordinates and the emitted coefficients.
    ///
    /// # Errors
    ///
    /// Returns [`PolygonCompileError::ZeroDenominator`] for a zero denominator
    /// and [`PolygonCompileError::Replay`] for a directory or coefficient
    /// that fails the registered checks. The directory must fit the vertex and
    /// coordinate limits, lie in the disk of radius `1/4`, and contain the
    /// exact reset anchor `(1/4, 0)`. The anchor requires a denominator
    /// divisible by four.
    ///
    /// [`PolygonCompileError::LowerDimensional`] means the vertices have
    /// affine dimension below two. [`PolygonCompileError::OutsideHull`]
    /// identifies the first original vertex whose transport escapes the hull.
    pub fn compile_grid(
        &self,
        denominator: u64,
        vertices: &[(i64, i64)],
    ) -> Result<CompiledPolygonWitness, PolygonCompileError> {
        if denominator == 0 {
            return Err(PolygonCompileError::ZeroDenominator);
        }
        let count = vertices.len();
        if count == 0 || count > self.limits.max_vertices {
            return Err(PolygonCompileError::Replay(PolygonReplayError::VertexCount));
        }

        let directory = encode_grid(vertices, denominator);
        replay::check_vertices(&directory, self.limits.coordinate_words)
            .map_err(PolygonCompileError::Replay)?;

        let hull = convex_hull(vertices);
        compile_on_hull(self, vertices, directory, &hull)
    }
}

fn encode_grid(grid: &[(i64, i64)], denominator: u64) -> Vec<PolygonVertex> {
    let mut directory = Vec::with_capacity(grid.len());
    let mut vertex = 0;
    while vertex < grid.len() {
        let (x, y) = grid[vertex];
        directory.push(encode_vertex(x, y, denominator));
        vertex += 1;
    }
    directory
}

fn encode_vertex(x: i64, y: i64, denominator: u64) -> PolygonVertex {
    PolygonVertex {
        x: grid_integer(x),
        y: grid_integer(y),
        denominator: PolygonWord::from_u64(denominator),
    }
}

fn grid_integer(value: i64) -> PolygonInteger {
    let negative = value < 0;
    let magnitude = if negative {
        -(value as i128) as u64
    } else {
        value as u64
    };
    PolygonInteger {
        negative,
        magnitude: PolygonWord::from_u64(magnitude),
    }
}

fn compile_on_hull(
    checker: &RotationResetPolygon,
    grid: &[(i64, i64)],
    directory: Vec<PolygonVertex>,
    hull: &[usize],
) -> Result<CompiledPolygonWitness, PolygonCompileError> {
    if hull.len() < 3 {
        return Err(PolygonCompileError::LowerDimensional);
    }
    let mut rotation = Vec::with_capacity(grid.len());
    let mut vertex = 0;
    while vertex < grid.len() {
        let Some(row) = find_row(grid, hull, vertex, checker.damping) else {
            break;
        };
        rotation.push(row);
        vertex += 1;
    }
    if vertex < grid.len() {
        return Err(PolygonCompileError::OutsideHull(vertex));
    }
    if let Err(error) = verify_compiled(checker, &directory, &rotation) {
        return Err(PolygonCompileError::Replay(error));
    }
    Ok(CompiledPolygonWitness {
        precision: checker.registration.precision,
        vertices: directory,
        rotation,
    })
}

fn verify_compiled(
    checker: &RotationResetPolygon,
    vertices: &[PolygonVertex],
    rotation: &[PolygonRotationRow],
) -> Result<(), PolygonReplayError> {
    checker.verify(&PolygonWitness {
        precision: checker.registration.precision,
        vertices,
        rotation,
    })
}

#[derive(Clone, Copy)]
struct GridVertex {
    x: i64,
    y: i64,
    vertex: usize,
}

fn grid_vertex(grid: &[(i64, i64)], vertex: usize) -> GridVertex {
    let (x, y) = grid[vertex];
    GridVertex { x, y, vertex }
}

// Disk admission bounds each coordinate magnitude by 2^62 - 1. All edge
// differences fit i64 and an orientation of three grid vertices fits i128.
fn extend_chain(grid: &[(i64, i64)], chain: &mut Vec<usize>, vertex: usize) {
    let (x, y) = grid[vertex];
    while chain.len() >= 2 {
        let (ax, ay) = grid[chain[chain.len() - 2]];
        let (bx, by) = grid[chain[chain.len() - 1]];
        let ux = (bx - ax) as i128;
        let uy = (by - ay) as i128;
        let vx = (x - ax) as i128;
        let vy = (y - ay) as i128;
        if ux * vy - uy * vx > 0 {
            break;
        }
        chain.pop();
    }
    chain.push(vertex);
}

fn convex_hull(grid: &[(i64, i64)]) -> Vec<usize> {
    let mut points: Vec<_> = (0..grid.len()).collect();
    points.sort_unstable_by_key(|&vertex| (grid[vertex], vertex));
    // Each hull coordinate retains the smallest original index with that value.
    points.dedup_by_key(|vertex| grid[*vertex]);
    if points.len() < 3 {
        return points;
    }

    let mut lower = Vec::with_capacity(points.len());
    let mut upper = Vec::with_capacity(points.len());
    for &vertex in &points {
        extend_chain(grid, &mut lower, vertex);
    }
    for &vertex in points.iter().rev() {
        extend_chain(grid, &mut upper, vertex);
    }
    // Both chains include both extremes. Remove each chain's final vertex.
    lower.pop();
    upper.pop();
    lower.extend(upper);
    lower
}

#[derive(Clone, Copy)]
struct GridTarget {
    x: i128,
    y: i128,
    denominator: u64,
}

impl GridTarget {
    fn transport(source: GridVertex, damping: Damping) -> Self {
        let x = source.x as i128;
        let y = source.y as i128;
        let factor = damping.numerator as i128;
        Self {
            x: factor * (3 * x + 4 * y),
            y: factor * (-4 * x + 3 * y),
            denominator: damping.rotation_denominator,
        }
    }

    fn offset(self, a: GridVertex) -> (i128, i128) {
        let scale = self.denominator as i128;
        (self.x - scale * a.x as i128, self.y - scale * a.y as i128)
    }
}

const LIMB_RADIX: i128 = 18_446_744_073_709_551_616;
const WORD_RADIX: i128 = 4_294_967_296;

// The value is high * 2^64 + low. A scaled displacement is below 2^98
// in magnitude, so a determinant is below 2^162. Even a difference of
// three determinants has a high part well within i128.
#[derive(Clone, Copy)]
struct GridWide {
    high: i128,
    low: u64,
}

impl GridWide {
    // Both callers supply a low part strictly between -2^64 and 2^64.
    fn normalize(high: i128, low: i128) -> Self {
        if low < 0 {
            Self {
                high: high - 1,
                low: (low + LIMB_RADIX) as u64,
            }
        } else {
            Self {
                high,
                low: low as u64,
            }
        }
    }

    fn product(a: i64, b: i128) -> Self {
        let low_product = a as i128 * (b % LIMB_RADIX);
        let high = a as i128 * (b / LIMB_RADIX) + low_product / LIMB_RADIX;
        Self::normalize(high, low_product % LIMB_RADIX)
    }

    fn subtract(self, rhs: Self) -> Self {
        Self::normalize(self.high - rhs.high, self.low as i128 - rhs.low as i128)
    }

    fn is_negative(self) -> bool {
        self.high < 0
    }

    fn is_positive(self) -> bool {
        self.high > 0 || (self.high == 0 && self.low != 0)
    }

    fn is_zero(self) -> bool {
        self.high == 0 && self.low == 0
    }

    fn from_nonnegative(value: i128) -> Self {
        Self {
            high: value / LIMB_RADIX,
            low: (value % LIMB_RADIX) as u64,
        }
    }

    // Called only for nonnegative values.
    fn word(self) -> PolygonWord {
        let low = self.low as i128;
        let high_1 = self.high / WORD_RADIX;
        let high_2 = high_1 / WORD_RADIX;
        let high_3 = high_2 / WORD_RADIX;
        PolygonWord {
            limbs: [
                (low % WORD_RADIX) as u32,
                (low / WORD_RADIX) as u32,
                (self.high % WORD_RADIX) as u32,
                (high_1 % WORD_RADIX) as u32,
                (high_2 % WORD_RADIX) as u32,
                high_3 as u32,
                0,
                0,
                0,
                0,
            ],
        }
    }
}

fn determinant(ux: i64, uy: i64, vx: i128, vy: i128) -> GridWide {
    GridWide::product(ux, vy).subtract(GridWide::product(uy, vx))
}

fn orientation(a: GridVertex, b: GridVertex, target: GridTarget) -> GridWide {
    let (qx, qy) = target.offset(a);
    determinant(b.x - a.x, b.y - a.y, qx, qy)
}

fn find_row(
    grid: &[(i64, i64)],
    hull: &[usize],
    source: usize,
    damping: Damping,
) -> Option<PolygonRotationRow> {
    let target = GridTarget::transport(grid_vertex(grid, source), damping);
    let a = grid_vertex(grid, hull[0]);
    let mut low = 1;
    let mut high = hull.len() - 1;
    if orientation(a, grid_vertex(grid, hull[low]), target).is_negative()
        || orientation(a, grid_vertex(grid, hull[high]), target).is_positive()
    {
        return None;
    }

    // The rays expand counterclockwise from the first hull edge to the last.
    // Assign a target on a shared ray to the cell starting at that ray.
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if orientation(a, grid_vertex(grid, hull[middle]), target).is_negative() {
            high = middle;
        } else {
            low = middle;
        }
    }
    compile_row(
        target,
        a,
        grid_vertex(grid, hull[low]),
        grid_vertex(grid, hull[high]),
    )
}

fn weight(vertex: usize, magnitude: PolygonWord) -> PolygonWeight {
    PolygonWeight {
        vertex,
        numerator: PolygonInteger {
            negative: false,
            magnitude,
        },
    }
}

const UNUSED_TERM: PolygonWeight = PolygonWeight {
    vertex: 0,
    numerator: PolygonInteger {
        negative: false,
        magnitude: PolygonWord { limbs: [0; 10] },
    },
};

fn point_row(vertex: usize) -> PolygonRotationRow {
    let unit = PolygonWord::from_u64(1);
    PolygonRotationRow {
        denominator: unit,
        term_count: 1,
        terms: [weight(vertex, unit), UNUSED_TERM, UNUSED_TERM],
    }
}

fn segment_weights(target: GridTarget, a: GridVertex, b: GridVertex) -> (i128, i128) {
    let scale = target.denominator as i128;
    let (qx, qy) = target.offset(a);
    let (denominator, numerator) = if a.x != b.x {
        (scale * (b.x - a.x) as i128, qx)
    } else {
        (scale * (b.y - a.y) as i128, qy)
    };
    if denominator < 0 {
        (-denominator, -numerator)
    } else {
        (denominator, numerator)
    }
}

fn segment_row(target: GridTarget, a: GridVertex, b: GridVertex) -> Option<PolygonRotationRow> {
    let (denominator, numerator) = segment_weights(target, a, b);
    if numerator <= 0 || numerator >= denominator {
        return None;
    }
    let first = GridWide::from_nonnegative(denominator - numerator).word();
    let second = GridWide::from_nonnegative(numerator).word();
    Some(PolygonRotationRow {
        denominator: GridWide::from_nonnegative(denominator).word(),
        term_count: 2,
        terms: [
            weight(a.vertex, first),
            weight(b.vertex, second),
            UNUSED_TERM,
        ],
    })
}

struct GridWeights {
    den: GridWide,
    n0: GridWide,
    n1: GridWide,
    n2: GridWide,
}

fn triangle_weights(
    target: GridTarget,
    a: GridVertex,
    b: GridVertex,
    c: GridVertex,
) -> GridWeights {
    let ux = b.x - a.x;
    let uy = b.y - a.y;
    let vx = c.x - a.x;
    let vy = c.y - a.y;
    let scale = target.denominator as i128;
    let (qx, qy) = target.offset(a);
    let den = determinant(ux, uy, scale * vx as i128, scale * vy as i128);
    let n1 = determinant(vx, vy, -qx, -qy);
    let n2 = determinant(ux, uy, qx, qy);
    let n0 = den.subtract(n1).subtract(n2);
    GridWeights { den, n0, n1, n2 }
}

fn compile_row(
    target: GridTarget,
    a: GridVertex,
    b: GridVertex,
    c: GridVertex,
) -> Option<PolygonRotationRow> {
    let GridWeights { den, n0, n1, n2 } = triangle_weights(target, a, b, c);
    if !den.is_positive() || n0.is_negative() || n1.is_negative() || n2.is_negative() {
        return None;
    }
    if n0.is_zero() {
        if n1.is_zero() {
            return Some(point_row(c.vertex));
        }
        if n2.is_zero() {
            return Some(point_row(b.vertex));
        }
        return segment_row(target, b, c);
    }
    if n1.is_zero() {
        if n2.is_zero() {
            return Some(point_row(a.vertex));
        }
        return segment_row(target, a, c);
    }
    if n2.is_zero() {
        return segment_row(target, a, b);
    }
    Some(PolygonRotationRow {
        denominator: den.word(),
        term_count: 3,
        terms: [
            weight(a.vertex, n0.word()),
            weight(b.vertex, n1.word()),
            weight(c.vertex, n2.word()),
        ],
    })
}
