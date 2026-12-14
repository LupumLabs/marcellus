use std::fmt;

use crate::ellipsoid_curl::Rational;

use super::{PlanarWhitneySplit, PlanarWhitneyTriangle, word};

const MAX_CELLS: usize = 16;
const MAX_VERTICES: usize = 48;
const MAX_COARSE_EDGES: usize = 3 * MAX_CELLS;
const LOCAL_EDGES: [[usize; 2]; 3] = [[0, 1], [1, 2], [2, 0]];

/// Failure to register a planar Whitney boundary-edge bisection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanarMeshError {
    /// The coarse mesh must contain between 2 and 16 cells.
    CellCount {
        /// Supplied cell count.
        actual: usize,
    },
    /// The coarse mesh must contain at most 48 vertices.
    VertexCount {
        /// Supplied vertex count.
        actual: usize,
    },
    /// Two coarse vertices have the same coordinates.
    DuplicateVertex {
        /// Earlier vertex index in the supplied order.
        first: usize,
        /// Later vertex index in the supplied order.
        second: usize,
    },
    /// A coarse cell references a vertex outside the supplied vertex slice.
    InvalidVertex {
        /// Index of the cell.
        cell: usize,
        /// Supplied vertex index.
        vertex: usize,
    },
    /// A coarse vertex belongs to no cell.
    UnusedVertex {
        /// Index of the unused vertex.
        vertex: usize,
    },
    /// A coarse cell does not have strictly positive signed area.
    InvalidOrientation {
        /// Index of the cell.
        cell: usize,
    },
    /// Two coarse cells meet outside their shared vertices or shared edge.
    NonconformingCells {
        /// Earlier cell in the supplied order.
        first: usize,
        /// Later cell in the supplied order.
        second: usize,
    },
    /// More than two coarse cells use the same edge.
    NonmanifoldEdge {
        /// Edge endpoints in increasing vertex order.
        edge: [usize; 2],
    },
    /// The two incident coarse cells induce the same orientation on an interior edge.
    InconsistentEdgeOrientation {
        /// Edge endpoints in increasing vertex order.
        edge: [usize; 2],
    },
    /// The number of boundary edges at a coarse vertex is neither zero nor two.
    InvalidBoundaryDegree {
        /// Index of the vertex.
        vertex: usize,
        /// Number of incident boundary edges.
        degree: usize,
    },
    /// A coarse cell cannot be reached from the split parent across shared edges.
    Disconnected {
        /// Index of an unreachable cell.
        cell: usize,
    },
    /// The selected endpoints do not identify a coarse boundary edge.
    InvalidSplitEdge {
        /// Endpoints in the supplied order.
        edge: [usize; 2],
    },
    /// A coarse cell's symmetric electric tensor is not positive definite.
    InvalidElectricMaterial {
        /// Index of the cell.
        cell: usize,
    },
    /// A coarse cell's magnetic weight is not strictly positive.
    InvalidMagneticMaterial {
        /// Index of the cell.
        cell: usize,
    },
    /// Material validation or mass assembly exceeded the exact rational range.
    ArithmeticRange,
    /// A geometry allocation failed.
    Allocation,
}

impl fmt::Display for PlanarMeshError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::CellCount { actual } => {
                write!(
                    f,
                    "the coarse mesh needs 2 to {MAX_CELLS} cells, received {actual}"
                )
            }
            Self::VertexCount { actual } => {
                write!(
                    f,
                    "the coarse mesh supports up to {MAX_VERTICES} vertices, received {actual}"
                )
            }
            Self::DuplicateVertex { first, second } => {
                write!(
                    f,
                    "coarse vertices {first} and {second} have the same coordinates"
                )
            }
            Self::InvalidVertex { cell, vertex } => {
                write!(f, "coarse cell {cell} references absent vertex {vertex}")
            }
            Self::UnusedVertex { vertex } => write!(f, "coarse vertex {vertex} is unused"),
            Self::InvalidOrientation { cell } => {
                write!(f, "coarse cell {cell} must have positive signed area")
            }
            Self::NonconformingCells { first, second } => {
                write!(
                    f,
                    "coarse cells {first} and {second} have a nonconforming intersection"
                )
            }
            Self::NonmanifoldEdge { edge } => {
                write!(f, "coarse edge {edge:?} has more than two incident cells")
            }
            Self::InconsistentEdgeOrientation { edge } => {
                write!(
                    f,
                    "coarse cells induce the same orientation on interior edge {edge:?}"
                )
            }
            Self::InvalidBoundaryDegree { vertex, degree } => {
                write!(
                    f,
                    "coarse vertex {vertex} has {degree} incident boundary edges"
                )
            }
            Self::Disconnected { cell } => {
                write!(
                    f,
                    "coarse cell {cell} is unreachable from the split parent across edges"
                )
            }
            Self::InvalidSplitEdge { edge } => {
                write!(f, "selected edge {edge:?} must be a coarse boundary edge")
            }
            Self::InvalidElectricMaterial { cell } => {
                write!(
                    f,
                    "coarse cell {cell} needs a positive definite electric tensor"
                )
            }
            Self::InvalidMagneticMaterial { cell } => {
                write!(f, "coarse cell {cell} needs a positive magnetic weight")
            }
            Self::ArithmeticRange => {
                f.write_str("planar Whitney assembly exceeded its exact rational range")
            }
            Self::Allocation => f.write_str("unable to allocate planar Whitney geometry storage"),
        }
    }
}

impl std::error::Error for PlanarMeshError {}

#[derive(Debug)]
pub(super) struct Geometry {
    pub(super) coarse_vertex_count: usize,
    pub(super) coarse_edges: Vec<[usize; 2]>,
    pub(super) fine_edges: Vec<[usize; 2]>,
    pub(super) coarse: Vec<Cell>,
    pub(super) fine: Vec<Cell>,
    pub(super) old: Vec<OldEdge>,
    // Fine restriction of the coarse basis, with each coefficient written over 2.
    pub(super) injection: Vec<[Option<(usize, i8)>; 2]>,
    pub(super) release: Vec<usize>,
    pub(super) split: Split,
    inner_cycle: Option<[i8; MAX_COARSE_EDGES]>,
}

impl Geometry {
    // Counterclockwise inner boundary in the full coarse edge order.
    pub(super) fn inner_cycle(&self) -> Option<&[i8]> {
        match &self.inner_cycle {
            Some(cycle) => Some(&cycle[..self.coarse_edges.len()]),
            None => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Cell {
    pub(super) edges: [usize; 3],
    // Incidence of the globally oriented edges in the CCW boundary.
    pub(super) signs: [i8; 3],
    // Local electric mass in the global orientations of `edges`.
    pub(super) mass: [[Rational; 3]; 3],
    pub(super) magnetic_weight: Rational,
    // Positive area in original coordinate tick².
    pub(super) area: Rational,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum OldEdge {
    Copy(usize),
    Split { tail: usize, head: usize },
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Split {
    pub(super) parent: usize,
    pub(super) tail: usize,
    pub(super) head: usize,
    pub(super) median: usize,
}

type Point = [i64; 2];
type Edge = [usize; 2];

#[derive(Clone, Copy)]
struct Triangle {
    vertices: [usize; 3],
    electric: [Rational; 3],
    magnetic_weight: Rational,
}

#[derive(Clone, Copy)]
struct Incident {
    cell: usize,
    sign: i8,
}

type EdgeFaces = [Option<Incident>; 2];

pub(super) fn register(input: PlanarWhitneySplit<'_>) -> Result<Geometry, PlanarMeshError> {
    let PlanarWhitneySplit {
        vertices,
        cells,
        split_edge,
    } = input;
    if !(2..=MAX_CELLS).contains(&cells.len()) {
        return Err(PlanarMeshError::CellCount {
            actual: cells.len(),
        });
    }
    let mut points = doubled_vertices(vertices)?;
    let mut triangles = coarse_triangles(&points[..vertices.len()], cells)?;
    let coarse_edges = ordered_edges(&triangles)?;
    let incidence = coarse_incidence(&triangles, &coarse_edges)?;
    let incidence = &incidence[..coarse_edges.len()];
    validate_conformity(&points, &triangles)?;
    validate_boundary(vertices.len(), &coarse_edges, incidence)?;

    let (edge, _) = directed_edge(split_edge);
    let selected = coarse_edges
        .binary_search(&edge)
        .map_err(|_| PlanarMeshError::InvalidSplitEdge { edge: split_edge })?;
    let [Some(incident), None] = incidence[selected] else {
        return Err(PlanarMeshError::InvalidSplitEdge { edge: split_edge });
    };
    let parent = incident.cell;
    let release = release_radii(&triangles, &coarse_edges, incidence, parent)?;
    let coarse = assemble(&triangles, &points, &coarse_edges)?;
    let inner_cycle = find_inner_cycle(&points[..vertices.len()], &coarse_edges, incidence);

    let midpoint = vertices.len();
    let [a, b] = edge;
    points[midpoint] = [
        (points[a][0] + points[b][0]) / 2,
        (points[a][1] + points[b][1]) / 2,
    ];
    let opposite = bisect(&mut triangles, parent, edge, midpoint);
    let fine_edges = ordered_edges(&triangles)?;
    let fine = assemble(&triangles, &points, &fine_edges)?;
    let split = Split {
        parent,
        tail: edge_index(&fine_edges, [a, midpoint]),
        head: edge_index(&fine_edges, [b, midpoint]),
        median: edge_index(&fine_edges, [opposite, midpoint]),
    };

    let mut old = reserve(coarse_edges.len())?;
    let mut injection = reserve(fine_edges.len())?;
    injection.resize(fine_edges.len(), [None; 2]);
    for (index, &edge) in coarse_edges.iter().enumerate() {
        if index == selected {
            old.push(OldEdge::Split {
                tail: split.tail,
                head: split.head,
            });
        } else {
            let copy = edge_index(&fine_edges, edge);
            old.push(OldEdge::Copy(copy));
            injection[copy] = [Some((index, 2)), None];
        }
    }
    injection[split.tail] = [Some((selected, 1)), None];
    injection[split.head] = [Some((selected, -1)), None];
    // From the opposite corner to the midpoint, the Whitney line integral
    // is the average of the two integrals from that corner to the endpoints.
    injection[split.median] = [a, b].map(|endpoint| {
        let (edge, sign) = directed_edge([opposite, endpoint]);
        Some((edge_index(&coarse_edges, edge), sign))
    });

    Ok(Geometry {
        coarse_vertex_count: vertices.len(),
        coarse_edges,
        fine_edges,
        coarse,
        fine,
        old,
        injection,
        release,
        split,
        inner_cycle,
    })
}

fn doubled_vertices(vertices: &[[i16; 2]]) -> Result<[Point; MAX_VERTICES + 1], PlanarMeshError> {
    if vertices.len() > MAX_VERTICES {
        return Err(PlanarMeshError::VertexCount {
            actual: vertices.len(),
        });
    }
    let mut points = [[0; 2]; MAX_VERTICES + 1];
    for (second, vertex) in vertices.iter().enumerate() {
        let point = vertex.map(|coordinate| 2 * i64::from(coordinate));
        if let Some(first) = points[..second].iter().position(|&p| p == point) {
            return Err(PlanarMeshError::DuplicateVertex { first, second });
        }
        points[second] = point;
    }
    Ok(points)
}

fn coarse_triangles(
    points: &[Point],
    cells: &[PlanarWhitneyTriangle],
) -> Result<Vec<Triangle>, PlanarMeshError> {
    let mut used = [false; MAX_VERTICES];
    let mut triangles = reserve(cells.len() + 1)?;
    for (cell, triangle) in cells.iter().enumerate() {
        let vertices = triangle.vertices;
        for vertex in vertices {
            if vertex >= points.len() {
                return Err(PlanarMeshError::InvalidVertex { cell, vertex });
            }
            used[vertex] = true;
        }
        if orient(vertices.map(|vertex| points[vertex])) <= 0 {
            return Err(PlanarMeshError::InvalidOrientation { cell });
        }
        let [xx, xy, yy] = triangle.electric;
        if xx.numerator <= 0 || yy.numerator <= 0 {
            return Err(PlanarMeshError::InvalidElectricMaterial { cell });
        }
        let electric = triangle.electric.map(word);
        if xy.numerator != 0 {
            let [xx, xy, yy] = electric;
            let diagonal = xx.mul(yy).ok_or(PlanarMeshError::ArithmeticRange)?;
            let cross = xy.mul(xy).ok_or(PlanarMeshError::ArithmeticRange)?;
            if diagonal
                .at_most(cross)
                .ok_or(PlanarMeshError::ArithmeticRange)?
            {
                return Err(PlanarMeshError::InvalidElectricMaterial { cell });
            }
        }
        // The two children inherit the same magnetic weight and each has half
        // the parent area. Half-area injection and flux summation give unit gain
        // independently of that weight.
        if triangle.magnetic.numerator <= 0 {
            return Err(PlanarMeshError::InvalidMagneticMaterial { cell });
        }
        triangles.push(Triangle {
            vertices,
            electric,
            magnetic_weight: word(triangle.magnetic),
        });
    }
    if let Some(vertex) = used[..points.len()].iter().position(|&used| !used) {
        return Err(PlanarMeshError::UnusedVertex { vertex });
    }
    Ok(triangles)
}

fn oriented_edges(vertices: [usize; 3]) -> [(Edge, i8); 3] {
    LOCAL_EDGES.map(|[a, b]| directed_edge([vertices[a], vertices[b]]))
}

fn directed_edge([tail, head]: Edge) -> (Edge, i8) {
    if tail < head {
        ([tail, head], 1)
    } else {
        ([head, tail], -1)
    }
}

fn ordered_edges(triangles: &[Triangle]) -> Result<Vec<Edge>, PlanarMeshError> {
    let mut edges = reserve(3 * triangles.len())?;
    for triangle in triangles {
        edges.extend(oriented_edges(triangle.vertices).map(|(edge, _)| edge));
    }
    edges.sort_unstable();
    edges.dedup();
    Ok(edges)
}

fn edge_index(edges: &[Edge], edge: Edge) -> usize {
    edges
        .binary_search(&edge)
        .expect("edge was constructed from the registered cells")
}

fn coarse_incidence(
    triangles: &[Triangle],
    edges: &[Edge],
) -> Result<[EdgeFaces; MAX_COARSE_EDGES], PlanarMeshError> {
    let mut incidence = [[None; 2]; MAX_COARSE_EDGES];
    for (cell, triangle) in triangles.iter().enumerate() {
        for (edge, sign) in oriented_edges(triangle.vertices) {
            let faces = &mut incidence[edge_index(edges, edge)];
            let slot = faces
                .iter_mut()
                .find(|face| face.is_none())
                .ok_or(PlanarMeshError::NonmanifoldEdge { edge })?;
            *slot = Some(Incident { cell, sign });
        }
    }
    for (&edge, faces) in edges.iter().zip(&incidence) {
        if let [Some(first), Some(second)] = faces
            && first.sign == second.sign
        {
            return Err(PlanarMeshError::InconsistentEdgeOrientation { edge });
        }
    }
    Ok(incidence)
}

fn validate_conformity(points: &[Point], triangles: &[Triangle]) -> Result<(), PlanarMeshError> {
    for (second, triangle) in triangles.iter().enumerate() {
        for (first, previous) in triangles[..second].iter().enumerate() {
            if !conforming(points, previous.vertices, triangle.vertices) {
                return Err(PlanarMeshError::NonconformingCells { first, second });
            }
        }
    }
    Ok(())
}

fn conforming(points: &[Point], left: [usize; 3], right: [usize; 3]) -> bool {
    let a = left.map(|v| points[v]);
    let b = right.map(|v| points[v]);
    // Every extreme point of the intersection of two triangles is a vertex
    // in the other triangle or a proper edge crossing. This includes the
    // endpoints of a collinear edge overlap. Duplicate faces have already
    // failed the oriented incidence check.
    if left
        .iter()
        .any(|v| !right.contains(v) && contains(b, points[*v]))
        || right
            .iter()
            .any(|v| !left.contains(v) && contains(a, points[*v]))
    {
        return false;
    }
    for [i, j] in LOCAL_EDGES {
        for [k, l] in LOCAL_EDGES {
            if opposite_signs(orient([a[i], a[j], b[k]]), orient([a[i], a[j], b[l]]))
                && opposite_signs(orient([b[k], b[l], a[i]]), orient([b[k], b[l], a[j]]))
            {
                return false;
            }
        }
    }
    true
}

fn orient([[ax, ay], [bx, by], [cx, cy]]: [Point; 3]) -> i64 {
    // Doubled i16 points differ by less than 2^17 per component.
    (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)
}

fn contains(triangle: [Point; 3], point: Point) -> bool {
    LOCAL_EDGES
        .into_iter()
        .all(|[a, b]| orient([triangle[a], triangle[b], point]) >= 0)
}

fn opposite_signs(a: i64, b: i64) -> bool {
    (a < 0 && b > 0) || (a > 0 && b < 0)
}

fn validate_boundary(
    vertex_count: usize,
    edges: &[Edge],
    incidence: &[EdgeFaces],
) -> Result<(), PlanarMeshError> {
    let mut degrees = [0; MAX_VERTICES];
    for (&[a, b], faces) in edges.iter().zip(incidence) {
        if let [Some(_), None] = faces {
            degrees[a] += 1;
            degrees[b] += 1;
        }
    }
    for (vertex, &degree) in degrees[..vertex_count].iter().enumerate() {
        if degree != 0 && degree != 2 {
            return Err(PlanarMeshError::InvalidBoundaryDegree { vertex, degree });
        }
    }
    Ok(())
}

fn find_inner_cycle(
    points: &[Point],
    edges: &[Edge],
    incidence: &[EdgeFaces],
) -> Option<[i8; MAX_COARSE_EDGES]> {
    let mut outgoing = [None; MAX_VERTICES];
    for (edge, (&[a, b], faces)) in edges.iter().zip(incidence).enumerate() {
        if let [Some(face), None] = faces {
            let (tail, head) = if face.sign > 0 { (a, b) } else { (b, a) };
            if outgoing[tail].replace((edge, head, face.sign)).is_some() {
                return None;
            }
        }
    }

    // The oriented cell boundaries cancel in pairs along interior edges.
    // Each remaining boundary vertex has one incoming and one outgoing edge.
    let mut outer = false;
    let mut inner = None;
    while let Some(start) = outgoing.iter().position(Option::is_some) {
        let mut cycle = [0; MAX_COARSE_EDGES];
        let mut vertex = start;
        let mut signed_area = 0;
        loop {
            let (edge, head, sign) = outgoing[vertex].take()?;
            // The shoelace sum fits i64 for at most 48 edges on doubled i16 points.
            signed_area += orient([[0, 0], points[vertex], points[head]]);
            cycle[edge] = -sign;
            vertex = head;
            if vertex == start {
                break;
            }
        }
        if signed_area > 0 && !outer {
            outer = true;
        } else if signed_area < 0 && inner.is_none() {
            // Reverse the mesh-induced clockwise orientation along the hole.
            inner = Some(cycle);
        } else {
            return None;
        }
    }
    if outer { inner } else { None }
}

fn release_radii(
    triangles: &[Triangle],
    edges: &[Edge],
    incidence: &[EdgeFaces],
    parent: usize,
) -> Result<Vec<usize>, PlanarMeshError> {
    let mut distance = [usize::MAX; MAX_CELLS];
    let mut queue = [0; MAX_CELLS];
    distance[parent] = 0;
    queue[0] = parent;
    let mut pending = 1;
    let mut visited = 0;
    while visited < pending {
        let cell = queue[visited];
        visited += 1;
        for (edge, _) in oriented_edges(triangles[cell].vertices) {
            let [Some(first), Some(second)] = incidence[edge_index(edges, edge)] else {
                continue;
            };
            let neighbor = if first.cell == cell {
                second.cell
            } else {
                first.cell
            };
            if distance[neighbor] == usize::MAX {
                distance[neighbor] = distance[cell] + 1;
                queue[pending] = neighbor;
                pending += 1;
            }
        }
    }
    if let Some(cell) = distance[..triangles.len()]
        .iter()
        .position(|&d| d == usize::MAX)
    {
        return Err(PlanarMeshError::Disconnected { cell });
    }
    let mut release = reserve(edges.len())?;
    for faces in incidence {
        release.push(
            faces
                .iter()
                .flatten()
                .map(|face| distance[face.cell])
                .max()
                .expect("each registered edge occurs in at least one cell"),
        );
    }
    Ok(release)
}

fn bisect(triangles: &mut Vec<Triangle>, parent: usize, edge: Edge, midpoint: usize) -> usize {
    let Triangle {
        vertices,
        electric,
        magnetic_weight,
    } = triangles[parent];
    let side = oriented_edges(vertices)
        .iter()
        .position(|&(candidate, _)| candidate == edge)
        .expect("the split edge is incident to the registered parent");
    let [tail, head] = LOCAL_EDGES[side].map(|vertex| vertices[vertex]);
    let opposite = vertices[(side + 2) % 3];
    triangles[parent].vertices = [tail, midpoint, opposite];
    triangles.push(Triangle {
        vertices: [midpoint, head, opposite],
        electric,
        magnetic_weight,
    });
    opposite
}

fn assemble(
    triangles: &[Triangle],
    points: &[Point],
    edges: &[Edge],
) -> Result<Vec<Cell>, PlanarMeshError> {
    let mut cells = reserve(triangles.len())?;
    for triangle in triangles {
        let oriented = oriented_edges(triangle.vertices);
        let edges = oriented.map(|(edge, _)| edge_index(edges, edge));
        let signs = oriented.map(|(_, sign)| sign);
        let corners = triangle.vertices.map(|vertex| points[vertex]);
        let determinant = orient(corners);
        let mass = local_mass(corners, determinant, triangle.electric, signs)
            .ok_or(PlanarMeshError::ArithmeticRange)?;
        cells.push(Cell {
            edges,
            signs,
            mass,
            magnetic_weight: triangle.magnetic_weight,
            area: Rational::from_word(determinant, 8),
        });
    }
    Ok(cells)
}

fn local_mass(
    corners: [Point; 3],
    determinant: i64,
    electric: [Rational; 3],
    signs: [i8; 3],
) -> Option<[[Rational; 3]; 3]> {
    // Integer numerators of the barycentric gradients in doubled coordinates.
    let gradients: [Point; 3] = std::array::from_fn(|vertex| {
        let [ax, ay] = corners[(vertex + 1) % 3];
        let [bx, by] = corners[(vertex + 2) % 3];
        [ay - by, bx - ax]
    });
    let mut samples = [[[0; 2]; 3]; 3];
    let mut sums = [[0; 2]; 3];
    for (edge, [tail, head]) in LOCAL_EDGES.into_iter().enumerate() {
        let sign = i64::from(signs[edge]);
        samples[edge][tail] = gradients[head].map(|x| sign * x);
        samples[edge][head] = gradients[tail].map(|x| -sign * x);
        for axis in 0..2 {
            sums[edge][axis] = samples[edge][tail][axis] + samples[edge][head][axis];
        }
    }
    // The integrated pairing is the pairing of sample sums plus the pairings
    // at matching vertices, times area/12. Dividing each gradient numerator
    // by the determinant leaves 1/(24*determinant). Length doubling cancels
    // between the area and the gradients. The determinant and all sample
    // products and sums fit i64 since coordinate differences are below 2^17.
    let denominator = (24 * determinant) as u64;
    let mut mass = [[Rational::ZERO; 3]; 3];
    for row in 0..3 {
        for col in row..3 {
            let mut coefficients = tensor_coefficients(sums[row], sums[col]);
            for (left, right) in samples[row].into_iter().zip(samples[col]) {
                for (total, term) in coefficients
                    .iter_mut()
                    .zip(tensor_coefficients(left, right))
                {
                    *total += term;
                }
            }
            let mut value = Rational::ZERO;
            for (coefficient, material) in coefficients.into_iter().zip(electric) {
                let term = Rational::from_word(coefficient, denominator).mul(material)?;
                value = value.add(term)?;
            }
            mass[row][col] = value;
            mass[col][row] = value;
        }
    }
    Some(mass)
}

fn tensor_coefficients([ax, ay]: Point, [bx, by]: Point) -> [i64; 3] {
    [ax * bx, ax * by + ay * bx, ay * by]
}

fn reserve<T>(size: usize) -> Result<Vec<T>, PlanarMeshError> {
    super::reserve(size).ok_or(PlanarMeshError::Allocation)
}
