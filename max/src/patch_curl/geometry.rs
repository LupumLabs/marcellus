use std::{
    fmt,
    num::{NonZeroU32, NonZeroUsize},
};

use crate::ellipsoid_curl::Rational;
use crate::replay::curl::FrozenWorkTest;
use crate::tetrahedral::{
    MAX_CELLS, TetraMesh, TetraOverlapPiece, TetraTransfer, TetraTransferError, TickTetrahedron,
    oriented_six_volume,
};

use super::{MAX_DIMENSION, PatchSide, chain::WhitneyPatchChainError};

mod kernel;

use kernel::{
    EdgeSamples, Vector, barycentric, edge_curl, edge_samples, gradients, integrated_dot,
    replacement_volume6,
};

const TETRAHEDRON_EDGES: [[usize; 2]; 6] = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];

/// A directed Whitney edge identified by its endpoints in the common Cartesian ticks.
///
/// Its field has unit line integral from tail to head on that edge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WhitneyEdge {
    /// Cartesian tick coordinates of the start vertex.
    pub tail: [i16; 3],
    /// Cartesian tick coordinates of the end vertex.
    pub head: [i16; 3],
}

/// A face-to-face tetrahedral mesh with a selected, ordered Whitney basis.
#[derive(Clone, Copy, Debug)]
pub struct WhitneyMesh<'a> {
    /// Nondegenerate cells in either vertex orientation.
    pub cells: &'a [TickTetrahedron],
    /// Global directed edges in coefficient order. Unlisted edge coefficients are zero.
    pub edges: &'a [WhitneyEdge],
}

/// A positive rational physical length per Cartesian tick.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WhitneyTickLength {
    /// Numerator of the length per tick.
    pub numerator: NonZeroU32,
    /// Denominator of the length per tick.
    pub denominator: NonZeroU32,
}

/// Geometry and test basis for the fixed two-patch Whitney curl verifier.
///
/// The common refinement must pass the tetrahedral transfer checks. Each
/// pair of cells within either mesh additionally needs a separating facet
/// of one member with only common vertices of the other cell on its plane.
/// This sufficient face-to-face check can reject conforming meshes.
/// Arithmetic uses checked exact rational operations.
#[derive(Clone, Copy, Debug)]
pub struct WhitneyPatchGeometry<'a> {
    /// Original Whitney mesh, the conductor mesh of the refinement.
    pub source: WhitneyMesh<'a>,
    /// Target Whitney mesh, the field mesh of the refinement.
    pub target: WhitneyMesh<'a>,
    /// Candidate common refinement with parent indices in the two mesh orders.
    pub refinement: &'a [TetraOverlapPiece],
    /// Owner of each target cell in target cell order. Both owners must occur.
    pub target_patches: &'a [PatchSide],
    /// Declared tests in moment order, each a combination in target edge order.
    pub tests: &'a [FrozenWorkTest<'a>],
    /// Physical length of one tick, common to both meshes.
    pub tick_length: WhitneyTickLength,
}

/// Geometry and tests for Whitney curl verification on ordered patches.
///
/// A chain joins consecutive patches. [`WhitneyPatchTreeGeometry`] adds parent
/// links to the same declaration and [`WhitneyPatchGraphGeometry`] declared
/// patch pairs. The meshes and common refinement use the exact geometric
/// admission checks of [`WhitneyPatchGeometry`].
///
/// [`WhitneyPatchTreeGeometry`]: crate::replay::whitney::WhitneyPatchTreeGeometry
/// [`WhitneyPatchGraphGeometry`]: crate::replay::whitney::WhitneyPatchGraphGeometry
#[derive(Clone, Copy, Debug)]
pub struct WhitneyPatchChainGeometry<'a> {
    /// Original Whitney mesh, the conductor mesh of the refinement.
    pub source: WhitneyMesh<'a>,
    /// Target Whitney mesh, the field mesh of the refinement.
    pub target: WhitneyMesh<'a>,
    /// Candidate common refinement with parent indices in the two mesh orders.
    pub refinement: &'a [TetraOverlapPiece],
    /// One owner in `0..patch_count` per target cell in target cell order.
    pub target_patches: &'a [usize],
    /// Number of ordered patches, at most 64. Every patch must own a target cell.
    pub patch_count: NonZeroUsize,
    /// Declared tests in moment order, each a combination in target edge order.
    pub tests: &'a [FrozenWorkTest<'a>],
    /// Physical length of one tick, common to both meshes.
    pub tick_length: WhitneyTickLength,
}

/// Failure to register Whitney geometry or assemble its exact tables.
///
/// Mesh diagnostics use the refinement's conductor side for the source and
/// field side for the target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhitneyGeometryError {
    /// A mesh has more than 64 selected edge coordinates.
    EdgeLimit {
        /// Mesh containing the edge basis.
        mesh: TetraMesh,
        /// Supplied edge count.
        actual: usize,
    },
    /// A test has the wrong number of target coefficients.
    TestShape {
        /// Index of the test in moment order.
        test: usize,
        /// Number of target edges.
        expected: usize,
        /// Supplied coefficient count.
        actual: usize,
    },
    /// The owner list has the wrong number of target cells.
    PatchShape {
        /// Number of target cells.
        expected: usize,
        /// Supplied owner count.
        actual: usize,
    },
    /// The indicated side owns no target cells.
    EmptyPatch(PatchSide),
    /// The common refinement or one of its parent meshes failed admission.
    Transfer(TetraTransferError),
    /// The checker found no qualifying face-to-face separation.
    NonconformingCells {
        /// Mesh containing both cells.
        mesh: TetraMesh,
        /// Earlier cell in input order.
        first: usize,
        /// Later cell in input order.
        second: usize,
    },
    /// The edge's tail and head are the same vertex.
    DegenerateEdge {
        /// Mesh containing the edge list.
        mesh: TetraMesh,
        /// Index in the supplied edge order.
        edge: usize,
    },
    /// The same unordered edge occurs more than once.
    DuplicateEdge {
        /// Mesh containing both edge entries.
        mesh: TetraMesh,
        /// Earlier edge in input order.
        first: usize,
        /// Later edge in input order.
        second: usize,
    },
    /// No cell of the mesh contains both endpoints of the edge.
    AbsentEdge {
        /// Mesh containing the edge list.
        mesh: TetraMesh,
        /// Index in the supplied edge order.
        edge: usize,
    },
    /// A rational calculation exceeded the exact arithmetic range.
    ArithmeticRange,
    /// A geometry or table allocation failed.
    Allocation,
}

impl fmt::Display for WhitneyGeometryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EdgeLimit { mesh, actual } => write!(
                f,
                "the {} Whitney basis supports at most {MAX_DIMENSION} edges, received {actual}",
                mesh_name(*mesh)
            ),
            Self::TestShape {
                test,
                expected,
                actual,
            } => write!(
                f,
                "Whitney test {test} needs {expected} target coefficients, received {actual}"
            ),
            Self::PatchShape { expected, actual } => write!(
                f,
                "Whitney geometry needs {expected} target cell owners, received {actual}"
            ),
            Self::EmptyPatch(side) => write!(f, "Whitney patch {side:?} owns no target cells"),
            Self::Transfer(error) => error.fmt(f),
            Self::NonconformingCells {
                mesh,
                first,
                second,
            } => write!(
                f,
                "no face-to-face separation found for {} cells {first} and {second}",
                mesh_name(*mesh)
            ),
            Self::DegenerateEdge { mesh, edge } => write!(
                f,
                "{} Whitney edge {edge} has equal endpoints",
                mesh_name(*mesh)
            ),
            Self::DuplicateEdge {
                mesh,
                first,
                second,
            } => write!(
                f,
                "{} Whitney edges {first} and {second} have the same unordered endpoints",
                mesh_name(*mesh)
            ),
            Self::AbsentEdge { mesh, edge } => write!(
                f,
                "{} Whitney edge {edge} is absent from the mesh cells",
                mesh_name(*mesh)
            ),
            Self::ArithmeticRange => {
                f.write_str("Whitney assembly exceeded its exact rational range")
            }
            Self::Allocation => f.write_str("unable to allocate Whitney assembly storage"),
        }
    }
}

impl std::error::Error for WhitneyGeometryError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Transfer(error) => Some(error),
            _ => None,
        }
    }
}

fn mesh_name(mesh: TetraMesh) -> &'static str {
    match mesh {
        TetraMesh::Conductor => "source",
        TetraMesh::Field => "target",
    }
}

#[derive(Debug)]
pub(super) struct GeometryAssembly {
    // Row-major in declared test order by original source edge order.
    pub(super) cross_gram: Vec<Rational>,
    pub(super) patches: [PatchGeometry; 2],
}

#[derive(Debug)]
pub(super) struct ChainGeometryAssembly {
    // Row-major in declared test order by original source edge order.
    pub(super) cross_gram: Vec<Rational>,
    pub(super) patches: Vec<PatchGeometry>,
}

#[derive(Debug)]
pub(super) struct PatchGeometry {
    // Strictly increasing global target indices present on owned cells.
    pub(super) edges: Vec<usize>,
    // Row-major in test order by local edge order.
    pub(super) work: Vec<Rational>,
    // Three rows per owned cell in target cell order, each by local edge.
    pub(super) curl: Vec<Rational>,
    // The tick cell volume divided by physical tick length, once per curl row.
    pub(super) weights: Vec<Rational>,
}

#[derive(Clone, Copy)]
struct CellEdge {
    global: usize,
    endpoints: [usize; 2],
}

struct Cell {
    vertices: TickTetrahedron,
    signed_volume6: i64,
    gradients: [Vector; 4],
    edges: [Option<CellEdge>; 6],
}

#[derive(Clone, Copy)]
struct LocalSamples {
    global: usize,
    values: EdgeSamples,
}

impl Cell {
    fn samples(
        &self,
        points: TickTetrahedron,
    ) -> Result<[Option<LocalSamples>; 6], WhitneyGeometryError> {
        let lambda = barycentric(self.vertices, self.signed_volume6, points);
        let mut samples = [None; 6];
        for (sample, edge) in samples.iter_mut().zip(self.edges) {
            let Some(edge) = edge else { continue };
            let values = edge_samples(edge.endpoints, &self.gradients, &lambda)
                .ok_or(WhitneyGeometryError::ArithmeticRange)?;
            *sample = Some(LocalSamples {
                global: edge.global,
                values,
            });
        }
        Ok(samples)
    }
}

struct PreparedGeometry<'a> {
    target: Vec<Cell>,
    target_edge_count: usize,
    tests: &'a [FrozenWorkTest<'a>],
    tick: Rational,
    inverse_tick: Rational,
    cross_gram: Vec<Rational>,
}

pub(super) fn assemble(
    input: &WhitneyPatchGeometry<'_>,
) -> Result<GeometryAssembly, WhitneyGeometryError> {
    check_basis_shape(input.source, input.target, input.tests)?;
    let expected = input.target.cells.len();
    let actual = input.target_patches.len();
    if actual != expected {
        return Err(WhitneyGeometryError::PatchShape { expected, actual });
    }
    check_target_capacity(expected)?;
    for side in PatchSide::BOTH {
        if !input.target_patches.contains(&side) {
            return Err(WhitneyGeometryError::EmptyPatch(side));
        }
    }

    let geometry = prepare_geometry(
        input.source,
        input.target,
        input.refinement,
        input.tests,
        input.tick_length,
    )?;
    let patches = [
        assemble_patch(&geometry, input.target_patches, PatchSide::Left)?,
        assemble_patch(&geometry, input.target_patches, PatchSide::Right)?,
    ];
    Ok(GeometryAssembly {
        cross_gram: geometry.cross_gram,
        patches,
    })
}

pub(super) fn assemble_chain(
    input: &WhitneyPatchChainGeometry<'_>,
) -> Result<ChainGeometryAssembly, WhitneyPatchChainError> {
    use WhitneyPatchChainError::Geometry;

    let patch_count = input.patch_count.get();
    if patch_count > MAX_CELLS {
        return Err(WhitneyPatchChainError::PatchCount {
            actual: patch_count,
        });
    }
    check_basis_shape(input.source, input.target, input.tests).map_err(Geometry)?;
    let expected = input.target.cells.len();
    let actual = input.target_patches.len();
    if actual != expected {
        return Err(WhitneyPatchChainError::OwnerShape { expected, actual });
    }
    check_target_capacity(expected).map_err(Geometry)?;
    let mut present = [false; MAX_CELLS];
    for (cell, &patch) in input.target_patches.iter().enumerate() {
        if patch >= patch_count {
            return Err(WhitneyPatchChainError::OwnerOutOfRange { cell, patch });
        }
        present[patch] = true;
    }
    if let Some(patch) = present[..patch_count].iter().position(|&owned| !owned) {
        return Err(WhitneyPatchChainError::EmptyPatch { patch });
    }

    let geometry = prepare_geometry(
        input.source,
        input.target,
        input.refinement,
        input.tests,
        input.tick_length,
    )
    .map_err(Geometry)?;
    let mut patches = reserved(patch_count).map_err(Geometry)?;
    for patch in 0..patch_count {
        patches.push(assemble_patch(&geometry, input.target_patches, patch).map_err(Geometry)?);
    }
    Ok(ChainGeometryAssembly {
        cross_gram: geometry.cross_gram,
        patches,
    })
}

fn check_basis_shape(
    source: WhitneyMesh<'_>,
    target: WhitneyMesh<'_>,
    tests: &[FrozenWorkTest<'_>],
) -> Result<(), WhitneyGeometryError> {
    for (mesh, actual) in [
        (TetraMesh::Conductor, source.edges.len()),
        (TetraMesh::Field, target.edges.len()),
    ] {
        if actual > MAX_DIMENSION {
            return Err(WhitneyGeometryError::EdgeLimit { mesh, actual });
        }
    }
    let expected = target.edges.len();
    for (test, combination) in tests.iter().enumerate() {
        let actual = combination.numerators.len();
        if actual != expected {
            return Err(WhitneyGeometryError::TestShape {
                test,
                expected,
                actual,
            });
        }
    }
    Ok(())
}

fn check_target_capacity(count: usize) -> Result<(), WhitneyGeometryError> {
    if !(1..=MAX_CELLS).contains(&count) {
        return Err(WhitneyGeometryError::Transfer(TetraTransferError::Capacity));
    }
    Ok(())
}

fn prepare_geometry<'a>(
    source_mesh: WhitneyMesh<'_>,
    target_mesh: WhitneyMesh<'_>,
    refinement: &[TetraOverlapPiece],
    tests: &'a [FrozenWorkTest<'a>],
    tick_length: WhitneyTickLength,
) -> Result<PreparedGeometry<'a>, WhitneyGeometryError> {
    // Admission covers these same immutable cells and refinement pieces.
    TetraTransfer::new(source_mesh.cells, target_mesh.cells, refinement).map_err(|error| {
        match error {
            TetraTransferError::Allocation => WhitneyGeometryError::Allocation,
            error => WhitneyGeometryError::Transfer(error),
        }
    })?;

    let source = prepare_mesh(source_mesh, TetraMesh::Conductor)?;
    let target = prepare_mesh(target_mesh, TetraMesh::Field)?;
    let numerator = tick_length.numerator.get();
    let denominator = tick_length.denominator.get();
    let tick = Rational::from_word(i64::from(numerator), u64::from(denominator));
    let inverse_tick = Rational::from_word(i64::from(denominator), u64::from(numerator));
    let target_edge_count = target_mesh.edges.len();
    let cross_gram = assemble_cross_gram(
        tests,
        refinement,
        &source,
        &target,
        source_mesh.edges.len(),
        target_edge_count,
        tick,
    )?;
    Ok(PreparedGeometry {
        target,
        target_edge_count,
        tests,
        tick,
        inverse_tick,
        cross_gram,
    })
}

fn prepare_mesh(mesh: WhitneyMesh<'_>, side: TetraMesh) -> Result<Vec<Cell>, WhitneyGeometryError> {
    for (edge, &endpoints) in mesh.edges.iter().enumerate() {
        if endpoints.tail == endpoints.head {
            return Err(WhitneyGeometryError::DegenerateEdge { mesh: side, edge });
        }
        let reversed = WhitneyEdge {
            tail: endpoints.head,
            head: endpoints.tail,
        };
        if let Some(first) = mesh.edges[..edge]
            .iter()
            .position(|&previous| previous == endpoints || previous == reversed)
        {
            return Err(WhitneyGeometryError::DuplicateEdge {
                mesh: side,
                first,
                second: edge,
            });
        }
    }
    let mut cells: Vec<Cell> = reserved(mesh.cells.len())?;
    let mut present = [false; MAX_DIMENSION];
    for (second, &vertices) in mesh.cells.iter().enumerate() {
        let signed_volume6 = oriented_six_volume(vertices);
        if let Some(first) = cells.iter().position(|cell| {
            !has_conforming_facet(&cell.vertices, cell.signed_volume6, &vertices)
                && !has_conforming_facet(&vertices, signed_volume6, &cell.vertices)
        }) {
            return Err(WhitneyGeometryError::NonconformingCells {
                mesh: side,
                first,
                second,
            });
        }
        let edges = TETRAHEDRON_EDGES.map(|[a, b]| {
            let tail = vertices[a];
            let head = vertices[b];
            mesh.edges.iter().enumerate().find_map(|(global, edge)| {
                let endpoints = if edge.tail == tail && edge.head == head {
                    [a, b]
                } else if edge.tail == head && edge.head == tail {
                    [b, a]
                } else {
                    return None;
                };
                present[global] = true;
                Some(CellEdge { global, endpoints })
            })
        });
        cells.push(Cell {
            vertices,
            signed_volume6,
            gradients: gradients(vertices, signed_volume6),
            edges,
        });
    }
    if let Some(edge) = present[..mesh.edges.len()].iter().position(|&seen| !seen) {
        return Err(WhitneyGeometryError::AbsentEdge { mesh: side, edge });
    }
    Ok(cells)
}

fn has_conforming_facet(
    left: &TickTetrahedron,
    signed_volume6: i64,
    right: &TickTetrahedron,
) -> bool {
    (0..4).any(|opposite| {
        right.iter().all(|&point| {
            let volume6 = replacement_volume6(*left, opposite, point);
            // With separated interiors, intersection is confined to the plane.
            // Its tight vertices in the second tetrahedron must belong to both.
            if volume6 == 0 {
                left.contains(&point)
            } else {
                (volume6 < 0) != (signed_volume6 < 0)
            }
        })
    })
}

fn assemble_cross_gram(
    tests: &[FrozenWorkTest<'_>],
    refinement: &[TetraOverlapPiece],
    source: &[Cell],
    target: &[Cell],
    columns: usize,
    rows: usize,
    tick: Rational,
) -> Result<Vec<Rational>, WhitneyGeometryError> {
    if tests.is_empty() || columns == 0 || rows == 0 {
        return rational_zeros(tests.len() * columns);
    }
    let mut gram = rational_zeros(rows * columns)?;
    for piece in refinement {
        let left = target[piece.field].samples(piece.vertices)?;
        let right = source[piece.conductor].samples(piece.vertices)?;
        // Two Whitney factors contribute h^-2 and physical volume contributes h^3.
        let measure = Rational::from_word(oriented_six_volume(piece.vertices).abs(), 120)
            .mul(tick)
            .ok_or(WhitneyGeometryError::ArithmeticRange)?;
        add_gram(
            &mut gram,
            columns,
            &left,
            &right,
            measure,
            std::convert::identity,
        )?;
    }
    apply_tests(tests, columns, &gram)
}

fn assemble_patch<Owner: PartialEq>(
    geometry: &PreparedGeometry<'_>,
    owners: &[Owner],
    patch: Owner,
) -> Result<PatchGeometry, WhitneyGeometryError> {
    let owned_cells = geometry
        .target
        .iter()
        .zip(owners)
        .filter_map(|(cell, owner)| (owner == &patch).then_some(cell));
    let mut active = [false; MAX_DIMENSION];
    let mut rows = 0;
    for cell in owned_cells.clone() {
        rows += 3;
        for edge in cell.edges.iter().flatten() {
            active[edge.global] = true;
        }
    }
    let mut edges = reserved(active.iter().filter(|&&present| present).count())?;
    let mut local_of = [0; MAX_DIMENSION];
    for (global, &present) in active.iter().enumerate() {
        if present {
            local_of[global] = edges.len();
            edges.push(global);
        }
    }

    let columns = edges.len();
    let mut curl = rational_zeros(rows * columns)?;
    let mut weights = rational_zeros(rows)?;
    let mut gram = if geometry.tests.is_empty() {
        Vec::new()
    } else {
        rational_zeros(geometry.target_edge_count * columns)?
    };
    let mut row = 0;
    for cell in owned_cells {
        // Three cell curl rows in ticks use h^3 / h^4 in physical energy.
        let volume6 = cell.signed_volume6.abs();
        let weight = Rational::from_word(volume6, 6)
            .mul(geometry.inverse_tick)
            .ok_or(WhitneyGeometryError::ArithmeticRange)?;
        weights[row..row + 3].fill(weight);
        for edge in cell.edges.iter().flatten() {
            let components = edge_curl(edge.endpoints, &cell.gradients)
                .ok_or(WhitneyGeometryError::ArithmeticRange)?;
            let column = local_of[edge.global];
            for (axis, value) in components.into_iter().enumerate() {
                curl[(row + axis) * columns + column] = value;
            }
        }
        if !gram.is_empty() {
            let samples = cell.samples(cell.vertices)?;
            let measure = Rational::from_word(volume6, 120)
                .mul(geometry.tick)
                .ok_or(WhitneyGeometryError::ArithmeticRange)?;
            add_gram(&mut gram, columns, &samples, &samples, measure, |index| {
                local_of[index]
            })?;
        }
        row += 3;
    }
    let work = apply_tests(geometry.tests, columns, &gram)?;
    Ok(PatchGeometry {
        edges,
        work,
        curl,
        weights,
    })
}

fn add_gram(
    gram: &mut [Rational],
    columns: usize,
    left: &[Option<LocalSamples>; 6],
    right: &[Option<LocalSamples>; 6],
    measure: Rational,
    column_of: impl Fn(usize) -> usize,
) -> Result<(), WhitneyGeometryError> {
    for left in left.iter().flatten() {
        for right in right.iter().flatten() {
            let entry = &mut gram[left.global * columns + column_of(right.global)];
            let value = integrated_dot(&left.values, &right.values, measure)
                .ok_or(WhitneyGeometryError::ArithmeticRange)?;
            *entry = entry
                .add(value)
                .ok_or(WhitneyGeometryError::ArithmeticRange)?;
        }
    }
    Ok(())
}

fn apply_tests(
    tests: &[FrozenWorkTest<'_>],
    columns: usize,
    gram: &[Rational],
) -> Result<Vec<Rational>, WhitneyGeometryError> {
    if columns == 0 {
        return Ok(Vec::new());
    }
    let mut work = rational_zeros(tests.len() * columns)?;
    for (test, row) in tests.iter().zip(work.chunks_exact_mut(columns)) {
        let denominator = u64::from(test.denominator.get());
        for (&coefficient, gram_row) in test.numerators.iter().zip(gram.chunks_exact(columns)) {
            if coefficient == 0 {
                continue;
            }
            let coefficient = Rational::from_word(i64::from(coefficient), denominator);
            for (total, &value) in row.iter_mut().zip(gram_row) {
                let increment = coefficient
                    .mul(value)
                    .ok_or(WhitneyGeometryError::ArithmeticRange)?;
                *total = total
                    .add(increment)
                    .ok_or(WhitneyGeometryError::ArithmeticRange)?;
            }
        }
    }
    Ok(work)
}

fn rational_zeros(length: usize) -> Result<Vec<Rational>, WhitneyGeometryError> {
    crate::error::zeros(length, Rational::ZERO).map_err(|_| WhitneyGeometryError::Allocation)
}

fn reserved<T>(capacity: usize) -> Result<Vec<T>, WhitneyGeometryError> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(capacity)
        .map_err(|_| WhitneyGeometryError::Allocation)?;
    Ok(values)
}
