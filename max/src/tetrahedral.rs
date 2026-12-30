use std::fmt;

use crate::error::zeros;

mod kernel;
mod motion;

// Re-exported for `cert` modules at the bottom of this file to preserve line numbers.
use kernel::{Geometry, pair_component, scale_moments};
pub use motion::{TetrahedronMotion, TetrahedronMotionError};

pub(crate) const MAX_CELLS: usize = 64;
const MAX_PIECES: usize = 128;

/// Four vertices of an affine tetrahedron in common Cartesian ticks.
pub type TickTetrahedron = [[i16; 3]; 4];

/// Three affine component rows, in x, y and z order.
///
/// Each row stores coefficients of 1, x, y and z in tick coordinates.
pub type AffineFieldCounts = [[i32; 4]; 3];

/// One tetrahedron of a candidate common refinement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TetraOverlapPiece {
    /// Parent index in the conductor mesh.
    pub conductor: usize,
    /// Parent index in the field mesh.
    pub field: usize,
    /// The piece in the same Cartesian ticks as both meshes.
    pub vertices: TickTetrahedron,
}

/// One side of a tetrahedral transfer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TetraMesh {
    /// Cellwise current density.
    Conductor,
    /// Cellwise affine field.
    Field,
}

/// Refusal to register or apply a tetrahedral transfer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TetraTransferError {
    /// Each mesh needs one to 64 cells, with at most 128 refinement pieces in total.
    Capacity,
    /// A parent tetrahedron has zero volume.
    DegenerateParent {
        /// Mesh containing the cell.
        mesh: TetraMesh,
        /// Cell index.
        cell: usize,
    },
    /// The checker found no separating facet for a pair of cells.
    UnseparatedParents {
        /// Mesh containing both cells.
        mesh: TetraMesh,
        /// Earlier cell in input order.
        first: usize,
        /// Later cell in input order.
        second: usize,
    },
    /// A refinement tetrahedron has zero volume.
    DegeneratePiece {
        /// Piece index.
        piece: usize,
    },
    /// A refinement piece names a parent index outside its mesh.
    ParentIndex {
        /// Piece index.
        piece: usize,
        /// Mesh containing the proposed parent.
        mesh: TetraMesh,
        /// Supplied parent index.
        cell: usize,
    },
    /// A refinement piece is outside its named parent.
    OutsideParent {
        /// Piece index.
        piece: usize,
        /// Mesh containing the parent.
        mesh: TetraMesh,
        /// Parent index.
        cell: usize,
    },
    /// The checker found no separating facet for a pair of refinement pieces.
    UnseparatedPieces {
        /// Earlier piece in input order.
        first: usize,
        /// Later piece in input order.
        second: usize,
    },
    /// Contained, disjoint pieces fail to fill a parent by volume.
    Coverage {
        /// Mesh containing the parent.
        mesh: TetraMesh,
        /// Parent index.
        cell: usize,
        /// Six times the parent's volume in cubic ticks.
        parent_volume6: i64,
        /// Six times the volume of its assigned pieces.
        piece_volume6: i64,
    },
    /// The action input has the wrong number of cells.
    Shape {
        /// Mesh ordering required by the action.
        mesh: TetraMesh,
        /// Expected number of cells.
        expected: usize,
        /// Supplied number of cells.
        actual: usize,
    },
    /// A registration or output allocation failed.
    Allocation,
}

impl fmt::Display for TetraTransferError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Capacity => write!(
                f,
                "tetrahedral transfer requires one to {MAX_CELLS} cells per mesh and at most {MAX_PIECES} pieces"
            ),
            Self::DegenerateParent { mesh, cell } => {
                write!(
                    f,
                    "tetrahedral transfer found zero volume in {mesh:?} cell {cell}"
                )
            }
            Self::UnseparatedParents {
                mesh,
                first,
                second,
            } => write!(
                f,
                "no separating facet for {mesh:?} cells {first} and {second}"
            ),
            Self::DegeneratePiece { piece } => {
                write!(f, "tetrahedral refinement piece {piece} has zero volume")
            }
            Self::ParentIndex { piece, mesh, cell } => {
                write!(f, "piece {piece} names absent {mesh:?} cell {cell}")
            }
            Self::OutsideParent { piece, mesh, cell } => {
                write!(f, "piece {piece} extends outside {mesh:?} cell {cell}")
            }
            Self::UnseparatedPieces { first, second } => {
                write!(
                    f,
                    "no separating facet for refinement pieces {first} and {second}"
                )
            }
            Self::Coverage {
                mesh,
                cell,
                parent_volume6,
                piece_volume6,
            } => write!(
                f,
                "piece coverage for {mesh:?} cell {cell} is {piece_volume6}/6 cubic ticks, expected {parent_volume6}/6"
            ),
            Self::Shape {
                mesh,
                expected,
                actual,
            } => write!(f, "expected {expected} {mesh:?} cells, received {actual}"),
            Self::Allocation => f.write_str("unable to allocate tetrahedral transfer storage"),
        }
    }
}

impl std::error::Error for TetraTransferError {}

/// Exact volume pairing between constant cell currents and affine cell fields.
///
/// The admitted refinement covers both meshes up to sets of zero volume.
/// Cells and pieces may share faces, edges and vertices. The same four
/// volume moments of each piece drive the forward and transpose actions.
#[derive(Debug)]
pub struct TetraTransfer {
    conductor_cells: usize,
    field_cells: usize,
    pieces: Vec<PieceMoments>,
}

#[derive(Debug)]
struct PieceMoments {
    conductor: usize,
    field: usize,
    moments: [i128; 4],
}

impl TetraTransfer {
    /// Common denominator of the stored moments and both action outputs.
    pub const DENOMINATOR: i128 = 24;

    /// Register a supplied common refinement using exact signed determinants.
    ///
    /// Each piece must lie inside both named parents. The pieces assigned to
    /// each parent must fill it by volume. Every pair of cells within a mesh
    /// and every pair of pieces needs a separating facet of either member.
    /// Disjoint tetrahedra that require a different separating plane are
    /// outside this admission rule. Either vertex orientation is allowed.
    pub fn new(
        conductor: &[TickTetrahedron],
        field: &[TickTetrahedron],
        pieces: &[TetraOverlapPiece],
    ) -> Result<Self, TetraTransferError> {
        if conductor.is_empty()
            || field.is_empty()
            || conductor.len() > MAX_CELLS
            || field.len() > MAX_CELLS
            || pieces.len() > MAX_PIECES
        {
            return Err(TetraTransferError::Capacity);
        }
        let conductor_geometry = prepare_parents(conductor, TetraMesh::Conductor)?;
        let field_geometry = prepare_parents(field, TetraMesh::Field)?;
        let mut geometry: Vec<Geometry> = reserved(pieces.len())?;
        let mut moments = reserved(pieces.len())?;
        let mut conductor_volume6 = [0; MAX_CELLS];
        let mut field_volume6 = [0; MAX_CELLS];
        for (piece, &input) in pieces.iter().enumerate() {
            let child = Geometry::new(input.vertices)
                .ok_or(TetraTransferError::DegeneratePiece { piece })?;
            check_parent(
                &conductor_geometry,
                &child,
                piece,
                TetraMesh::Conductor,
                input.conductor,
            )?;
            check_parent(
                &field_geometry,
                &child,
                piece,
                TetraMesh::Field,
                input.field,
            )?;
            if let Some(first) = geometry.iter().position(|other| !other.separates(&child)) {
                return Err(TetraTransferError::UnseparatedPieces {
                    first,
                    second: piece,
                });
            }
            let volume6 = child.volume6();
            conductor_volume6[input.conductor] += volume6;
            field_volume6[input.field] += volume6;
            moments.push(PieceMoments {
                conductor: input.conductor,
                field: input.field,
                moments: child.moments24(),
            });
            geometry.push(child);
        }
        check_coverage(
            &conductor_geometry,
            &conductor_volume6,
            TetraMesh::Conductor,
        )?;
        check_coverage(&field_geometry, &field_volume6, TetraMesh::Field)?;
        Ok(Self {
            conductor_cells: conductor.len(),
            field_cells: field.len(),
            pieces: moments,
        })
    }

    /// Numerators of the integrals of 1, x, y and z over one physical overlap.
    ///
    /// Indices follow the original mesh inputs. Every in-range pair has a
    /// row, with zero moments when its overlap has zero volume. Integrals
    /// are expressed in tick coordinates with denominator 24.
    pub fn overlap_moment_numerators(&self, conductor: usize, field: usize) -> Option<[i128; 4]> {
        if conductor >= self.conductor_cells || field >= self.field_cells {
            return None;
        }
        let mut result = [0; 4];
        for piece in &self.pieces {
            if piece.conductor == conductor && piece.field == field {
                for (total, moment) in result.iter_mut().zip(piece.moments) {
                    *total += moment;
                }
            }
        }
        Some(result)
    }

    /// Integrate each signed affine field component on every conductor cell.
    ///
    /// The input follows field mesh order. The output follows conductor mesh
    /// order. Divide each numerator by 24 and the input coefficient scale.
    /// Multiply the result by the cube of the physical length per tick to
    /// integrate in physical volume.
    pub fn integrate_field(
        &self,
        field: &[AffineFieldCounts],
    ) -> Result<Vec<[i128; 3]>, TetraTransferError> {
        check_shape(field.len(), self.field_cells, TetraMesh::Field)?;
        let mut result =
            zeros(self.conductor_cells, [0; 3]).map_err(|_| TetraTransferError::Allocation)?;
        for piece in &self.pieces {
            for (total, coefficients) in result[piece.conductor].iter_mut().zip(field[piece.field])
            {
                *total += pair_component(piece.moments, coefficients);
            }
        }
        Ok(result)
    }

    /// Integrate constant signed currents against the affine field coordinates.
    ///
    /// The input follows conductor mesh order and uses Cartesian components.
    /// Each field cell receives an x, y, z row for the four affine terms.
    /// Decode with denominator 24, the current scale, and the same volume
    /// factor as the forward action. An exact work dot product can exceed
    /// i128, so preserve its fraction with sufficient width.
    pub fn weak_load(
        &self,
        current: &[[i32; 3]],
    ) -> Result<Vec<[[i128; 4]; 3]>, TetraTransferError> {
        check_shape(current.len(), self.conductor_cells, TetraMesh::Conductor)?;
        let mut result =
            zeros(self.field_cells, [[0; 4]; 3]).map_err(|_| TetraTransferError::Allocation)?;
        for piece in &self.pieces {
            for (total, component) in result[piece.field].iter_mut().zip(current[piece.conductor]) {
                for (value, increment) in total
                    .iter_mut()
                    .zip(scale_moments(piece.moments, component))
                {
                    *value += increment;
                }
            }
        }
        Ok(result)
    }
}

fn reserved<T>(length: usize) -> Result<Vec<T>, TetraTransferError> {
    let mut result = Vec::new();
    result
        .try_reserve_exact(length)
        .map_err(|_| TetraTransferError::Allocation)?;
    Ok(result)
}

fn check_shape(actual: usize, expected: usize, mesh: TetraMesh) -> Result<(), TetraTransferError> {
    if actual != expected {
        return Err(TetraTransferError::Shape {
            mesh,
            expected,
            actual,
        });
    }
    Ok(())
}

fn prepare_parents(
    input: &[TickTetrahedron],
    mesh: TetraMesh,
) -> Result<Vec<Geometry>, TetraTransferError> {
    let mut result: Vec<Geometry> = reserved(input.len())?;
    for (cell, &vertices) in input.iter().enumerate() {
        let tetrahedron =
            Geometry::new(vertices).ok_or(TetraTransferError::DegenerateParent { mesh, cell })?;
        if let Some(first) = result
            .iter()
            .position(|other| !other.separates(&tetrahedron))
        {
            return Err(TetraTransferError::UnseparatedParents {
                mesh,
                first,
                second: cell,
            });
        }
        result.push(tetrahedron);
    }
    Ok(result)
}

fn check_parent(
    parents: &[Geometry],
    child: &Geometry,
    piece: usize,
    mesh: TetraMesh,
    cell: usize,
) -> Result<(), TetraTransferError> {
    let parent = parents
        .get(cell)
        .ok_or(TetraTransferError::ParentIndex { piece, mesh, cell })?;
    if !parent.contains(child) {
        return Err(TetraTransferError::OutsideParent { piece, mesh, cell });
    }
    Ok(())
}

fn check_coverage(
    geometry: &[Geometry],
    sums: &[i64],
    mesh: TetraMesh,
) -> Result<(), TetraTransferError> {
    // Each positive determinant is below 2^51. At most 128 pieces contribute
    // to any parent, so these volume sums fit i64 before checking coverage.
    for (cell, (parent, &piece_volume6)) in geometry.iter().zip(sums).enumerate() {
        let parent_volume6 = parent.volume6();
        if parent_volume6 != piece_volume6 {
            return Err(TetraTransferError::Coverage {
                mesh,
                cell,
                parent_volume6,
                piece_volume6,
            });
        }
    }
    Ok(())
}

#[cfg(any(test, feature = "proof-capture"))]
pub(crate) use kernel::oriented_six_volume;
