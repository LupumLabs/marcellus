use std::fmt;

use super::super::matrix::TableError;
use super::super::{WhitneyChartIdentity, WhitneyGeometryError, WhitneyPort};
use crate::tetrahedral::MAX_CELLS;

/// Input whose shape differs from the registered Whitney chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhitneyPatchChainVector {
    /// One local field per patch.
    Fields,
    /// Full field coordinates on the indexed patch.
    LocalField(usize),
    /// Reduced field coordinates on the indexed patch.
    ReducedField(usize),
    /// One reaction per seam.
    Reactions,
    /// Reaction coordinates on the indexed seam.
    Reaction(usize),
    /// Multipliers in the original signed-work row order.
    WorkMultipliers,
    /// One proposed chart per patch.
    Charts,
    /// Row-major lift on the indexed patch.
    ChartLift(usize),
}

/// Checked arithmetic phase of the Whitney chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhitneyPatchChainCheck {
    /// Build the full local matrices.
    Assembly,
    /// Prepare a stationary chart on the indexed patch.
    Chart(usize),
    /// Replay a primal field against the receipt and budget.
    Primal,
    /// Replay an adjoint and strict budget comparison.
    Adjoint,
}

impl WhitneyPatchChainCheck {
    pub(super) fn table(self, error: TableError) -> WhitneyPatchChainError {
        match error {
            TableError::Allocation => WhitneyPatchChainError::Allocation,
            TableError::Arithmetic => WhitneyPatchChainError::ArithmeticOutOfRange(self),
        }
    }
}

/// Failure to register a physical chain or verify a witness.
///
/// [`WhitneyPatchTreeError::Patches`] reports the same failures on a tree,
/// whose seam `j` joins patch `j + 1` to its declared parent.
/// [`WhitneyPatchGraphError::Patches`] reports them on a graph, whose seam
/// `j` is the `j`th declared pair.
///
/// [`WhitneyPatchTreeError::Patches`]: crate::replay::whitney::WhitneyPatchTreeError::Patches
/// [`WhitneyPatchGraphError::Patches`]: crate::replay::whitney::WhitneyPatchGraphError::Patches
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhitneyPatchChainError {
    /// The overlap or physical assembly failed.
    Geometry(WhitneyGeometryError),
    /// The declared patch count exceeds the cap of 64.
    PatchCount {
        /// Number of declared patches.
        actual: usize,
    },
    /// The owner list does not have one entry per target cell.
    OwnerShape {
        /// Number of target cells.
        expected: usize,
        /// Supplied number of owners.
        actual: usize,
    },
    /// A target cell names an undeclared owner.
    OwnerOutOfRange {
        /// Index in target cell order.
        cell: usize,
        /// Supplied owner ID.
        patch: usize,
    },
    /// A declared patch owns no target cells.
    EmptyPatch {
        /// Declared owner ID.
        patch: usize,
    },
    /// The patches containing an active edge fail the topology's occurrence check.
    ///
    /// A chain needs a contiguous interval of patches and a tree a connected
    /// subtree. A graph needs a declared seam from a smaller occurrence to
    /// every occurrence after the least. The graph check is sufficient for
    /// connectivity, not necessary, so it can refuse a connected occurrence set.
    RunningIntersection {
        /// Edge index in the global target frame.
        edge: usize,
    },
    /// The receipt belongs to a different source registration.
    ForeignReceipt,
    /// The original coefficient count differs from the source edge count.
    SourceFrameShape,
    /// The registered signed cross Gram differs from the physical one.
    SourceGramMismatch {
        /// Test row in receipt order.
        row: usize,
        /// Source edge column.
        edge: usize,
    },
    /// A vector or collection has the wrong length.
    Shape {
        /// Submitted input.
        vector: WhitneyPatchChainVector,
        /// Registered length.
        expected: usize,
        /// Supplied length.
        actual: usize,
    },
    /// A chart has more coordinates than its full field.
    ChartWidth {
        /// Patch whose chart is too wide.
        patch: usize,
        /// Number of active edge coordinates.
        local_width: usize,
        /// Number of submitted chart coordinates.
        actual: usize,
    },
    /// The selected trace or work row is absent.
    ChartPort {
        /// Patch whose chart selected the row.
        patch: usize,
        /// Index in selected coordinate order.
        slot: usize,
        /// Submitted row.
        port: WhitneyPort,
    },
    /// A stationary chart identity fails at an entry.
    ChartMismatch {
        /// Patch whose chart failed.
        patch: usize,
        /// Failed identity.
        identity: WhitneyChartIdentity,
        /// Row of the failing entry.
        row: usize,
        /// Column of the failing entry.
        column: usize,
    },
    /// Primal fields on the two patches of a seam disagree on a shared edge.
    ///
    /// Adjoint fields are not compared.
    TraceMismatch {
        /// Seam joining patch `seam + 1` to its predecessor or parent, or the
        /// declared pair `seam` of a graph.
        seam: usize,
        /// Global target edge index.
        edge: usize,
    },
    /// Summed signed work differs from the frozen receipt.
    WorkMismatch {
        /// Row in the original test order.
        row: usize,
    },
    /// Local adjoint equilibrium fails after all incident seam reactions.
    PatchEquilibrium {
        /// Patch whose balance failed.
        patch: usize,
        /// Column in full or reduced coordinate order.
        column: usize,
    },
    /// The work-feasible field exceeds the closed squared-curl budget.
    PrimalExceedsBudget,
    /// The adjoint comparison fails to exclude the closed budget.
    AdjointDoesNotExclude,
    /// Exact replay exceeded the checked rational range.
    ArithmeticOutOfRange(WhitneyPatchChainCheck),
    /// Bounded chain storage could not be reserved.
    Allocation,
}

impl fmt::Display for WhitneyPatchChainError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Geometry(error) => error.fmt(f),
            Self::PatchCount { actual } => {
                write!(f, "expected at most {MAX_CELLS} patches, received {actual}")
            }
            Self::OwnerShape { expected, actual } => {
                write!(
                    f,
                    "expected {expected} target cell owners, received {actual}"
                )
            }
            Self::OwnerOutOfRange { cell, patch } => {
                write!(f, "target cell {cell} names undeclared patch {patch}")
            }
            Self::EmptyPatch { patch } => write!(f, "patch {patch} owns no target cells"),
            Self::RunningIntersection { edge } => {
                write!(f, "target edge {edge} has a gap in its patch occurrences")
            }
            Self::ForeignReceipt => {
                f.write_str("receipt belongs to a different source registration")
            }
            Self::SourceFrameShape => {
                f.write_str("physical source edge and coefficient counts differ")
            }
            Self::SourceGramMismatch { row, edge } => {
                write!(
                    f,
                    "physical source Gram differs at test {row}, source edge {edge}"
                )
            }
            Self::Shape {
                vector,
                expected,
                actual,
            } => {
                write!(
                    f,
                    "expected {expected} {vector:?} entries, received {actual}"
                )
            }
            Self::ChartWidth {
                patch,
                local_width,
                actual,
            } => {
                write!(
                    f,
                    "patch {patch} chart width {actual} exceeds local width {local_width}"
                )
            }
            Self::ChartPort { patch, slot, port } => {
                write!(
                    f,
                    "patch {patch} chart selects absent port {port:?} at slot {slot}"
                )
            }
            Self::ChartMismatch {
                patch,
                identity,
                row,
                column,
            } => {
                write!(
                    f,
                    "patch {patch} {identity:?} check failed at ({row}, {column})"
                )
            }
            Self::TraceMismatch { seam, edge } => {
                write!(f, "seam {seam} trace differs at target edge {edge}")
            }
            Self::WorkMismatch { row } => write!(f, "work differs from the receipt at test {row}"),
            Self::PatchEquilibrium { patch, column } => {
                write!(f, "patch {patch} adjoint is unbalanced at column {column}")
            }
            Self::PrimalExceedsBudget => f.write_str("primal squared curl exceeds the budget"),
            Self::AdjointDoesNotExclude => {
                f.write_str("adjoint squared pairing does not strictly exceed the energy threshold")
            }
            Self::ArithmeticOutOfRange(check) => {
                write!(f, "{check:?} rational replay exceeds 128-bit range")
            }
            Self::Allocation => f.write_str("could not reserve Whitney chain replay storage"),
        }
    }
}

impl std::error::Error for WhitneyPatchChainError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Geometry(error) => Some(error),
            _ => None,
        }
    }
}
