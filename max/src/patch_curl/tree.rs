use std::fmt;

use super::WhitneyChartEvidence;
use super::chain::{SeamCharts, SeamPairs, SeamSystem, WhitneyPatchChainError};
use super::geometry::WhitneyPatchChainGeometry;
use crate::replay::curl::{
    FrozenWorkCoordinates, FrozenWorkError, FrozenWorkGram, FrozenWorkReceipt, FrozenWorkSource,
    RationalValue, SquaredCurlBudget,
};
use crate::tetrahedral::MAX_CELLS;

mod kernel;

use WhitneyPatchTreeError as Error;

/// Geometry, tests and parent links for Whitney curl verification on a rooted patch tree.
///
/// Patch 0 is the root. Seam `i - 1` joins patch `i` to its parent. Parents
/// `[0, 1, ..., n - 2]` give the chain of [`WhitneyPatchChainGeometry`].
#[derive(Clone, Copy, Debug)]
pub struct WhitneyPatchTreeGeometry<'a> {
    /// Meshes, refinement, dense target cell owners, patch count and tests.
    ///
    /// Admission applies the same geometric and ownership checks as a chain.
    pub patches: WhitneyPatchChainGeometry<'a>,
    /// Entry `i - 1` names the parent of patch `i`, one entry per nonroot patch.
    ///
    /// Each parent must be less than its child, which excludes cycles and forests.
    pub parents: &'a [usize],
}

/// One immutable physical Whitney tree and its original signed-work declaration.
#[derive(Debug)]
pub struct WhitneyPatchTreeSource<'a> {
    geometry: WhitneyPatchTreeGeometry<'a>,
    frozen: FrozenWorkSource<'a>,
}

impl<'a> WhitneyPatchTreeSource<'a> {
    /// Bind the original basis coefficients and cross Gram to the geometry.
    /// Admission checks the parents, the geometry and all entries of that Gram.
    pub fn new(
        geometry: WhitneyPatchTreeGeometry<'a>,
        gram: FrozenWorkGram<'a>,
        coefficients: FrozenWorkCoordinates<'a>,
    ) -> Result<Self, FrozenWorkError> {
        let frozen = FrozenWorkSource::new(geometry.patches.tests.len(), gram, coefficients)?;
        Ok(Self { geometry, frozen })
    }

    /// Borrow the original registration to check its signed moments.
    pub const fn frozen_work(&self) -> &FrozenWorkSource<'a> {
        &self.frozen
    }
}

/// A local adjoint on the entire tree, in full or checked chart coordinates.
#[derive(Clone, Copy, Debug)]
pub struct WhitneyPatchTreeAdjoint<'a> {
    /// One field slice per patch in increasing patch order. The slices need
    /// not agree on seams.
    pub field: &'a [&'a [RationalValue]],
    /// A single covector in the original signed-work row order.
    pub work_multipliers: &'a [RationalValue],
    /// One reaction per seam, in increasing seam and global edge order.
    /// Seam `i - 1` contributes positively to the parent of patch `i` and
    /// negatively to patch `i`.
    pub reactions: &'a [&'a [RationalValue]],
}

/// The registered local work and squared-curl forms of a checked Whitney tree.
///
/// Replay uses the witness checks of [`WhitneyPatchChainCurlSystem`] with tree
/// seams. A patch trace is the sorted union of its parent seam and all child
/// seams, within the patch's own edge frame. Each patch balances the sum of
/// its child seam reactions minus its parent seam reaction. Path parents
/// reproduce the chain's seams, traces and verdicts. Once the patch-count and
/// parent checks pass, they also reproduce its errors inside
/// [`WhitneyPatchTreeError::Patches`].
///
/// [`WhitneyPatchChainCurlSystem`]: crate::replay::whitney::WhitneyPatchChainCurlSystem
#[derive(Debug)]
pub struct WhitneyPatchTreeCurlSystem<'a> {
    seams: SeamSystem<'a>,
}

/// Stationary charts for all patches, tied to the source tree and receipt.
#[derive(Debug)]
pub struct WhitneyPatchTreeCharts<'model, 'source> {
    charts: SeamCharts<'model, 'source>,
}

impl<'a> WhitneyPatchTreeCurlSystem<'a> {
    /// Check the parents, physical overlap, the full original signed Gram, and running intersection.
    ///
    /// The patch count is bounded at 64 before the parents are read, and both
    /// precede the receipt check. The patches containing each selected target
    /// edge must induce a connected subtree. Equal seam traces then glue one
    /// global field. A seam may have zero width.
    pub fn new(
        source: &'a WhitneyPatchTreeSource<'a>,
        receipt: FrozenWorkReceipt<'a>,
    ) -> Result<Self, WhitneyPatchTreeError> {
        let parents = source.geometry.parents;
        let patch_count = source.geometry.patches.patch_count.get();
        // Bound the declaration before any scan of its parents.
        if patch_count > MAX_CELLS {
            return Err(Error::Patches(WhitneyPatchChainError::PatchCount {
                actual: patch_count,
            }));
        }
        let expected = patch_count - 1;
        if parents.len() != expected {
            return Err(Error::ParentShape {
                expected,
                actual: parents.len(),
            });
        }
        if let Some(patch) = kernel::first_late_parent(parents) {
            return Err(Error::ParentOrder {
                patch,
                parent: parents[patch - 1],
            });
        }
        let seams = SeamSystem::new(
            &source.geometry.patches,
            &source.frozen,
            receipt,
            SeamPairs::Parents(parents),
            |occurs| kernel::tops_at_most_one(parents, occurs),
        )
        .map_err(Error::Patches)?;
        Ok(Self { seams })
    }

    /// Borrow the frozen receipt used by every replay path.
    pub const fn receipt(&self) -> FrozenWorkReceipt<'a> {
        self.seams.receipt()
    }

    /// Number of patches in the registered tree.
    pub fn patch_count(&self) -> usize {
        self.seams.patch_count()
    }

    /// Parent of the indexed patch, or `None` for the root and absent patches.
    pub fn parent(&self, patch: usize) -> Option<usize> {
        self.seams
            .seam_ends(patch.checked_sub(1)?)
            .map(|[parent, _]| parent)
    }

    /// Global target edge indices in the indexed patch's full field order.
    pub fn patch_edges(&self, patch: usize) -> Option<&[usize]> {
        self.seams.patch_edges(patch)
    }

    /// Global edge indices shared by patch `seam + 1` and its parent, in reaction order.
    pub fn seam_edges(&self, seam: usize) -> Option<&[usize]> {
        self.seams.seam_edges(seam)
    }

    /// Sorted union of the indexed patch's parent seam and child seam edges.
    pub fn patch_trace_edges(&self, patch: usize) -> Option<&[usize]> {
        self.seams.patch_trace_edges(patch)
    }

    /// Certify one global work-feasible field from full local witnesses.
    pub fn check_primal(
        &self,
        budget: SquaredCurlBudget,
        field: &[&[RationalValue]],
    ) -> Result<(), WhitneyPatchTreeError> {
        witness_result(self.seams.check_primal(budget, field))
    }

    /// Certify strict budget exclusion from balanced full local adjoints.
    ///
    /// The adjoint fields need not agree on seams.
    pub fn check_adjoint(
        &self,
        budget: SquaredCurlBudget,
        witness: WhitneyPatchTreeAdjoint<'_>,
    ) -> Result<(), WhitneyPatchTreeError> {
        witness_result(self.seams.check_adjoint(
            budget,
            witness.field,
            witness.work_multipliers,
            witness.reactions,
        ))
    }

    /// Verify all stationary lifts against the full trace, signed work and curl forms.
    ///
    /// A chart's trace coordinates come from [`Self::patch_trace_edges`].
    pub fn check_charts(
        &self,
        charts: &[WhitneyChartEvidence<'_>],
    ) -> Result<WhitneyPatchTreeCharts<'_, 'a>, WhitneyPatchTreeError> {
        let charts = self.seams.check_charts(charts).map_err(Error::Patches)?;
        Ok(WhitneyPatchTreeCharts { charts })
    }
}

impl WhitneyPatchTreeCharts<'_, '_> {
    /// Width of the indexed patch's checked chart.
    pub fn width(&self, patch: usize) -> Option<usize> {
        self.charts.width(patch)
    }

    /// Certify the original work and closed budget using reduced fields.
    pub fn check_primal(
        &self,
        budget: SquaredCurlBudget,
        field: &[&[RationalValue]],
    ) -> Result<(), WhitneyPatchTreeError> {
        witness_result(self.charts.check_primal(budget, field))
    }

    /// Certify strict exclusion with reduced equilibrium and all seam reactions.
    ///
    /// The reduced fields need not agree on seams.
    pub fn check_adjoint(
        &self,
        budget: SquaredCurlBudget,
        witness: WhitneyPatchTreeAdjoint<'_>,
    ) -> Result<(), WhitneyPatchTreeError> {
        witness_result(self.charts.check_adjoint(
            budget,
            witness.field,
            witness.work_multipliers,
            witness.reactions,
        ))
    }
}

fn witness_result(result: Result<(), WhitneyPatchChainError>) -> Result<(), Error> {
    match result {
        Ok(()) => Ok(()),
        Err(error) => Err(Error::Patches(error)),
    }
}

/// Failure to register a Whitney tree or verify a witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhitneyPatchTreeError {
    /// The parent list does not have one entry per nonroot patch.
    ParentShape {
        /// Number of nonroot patches.
        expected: usize,
        /// Supplied number of parents.
        actual: usize,
    },
    /// A nonroot patch names itself or a later patch as its parent.
    ParentOrder {
        /// The first such patch.
        patch: usize,
        /// Its declared parent.
        parent: usize,
    },
    /// Admission or replay failed outside the parent checks.
    ///
    /// A declaration above 64 patches reports `PatchCount` before its parents
    /// are read.
    ///
    /// Patch and seam indices follow the tree. Seam `i - 1` joins patch `i`
    /// to its parent. `RunningIntersection` reports an edge whose patches do
    /// not induce a connected subtree.
    Patches(WhitneyPatchChainError),
}

impl fmt::Display for WhitneyPatchTreeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ParentShape { expected, actual } => {
                write!(f, "expected {expected} patch parents, received {actual}")
            }
            Self::ParentOrder { patch, parent } => {
                write!(
                    f,
                    "patch {patch} names parent {parent}, which does not precede it"
                )
            }
            Self::Patches(WhitneyPatchChainError::RunningIntersection { edge }) => write!(
                f,
                "the patches containing target edge {edge} do not induce a connected subtree"
            ),
            Self::Patches(WhitneyPatchChainError::Allocation) => {
                f.write_str("could not reserve Whitney tree replay storage")
            }
            Self::Patches(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for WhitneyPatchTreeError {
    // Display already renders the wrapped failure in tree terms. Forward its
    // cause so a source walk never repeats it in chain wording.
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Patches(error) => std::error::Error::source(error),
            _ => None,
        }
    }
}

// The graph scan's agreement test reads the extracted top count here.
#[cfg(test)]
pub(super) fn tops_at_most_one(parents: &[usize], occurs: &[bool]) -> bool {
    kernel::tops_at_most_one(parents, occurs)
}
