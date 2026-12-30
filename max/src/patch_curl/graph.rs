use std::fmt;

use super::WhitneyChartEvidence;
use super::chain::{SeamCharts, SeamPairs, SeamSystem, WhitneyPatchChainError};
use super::geometry::WhitneyPatchChainGeometry;
use super::matrix;
use crate::replay::curl::{
    FrozenWorkCoordinates, FrozenWorkError, FrozenWorkGram, FrozenWorkReceipt, FrozenWorkSource,
    RationalValue, SquaredCurlBudget,
};
use crate::tetrahedral::MAX_CELLS;

#[allow(clippy::question_mark)] // Keep the branches explicit for extraction.
mod kernel;

use WhitneyPatchGraphError as Error;

/// Largest number of declared seams: every pair of 64 patches once.
const MAX_SEAMS: usize = MAX_CELLS * (MAX_CELLS - 1) / 2;

/// Geometry, tests and declared seams for Whitney curl verification on a patch graph.
///
/// Seam `j` joins patch `seams[j][0]` to patch `seams[j][1]`. The checker
/// computes its edges as those the two patches share, possibly none. The
/// rooted tree of [`WhitneyPatchTreeGeometry`] is the pair list
/// `(parent, child)` in increasing order.
///
/// [`WhitneyPatchTreeGeometry`]: crate::replay::whitney::WhitneyPatchTreeGeometry
#[derive(Clone, Copy, Debug)]
pub struct WhitneyPatchGraphGeometry<'a> {
    /// Meshes, refinement, dense target cell owners, patch count and tests.
    ///
    /// Admission applies the same geometric and ownership checks as a chain.
    pub patches: WhitneyPatchChainGeometry<'a>,
    /// Patch pairs `[left, right]` with `left < right < patch_count`.
    ///
    /// Pairs strictly increase in lexicographic order, so none repeats. This
    /// is a canonical form, not a soundness requirement. At most 2016 pairs,
    /// one per pair of 64 patches, are accepted.
    pub seams: &'a [[usize; 2]],
}

/// One immutable physical Whitney graph and its original signed-work declaration.
#[derive(Debug)]
pub struct WhitneyPatchGraphSource<'a> {
    geometry: WhitneyPatchGraphGeometry<'a>,
    frozen: FrozenWorkSource<'a>,
}

impl<'a> WhitneyPatchGraphSource<'a> {
    /// Bind the original basis coefficients and cross Gram to the geometry.
    /// Admission checks the seams, the geometry and all entries of that Gram.
    pub fn new(
        geometry: WhitneyPatchGraphGeometry<'a>,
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

/// A local adjoint on the entire graph, in full or checked chart coordinates.
#[derive(Clone, Copy, Debug)]
pub struct WhitneyPatchGraphAdjoint<'a> {
    /// One field slice per patch in increasing patch order. The slices need
    /// not agree on seams.
    pub field: &'a [&'a [RationalValue]],
    /// A single covector in the original signed-work row order.
    pub work_multipliers: &'a [RationalValue],
    /// One reaction per declared seam, in seam and global edge order.
    /// Seam `j` contributes positively to patch `seams[j][0]` and
    /// negatively to patch `seams[j][1]`.
    pub reactions: &'a [&'a [RationalValue]],
}

/// The registered local work and squared-curl forms of a checked Whitney graph.
///
/// Replay uses the witness checks of [`WhitneyPatchChainCurlSystem`] with the
/// declared seams. A patch trace is the sorted union of its incident seams,
/// within the patch's own edge frame. The primal checks trace agreement on
/// every seam. The adjoint checks balance and the strict comparison, not
/// traces. Each patch balances the sum of the reactions of seams where it is
/// the lower end, minus the sum of those where it is the higher end. Both sums
/// run in increasing seam order and meet in one subtraction, so a rooted
/// tree's pairs reproduce its child-then-parent order. Rooted pairs reproduce
/// the tree's seams, traces and verdicts, with seams renumbered in
/// lexicographic order.
///
/// [`WhitneyPatchChainCurlSystem`]: crate::replay::whitney::WhitneyPatchChainCurlSystem
#[derive(Debug)]
pub struct WhitneyPatchGraphCurlSystem<'a> {
    seams: SeamSystem<'a>,
}

/// Stationary charts for all patches, tied to the source graph and receipt.
#[derive(Debug)]
pub struct WhitneyPatchGraphCharts<'model, 'source> {
    charts: SeamCharts<'model, 'source>,
}

impl<'a> WhitneyPatchGraphCurlSystem<'a> {
    /// Check the seams, physical overlap, the full original signed Gram, and the occurrence scan.
    ///
    /// The patch count is bounded at 64 and the seam count at 2016 before any
    /// seam is read, and both precede the receipt check. For each selected
    /// target edge, every patch containing it except the least must have a
    /// declared seam from a smaller patch containing it. Equal seam traces
    /// then glue one global field.
    ///
    /// The scan is sufficient for connected occurrences, not necessary. With
    /// seams `[0, 2]` and `[1, 2]`, an edge on all three patches is connected
    /// through patch 2, yet patch 1 has no seam from patch 0 and is refused.
    /// Declaring `[0, 1]` as well repairs it.
    pub fn new(
        source: &'a WhitneyPatchGraphSource<'a>,
        receipt: FrozenWorkReceipt<'a>,
    ) -> Result<Self, WhitneyPatchGraphError> {
        let seams = source.geometry.seams;
        let patch_count = source.geometry.patches.patch_count.get();
        // Bound the declaration before any scan of its seams.
        if patch_count > MAX_CELLS {
            return Err(Error::Patches(WhitneyPatchChainError::PatchCount {
                actual: patch_count,
            }));
        }
        if seams.len() > MAX_SEAMS {
            return Err(Error::SeamCount {
                actual: seams.len(),
            });
        }
        let mut lefts = reserve(seams.len())?;
        let mut rights = reserve(seams.len())?;
        lefts.extend(seams.iter().map(|&[left, _]| left));
        rights.extend(seams.iter().map(|&[_, right]| right));
        if let Some(seam) = kernel::first_bad_seam(&lefts, &rights, patch_count) {
            let pair = seams[seam];
            return Err(if pair[0] < pair[1] && pair[1] < patch_count {
                Error::SeamOrder { seam, pair }
            } else {
                Error::SeamEndpoints { seam, pair }
            });
        }
        let seams = SeamSystem::new(
            &source.geometry.patches,
            &source.frozen,
            receipt,
            SeamPairs::Declared(seams),
            |occurs| kernel::earlier_neighbors(occurs, &lefts, &rights),
        )
        .map_err(Error::Patches)?;
        Ok(Self { seams })
    }

    /// Borrow the frozen receipt used by every replay path.
    pub const fn receipt(&self) -> FrozenWorkReceipt<'a> {
        self.seams.receipt()
    }

    /// Number of patches in the registered graph.
    pub fn patch_count(&self) -> usize {
        self.seams.patch_count()
    }

    /// Lower and higher patch of the indexed seam.
    pub fn seam_patches(&self, seam: usize) -> Option<[usize; 2]> {
        self.seams.seam_ends(seam)
    }

    /// Global target edge indices in the indexed patch's full field order.
    pub fn patch_edges(&self, patch: usize) -> Option<&[usize]> {
        self.seams.patch_edges(patch)
    }

    /// Global edge indices shared by the indexed seam's two patches, in reaction order.
    pub fn seam_edges(&self, seam: usize) -> Option<&[usize]> {
        self.seams.seam_edges(seam)
    }

    /// Sorted union of the indexed patch's incident seam edges.
    pub fn patch_trace_edges(&self, patch: usize) -> Option<&[usize]> {
        self.seams.patch_trace_edges(patch)
    }

    /// Certify one global work-feasible field from full local witnesses.
    pub fn check_primal(
        &self,
        budget: SquaredCurlBudget,
        field: &[&[RationalValue]],
    ) -> Result<(), WhitneyPatchGraphError> {
        witness_result(self.seams.check_primal(budget, field))
    }

    /// Certify strict budget exclusion from balanced full local adjoints.
    ///
    /// The adjoint fields need not agree on seams.
    pub fn check_adjoint(
        &self,
        budget: SquaredCurlBudget,
        witness: WhitneyPatchGraphAdjoint<'_>,
    ) -> Result<(), WhitneyPatchGraphError> {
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
    ) -> Result<WhitneyPatchGraphCharts<'_, 'a>, WhitneyPatchGraphError> {
        let charts = self.seams.check_charts(charts).map_err(Error::Patches)?;
        Ok(WhitneyPatchGraphCharts { charts })
    }
}

impl WhitneyPatchGraphCharts<'_, '_> {
    /// Width of the indexed patch's checked chart.
    pub fn width(&self, patch: usize) -> Option<usize> {
        self.charts.width(patch)
    }

    /// Certify the original work and closed budget using reduced fields.
    pub fn check_primal(
        &self,
        budget: SquaredCurlBudget,
        field: &[&[RationalValue]],
    ) -> Result<(), WhitneyPatchGraphError> {
        witness_result(self.charts.check_primal(budget, field))
    }

    /// Certify strict exclusion with reduced equilibrium and all seam reactions.
    ///
    /// The reduced fields need not agree on seams.
    pub fn check_adjoint(
        &self,
        budget: SquaredCurlBudget,
        witness: WhitneyPatchGraphAdjoint<'_>,
    ) -> Result<(), WhitneyPatchGraphError> {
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

/// Failure to register a Whitney graph or verify a witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhitneyPatchGraphError {
    /// More seams are declared than the cap of 2016.
    SeamCount {
        /// Supplied number of seams.
        actual: usize,
    },
    /// A seam's left patch is not below its right patch, or its right
    /// patch is not below the patch count.
    SeamEndpoints {
        /// The first such seam.
        seam: usize,
        /// Its declared patches.
        pair: [usize; 2],
    },
    /// A seam repeats or precedes the previous seam in lexicographic order.
    SeamOrder {
        /// The first such seam.
        seam: usize,
        /// Its declared patches.
        pair: [usize; 2],
    },
    /// Admission or replay failed outside the seam checks.
    ///
    /// A declaration above 64 patches reports `PatchCount` before its seams
    /// are read.
    ///
    /// Patch and seam indices follow the graph. `RunningIntersection`
    /// reports an edge with an occurrence, other than its least, that has no
    /// declared seam from a smaller patch containing the edge. The occurrence
    /// set may still be connected. `TraceMismatch` names a seam by
    /// its declared index.
    Patches(WhitneyPatchChainError),
}

impl fmt::Display for WhitneyPatchGraphError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SeamCount { actual } => {
                write!(
                    f,
                    "expected at most {MAX_SEAMS} declared seams, received {actual}"
                )
            }
            Self::SeamEndpoints {
                seam,
                pair: [left, right],
            } => write!(
                f,
                "seam {seam} joins patches {left} and {right}, which are not increasing below the patch count"
            ),
            Self::SeamOrder {
                seam,
                pair: [left, right],
            } => write!(
                f,
                "seam {seam} joins patches {left} and {right}, which do not follow the previous seam"
            ),
            Self::Patches(WhitneyPatchChainError::RunningIntersection { edge }) => write!(
                f,
                "a patch containing target edge {edge}, other than the least, has no declared seam from a smaller patch containing it"
            ),
            Self::Patches(WhitneyPatchChainError::Allocation) => {
                f.write_str("could not reserve Whitney graph replay storage")
            }
            Self::Patches(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for WhitneyPatchGraphError {
    // Display already renders the wrapped failure in graph terms. Forward its
    // cause so a source walk never repeats it in chain wording.
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Patches(error) => std::error::Error::source(error),
            _ => None,
        }
    }
}

fn reserve<T>(capacity: usize) -> Result<Vec<T>, Error> {
    matrix::reserve(capacity).map_err(|_| Error::Patches(WhitneyPatchChainError::Allocation))
}

#[cfg(test)]
mod tests {
    use super::kernel::earlier_neighbors;
    use crate::patch_curl::tree::tops_at_most_one;

    // Rooted parents give the pairs (parents[j], j + 1). Every parent array
    // and occurrence word on up to six patches must give the same verdict.
    #[test]
    fn earlier_neighbors_agree_with_the_top_count_on_rooted_parents() {
        let mut cases = 0;
        for patches in 1..=6 {
            let arrays: usize = (1..patches).product();
            for code in 0..arrays {
                let mut rest = code;
                let parents: Vec<usize> = (0..patches - 1)
                    .map(|seam| {
                        let parent = rest % (seam + 1);
                        rest /= seam + 1;
                        parent
                    })
                    .collect();
                let rights: Vec<usize> = (1..patches).collect();
                for word in 0..1_usize << patches {
                    let occurs: Vec<bool> = (0..patches).map(|p| word >> p & 1 == 1).collect();
                    assert_eq!(
                        earlier_neighbors(&occurs, &parents, &rights),
                        tops_at_most_one(&parents, &occurs),
                        "{parents:?} {occurs:?}"
                    );
                    cases += 1;
                }
            }
        }
        // Sum over n of (n - 1)! 2^n for n = 1, ..., 6.
        assert_eq!(cases, 2 + 4 + 16 + 96 + 768 + 7680);
    }
}
