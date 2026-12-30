use std::fmt;

use super::chart::{ChartFailure, verify_chart};
use super::geometry::{
    ChainGeometryAssembly, PatchGeometry, WhitneyPatchChainGeometry, assemble_chain,
};
use super::{Block, Patch, WhitneyChartEvidence, differing_gram_entry, matrix};
use crate::replay::curl::{
    FrozenWorkCoordinates, FrozenWorkError, FrozenWorkGram, FrozenWorkReceipt, FrozenWorkSource,
    RationalValue, SquaredCurlBudget,
};
use crate::tetrahedral::MAX_CELLS;

mod error;
mod incidence;
#[allow(clippy::question_mark)] // Keep the branches explicit for extraction.
mod kernel;
#[allow(clippy::question_mark)] // Keep the branches explicit for extraction.
mod verdict;
mod witness;

pub use error::{WhitneyPatchChainCheck, WhitneyPatchChainError, WhitneyPatchChainVector};
use error::{
    WhitneyPatchChainCheck as Check, WhitneyPatchChainError as Error,
    WhitneyPatchChainVector as Vector,
};
use incidence::Side;

/// One immutable physical Whitney chain and its original signed-work declaration.
#[derive(Debug)]
pub struct WhitneyPatchChainSource<'a> {
    geometry: WhitneyPatchChainGeometry<'a>,
    frozen: FrozenWorkSource<'a>,
}

impl<'a> WhitneyPatchChainSource<'a> {
    /// Bind the original basis coefficients and cross Gram to the geometry.
    /// Admission checks the geometry and all entries of that Gram.
    pub fn new(
        geometry: WhitneyPatchChainGeometry<'a>,
        gram: FrozenWorkGram<'a>,
        coefficients: FrozenWorkCoordinates<'a>,
    ) -> Result<Self, FrozenWorkError> {
        let frozen = FrozenWorkSource::new(geometry.tests.len(), gram, coefficients)?;
        Ok(Self { geometry, frozen })
    }

    /// Borrow the original registration to check its signed moments.
    pub const fn frozen_work(&self) -> &FrozenWorkSource<'a> {
        &self.frozen
    }
}

/// A local adjoint on the entire chain, in full or checked chart coordinates.
#[derive(Clone, Copy, Debug)]
pub struct WhitneyPatchChainAdjoint<'a> {
    /// One field slice per patch in increasing patch order. The slices need
    /// not agree on seams.
    pub field: &'a [&'a [RationalValue]],
    /// A single covector in the original signed-work row order.
    pub work_multipliers: &'a [RationalValue],
    /// One reaction per seam, in increasing seam and global edge order.
    /// Seam j contributes positively to patch j and negatively to patch j+1.
    pub reactions: &'a [&'a [RationalValue]],
}

/// The registered local work and squared-curl forms of a checked Whitney chain.
///
/// The primal checks trace agreement on every seam. The adjoint does not. In
/// the submitted field coordinates of each patch, with curl Gram `A`, work map
/// `W`, trace map `T`, adjoint `z`, one covector `y` indexed by work rows and
/// `r` the signed sum of the patch's incident reactions in its trace order, it
/// checks `A z = Wᵀ y + Tᵀ r`. It also checks that `(y b)^2` strictly exceeds
/// the budget times the summed local energy, for frozen work `b`.
/// `Balanced.excludes` in `Max.WhitneyPatchGraphSoundness` proves that, with
/// positive semidefinite local curl forms, these conditions exclude every
/// global field with work `b` and squared curl at most the budget.
#[derive(Debug)]
pub struct WhitneyPatchChainCurlSystem<'a> {
    seams: SeamSystem<'a>,
}

/// Stationary charts for all patches, tied to the source chain and receipt.
#[derive(Debug)]
pub struct WhitneyPatchChainCharts<'model, 'source> {
    charts: SeamCharts<'model, 'source>,
}

impl<'a> WhitneyPatchChainCurlSystem<'a> {
    /// Check physical overlap, the full original signed Gram, and running intersection.
    ///
    /// Every selected target edge must occur on a contiguous interval of patches.
    /// Adjacency then suffices to glue one global field. A seam may have zero width.
    pub fn new(
        source: &'a WhitneyPatchChainSource<'a>,
        receipt: FrozenWorkReceipt<'a>,
    ) -> Result<Self, WhitneyPatchChainError> {
        let seams = SeamSystem::new(
            &source.geometry,
            &source.frozen,
            receipt,
            SeamPairs::Path,
            kernel::support_is_interval,
        )?;
        Ok(Self { seams })
    }

    /// Borrow the frozen receipt used by every replay path.
    pub const fn receipt(&self) -> FrozenWorkReceipt<'a> {
        self.seams.receipt()
    }

    /// Number of patches in the registered chain.
    pub fn patch_count(&self) -> usize {
        self.seams.patch_count()
    }

    /// Global target edge indices in the indexed patch's full field order.
    pub fn patch_edges(&self, patch: usize) -> Option<&[usize]> {
        self.seams.patch_edges(patch)
    }

    /// Global edge indices on the indexed seam, in reaction order.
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
    ) -> Result<(), WhitneyPatchChainError> {
        self.seams.check_primal(budget, field)
    }

    /// Certify strict budget exclusion from balanced full local adjoints.
    pub fn check_adjoint(
        &self,
        budget: SquaredCurlBudget,
        witness: WhitneyPatchChainAdjoint<'_>,
    ) -> Result<(), WhitneyPatchChainError> {
        self.seams.check_adjoint(
            budget,
            witness.field,
            witness.work_multipliers,
            witness.reactions,
        )
    }

    /// Verify all stationary lifts against the full trace, signed work and curl forms.
    pub fn check_charts(
        &self,
        charts: &[WhitneyChartEvidence<'_>],
    ) -> Result<WhitneyPatchChainCharts<'_, 'a>, WhitneyPatchChainError> {
        let charts = self.seams.check_charts(charts)?;
        Ok(WhitneyPatchChainCharts { charts })
    }
}

impl WhitneyPatchChainCharts<'_, '_> {
    /// Width of the indexed patch's checked chart.
    pub fn width(&self, patch: usize) -> Option<usize> {
        self.charts.width(patch)
    }

    /// Certify the original work and closed budget using reduced fields.
    pub fn check_primal(
        &self,
        budget: SquaredCurlBudget,
        field: &[&[RationalValue]],
    ) -> Result<(), WhitneyPatchChainError> {
        self.charts.check_primal(budget, field)
    }

    /// Certify strict exclusion with reduced equilibrium and all seam reactions.
    ///
    /// The reduced fields need not agree on seams.
    pub fn check_adjoint(
        &self,
        budget: SquaredCurlBudget,
        witness: WhitneyPatchChainAdjoint<'_>,
    ) -> Result<(), WhitneyPatchChainError> {
        self.charts.check_adjoint(
            budget,
            witness.field,
            witness.work_multipliers,
            witness.reactions,
        )
    }
}

// Endpoints of every seam, lower patch first.
#[derive(Clone, Copy, Debug)]
pub(super) enum SeamPairs<'s> {
    // Seam j joins patch j to patch j + 1.
    Path,
    // Seam j joins parents[j] < j + 1 to patch j + 1.
    Parents(&'s [usize]),
    // Seam j joins pairs[j][0] < pairs[j][1], checked by the caller.
    Declared(&'s [[usize; 2]]),
}

impl SeamPairs<'_> {
    fn count(self, patches: usize) -> usize {
        match self {
            Self::Path | Self::Parents(_) => patches - 1,
            Self::Declared(pairs) => pairs.len(),
        }
    }

    fn ends(self, seam: usize) -> [usize; 2] {
        match self {
            Self::Path => [seam, seam + 1],
            Self::Parents(parents) => [parents[seam], seam + 1],
            Self::Declared(pairs) => pairs[seam],
        }
    }
}

// Patches joined by seams, shared by chains, rooted trees and seam graphs.
// Seam j joins a lower patch to a higher one. Its reaction acts positively
// on the lower patch and negatively on the higher. On a chain or tree the
// lower patch is the parent of patch j + 1.
pub(super) struct SeamSystem<'a> {
    receipt: FrozenWorkReceipt<'a>,
    topology: Topology,
}

struct Topology {
    patches: Vec<ChainPatch>,
    seams: Vec<Seam>,
    // Patch p is the lower end of lower_seams[lower_offsets[p]..lower_offsets[p + 1]]
    // and the higher end of higher_seams[higher_offsets[p]..higher_offsets[p + 1]].
    // Each slice is in increasing seam order. A tree's lower seams are its child
    // seams, and a nonroot patch has one higher seam, to its parent.
    lower_offsets: Vec<usize>,
    lower_seams: Vec<usize>,
    higher_offsets: Vec<usize>,
    higher_seams: Vec<usize>,
}

#[derive(Debug)]
struct ChainPatch {
    patch: Patch,
    // Sorted union of all incident seams.
    trace_edges: Vec<usize>,
}

#[derive(Debug)]
struct Seam {
    // Lower and higher patch.
    ends: [usize; 2],
    // Sorted edges shared by both patches.
    edges: Vec<usize>,
}

#[derive(Debug)]
pub(super) struct SeamCharts<'model, 'source> {
    system: &'model SeamSystem<'source>,
    reduced: Vec<Block>,
}

impl fmt::Debug for SeamSystem<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SeamSystem")
            .field("receipt", &self.receipt)
            .field("patches", &self.topology.patches)
            .field("seams", &self.topology.seams)
            .field("lower_offsets", &self.topology.lower_offsets)
            .field("lower_seams", &self.topology.lower_seams)
            .field("higher_offsets", &self.topology.higher_offsets)
            .field("higher_seams", &self.topology.higher_seams)
            .finish()
    }
}

impl<'a> SeamSystem<'a> {
    // The caller supplies admitted seam ends and the support test that makes
    // seam equality glue one global field.
    pub(super) fn new(
        geometry: &WhitneyPatchChainGeometry<'_>,
        frozen: &FrozenWorkSource<'a>,
        receipt: FrozenWorkReceipt<'a>,
        pairs: SeamPairs<'_>,
        connected: impl Fn(&[bool]) -> bool,
    ) -> Result<Self, Error> {
        if !receipt.belongs_to(frozen) {
            return Err(Error::ForeignReceipt);
        }
        let (source_columns, gram) = frozen.signed_gram();
        if source_columns != geometry.source.edges.len() {
            return Err(Error::SourceFrameShape);
        }
        let ChainGeometryAssembly {
            cross_gram,
            patches,
        } = assemble_chain(geometry)?;
        if let Some(entry) = differing_gram_entry(&cross_gram, gram) {
            return Err(Error::SourceGramMismatch {
                row: entry / source_columns,
                edge: entry % source_columns,
            });
        }
        check_supports(&patches, geometry.target.edges.len(), connected)?;
        let count = pairs.count(patches.len());
        let mut seams = reserve(count)?;
        for seam in 0..count {
            let ends = pairs.ends(seam);
            let left = &patches[ends[0]].edges;
            let right = &patches[ends[1]].edges;
            let mut edges = reserve(left.len().min(right.len()))?;
            edges.extend(
                left.iter()
                    .copied()
                    .filter(|e| right.binary_search(e).is_ok()),
            );
            seams.push(Seam { ends, edges });
        }
        let (lower_offsets, lower_seams) = incidence(&seams, patches.len(), Side::Lower)?;
        let (higher_offsets, higher_seams) = incidence(&seams, patches.len(), Side::Higher)?;
        let work_rows = receipt.moments().numerators.len();
        let mut checked = reserve(patches.len())?;
        for (id, patch) in patches.into_iter().enumerate() {
            let lower = &lower_seams[lower_offsets[id]..lower_offsets[id + 1]];
            let higher = &higher_seams[higher_offsets[id]..higher_offsets[id + 1]];
            // The union is a subset of the patch frame, so it obeys its bound.
            let mut trace_edges = reserve(patch.edges.len())?;
            trace_edges.extend(patch.edges.iter().copied().filter(|e| {
                lower
                    .iter()
                    .chain(higher)
                    .any(|&seam| seams[seam].edges.binary_search(e).is_ok())
            }));
            let patch = Patch::new(patch, work_rows, &trace_edges)
                .map_err(|error| Check::Assembly.table(error))?;
            checked.push(ChainPatch { patch, trace_edges });
        }
        Ok(Self {
            receipt,
            topology: Topology {
                patches: checked,
                seams,
                lower_offsets,
                lower_seams,
                higher_offsets,
                higher_seams,
            },
        })
    }

    pub(super) const fn receipt(&self) -> FrozenWorkReceipt<'a> {
        self.receipt
    }

    pub(super) fn patch_count(&self) -> usize {
        self.topology.patches.len()
    }

    pub(super) fn patch_edges(&self, patch: usize) -> Option<&[usize]> {
        self.topology
            .patches
            .get(patch)
            .map(|p| p.patch.edges.as_slice())
    }

    pub(super) fn seam_edges(&self, seam: usize) -> Option<&[usize]> {
        self.topology.seams.get(seam).map(|s| s.edges.as_slice())
    }

    pub(super) fn seam_ends(&self, seam: usize) -> Option<[usize; 2]> {
        self.topology.seams.get(seam).map(|s| s.ends)
    }

    pub(super) fn patch_trace_edges(&self, patch: usize) -> Option<&[usize]> {
        self.topology
            .patches
            .get(patch)
            .map(|p| p.trace_edges.as_slice())
    }

    pub(super) fn check_primal(
        &self,
        budget: SquaredCurlBudget,
        field: &[&[RationalValue]],
    ) -> Result<(), Error> {
        witness::primal(
            &mut witness::Heap,
            &self.topology,
            &[],
            self.receipt.moments(),
            budget,
            field,
        )
    }

    pub(super) fn check_adjoint(
        &self,
        budget: SquaredCurlBudget,
        field: &[&[RationalValue]],
        work_multipliers: &[RationalValue],
        reactions: &[&[RationalValue]],
    ) -> Result<(), Error> {
        witness::adjoint(
            &mut witness::Heap,
            &self.topology,
            &[],
            self.receipt.moments(),
            budget,
            field,
            work_multipliers,
            reactions,
        )
    }

    pub(super) fn check_charts(
        &self,
        charts: &[WhitneyChartEvidence<'_>],
    ) -> Result<SeamCharts<'_, 'a>, Error> {
        check_shape(charts.len(), self.patch_count(), Vector::Charts)?;
        let mut reduced = reserve(self.patch_count())?;
        for (p, (patch, &evidence)) in self.topology.patches.iter().zip(charts).enumerate() {
            reduced.push(
                verify_chart(&patch.patch.block, &patch.trace_edges, evidence)
                    .map_err(|error| chart_error(p, error))?,
            );
        }
        Ok(SeamCharts {
            system: self,
            reduced,
        })
    }
}

// Patch p lists the seams whose end `side` is p, in increasing seam order.
// The offsets have one more entry than the patch count.
fn incidence(
    seams: &[Seam],
    patches: usize,
    side: Side,
) -> Result<(Vec<usize>, Vec<usize>), Error> {
    let offsets = reserve(patches + 1)?;
    let incident = reserve(seams.len())?;
    Ok(incidence::populate(seams, patches, side, offsets, incident))
}

impl SeamCharts<'_, '_> {
    pub(super) fn width(&self, patch: usize) -> Option<usize> {
        self.reduced.get(patch).map(Block::columns)
    }

    pub(super) fn check_primal(
        &self,
        budget: SquaredCurlBudget,
        field: &[&[RationalValue]],
    ) -> Result<(), Error> {
        witness::primal(
            &mut witness::Heap,
            &self.system.topology,
            &self.reduced,
            self.system.receipt.moments(),
            budget,
            field,
        )
    }

    pub(super) fn check_adjoint(
        &self,
        budget: SquaredCurlBudget,
        field: &[&[RationalValue]],
        work_multipliers: &[RationalValue],
        reactions: &[&[RationalValue]],
    ) -> Result<(), Error> {
        witness::adjoint(
            &mut witness::Heap,
            &self.system.topology,
            &self.reduced,
            self.system.receipt.moments(),
            budget,
            field,
            work_multipliers,
            reactions,
        )
    }
}

// Patch occurrences of each target edge, in patch order, must pass the
// topology's connectivity test.
fn check_supports(
    patches: &[PatchGeometry],
    edges: usize,
    connected: impl Fn(&[bool]) -> bool,
) -> Result<(), Error> {
    let mut occurs = [false; MAX_CELLS];
    let occurs = &mut occurs[..patches.len()];
    for edge in 0..edges {
        for (slot, patch) in occurs.iter_mut().zip(patches) {
            *slot = patch.edges.binary_search(&edge).is_ok();
        }
        if !connected(occurs) {
            return Err(Error::RunningIntersection { edge });
        }
    }
    Ok(())
}

fn check_shape(actual: usize, expected: usize, vector: Vector) -> Result<(), Error> {
    if actual != expected {
        return Err(Error::Shape {
            vector,
            expected,
            actual,
        });
    }
    Ok(())
}

fn reserve<T>(capacity: usize) -> Result<Vec<T>, Error> {
    matrix::reserve(capacity).map_err(|error| Check::Assembly.table(error))
}

fn chart_error(patch: usize, error: ChartFailure) -> Error {
    match error {
        ChartFailure::Table(error) => Check::Chart(patch).table(error),
        ChartFailure::Width {
            local_width,
            actual,
        } => Error::ChartWidth {
            patch,
            local_width,
            actual,
        },
        ChartFailure::LiftLength { expected, actual } => Error::Shape {
            vector: Vector::ChartLift(patch),
            expected,
            actual,
        },
        ChartFailure::Port { slot, port } => Error::ChartPort { patch, slot, port },
        ChartFailure::Identity {
            identity,
            row,
            column,
        } => Error::ChartMismatch {
            patch,
            identity,
            row,
            column,
        },
    }
}
