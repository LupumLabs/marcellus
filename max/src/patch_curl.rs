//! Whitney interface checks on adjacent patches, chains, trees and seam graphs.
use std::fmt;

use crate::ellipsoid_curl::Rational;
use crate::replay::curl::{
    FrozenWorkCoordinates, FrozenWorkError, FrozenWorkGram, FrozenWorkReceipt, FrozenWorkSource,
    RationalValue, SquaredCurlBudget,
};

mod chain;
mod chart;
mod geometry;
mod graph;
mod matrix;
mod tree;

use geometry::{GeometryAssembly, PatchGeometry};
use matrix::{Matrix, TableError, dot};

pub use chain::{
    WhitneyPatchChainAdjoint, WhitneyPatchChainCheck, WhitneyPatchChainCurlSystem,
    WhitneyPatchChainError, WhitneyPatchChainSource, WhitneyPatchChainVector,
};
pub use chart::{WhitneyChartEvidence, WhitneyChartIdentity, WhitneyPort};
pub use geometry::{
    WhitneyEdge, WhitneyGeometryError, WhitneyMesh, WhitneyPatchChainGeometry,
    WhitneyPatchGeometry, WhitneyTickLength,
};
pub use graph::{
    WhitneyPatchGraphAdjoint, WhitneyPatchGraphCurlSystem, WhitneyPatchGraphError,
    WhitneyPatchGraphGeometry, WhitneyPatchGraphSource,
};
pub use tree::{
    WhitneyPatchTreeAdjoint, WhitneyPatchTreeCurlSystem, WhitneyPatchTreeError,
    WhitneyPatchTreeGeometry, WhitneyPatchTreeSource,
};

const MAX_DIMENSION: usize = 64;
type Coefficients = [Rational; MAX_DIMENSION];

/// Owner of a target tetrahedron or side of the shared edge interface.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PatchSide {
    /// First patch, with positive interface reaction.
    Left,
    /// Second patch, with negative interface reaction.
    Right,
}

impl PatchSide {
    const BOTH: [Self; 2] = [Self::Left, Self::Right];

    const fn index(self) -> usize {
        match self {
            Self::Left => 0,
            Self::Right => 1,
        }
    }
}

/// Coefficients in the two registered local field or chart orders.
#[derive(Clone, Copy, Debug)]
pub struct WhitneyPatchCoordinates<'a> {
    /// First patch coefficients.
    pub left: &'a [RationalValue],
    /// Second patch coefficients.
    pub right: &'a [RationalValue],
}

/// A local adjoint with one covector for the original signed work rows.
#[derive(Clone, Copy, Debug)]
pub struct WhitneyPatchAdjoint<'a> {
    /// Adjoint coefficients in local field or chart order. The two fields
    /// need not agree on shared edges.
    pub field: WhitneyPatchCoordinates<'a>,
    /// Work multipliers in the original test order.
    pub work_multipliers: &'a [RationalValue],
    /// Reaction in shared edge order. The right patch uses its negative.
    pub left_reaction: &'a [RationalValue],
}

/// Input vector whose length differs from the registered model.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhitneyPatchVector {
    /// Global trial or adjoint field.
    GlobalField,
    /// Local trial or adjoint field.
    LocalField(PatchSide),
    /// Reduced trial or adjoint field.
    ReducedField(PatchSide),
    /// Work covector.
    WorkMultipliers,
    /// Signed edge reaction.
    Reaction,
    /// Row-major stationary lift.
    ChartLift(PatchSide),
}

/// Checked calculation that exceeded the replay arithmetic range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhitneyPatchCheck {
    /// Assemble local and global curl matrices.
    Assembly,
    /// Prepare a stationary section on one patch.
    Chart(PatchSide),
    /// Check a proposed primal field.
    Primal,
    /// Check a proposed adjoint and lower bound.
    Adjoint,
}

/// Refusal to register a Whitney problem or certify a submitted witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhitneyPatchError {
    /// The overlap, edge frame or physical assembly failed.
    Geometry(WhitneyGeometryError),
    /// The receipt belongs to a different source registration.
    ForeignReceipt,
    /// The physical source edge count differs from the original coefficient count.
    SourceFrameShape,
    /// The physically assembled source Gram differs from the registered Gram.
    SourceGramMismatch {
        /// Original test row.
        row: usize,
        /// Original source edge column.
        edge: usize,
    },
    /// A witness has the wrong number of entries.
    Shape {
        /// Submitted vector.
        vector: WhitneyPatchVector,
        /// Registered length.
        expected: usize,
        /// Submitted length.
        actual: usize,
    },
    /// A stationarity chart has more coordinates than the local field.
    ChartWidth {
        /// Patch whose chart is too wide.
        patch: PatchSide,
        /// Number of local field coefficients.
        local_width: usize,
        /// Submitted number of chart coordinates.
        actual: usize,
    },
    /// A selected chart coordinate is absent in this model.
    ChartPort {
        /// Patch whose chart declared the coordinate.
        patch: PatchSide,
        /// Position in the selected list.
        slot: usize,
        /// Selected trace or work row.
        port: WhitneyPort,
    },
    /// A stationary chart identity failed for its first mismatching entry.
    ChartMismatch {
        /// Patch whose chart failed.
        patch: PatchSide,
        /// Identity whose replay failed.
        identity: WhitneyChartIdentity,
        /// Matrix row.
        row: usize,
        /// Matrix column.
        column: usize,
    },
    /// The two submitted primal fields disagree on a shared target edge.
    ///
    /// Adjoint fields are not compared.
    TraceMismatch {
        /// Edge index in the global target frame.
        edge: usize,
    },
    /// The summed work differs from the original signed source work.
    WorkMismatch {
        /// Original test row.
        row: usize,
    },
    /// A global adjoint fails equilibrium.
    GlobalEquilibrium {
        /// Global target edge index.
        edge: usize,
    },
    /// A patch adjoint fails equilibrium, including its signed reaction.
    PatchEquilibrium {
        /// Patch whose equilibrium failed.
        patch: PatchSide,
        /// Column in local field or chart order.
        column: usize,
    },
    /// A work-feasible field exceeds the requested squared curl budget.
    PrimalExceedsBudget,
    /// The squared pairing does not strictly exceed the budget times the adjoint energy.
    AdjointDoesNotExclude,
    /// Exact rational replay exceeded its checked 128-bit range.
    ArithmeticOutOfRange(WhitneyPatchCheck),
    /// Bounded model or chart storage could not be reserved.
    Allocation,
}

impl fmt::Display for WhitneyPatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Geometry(error) => error.fmt(f),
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
                    "{patch:?} chart width {actual} exceeds local width {local_width}"
                )
            }
            Self::ChartPort { patch, slot, port } => {
                write!(
                    f,
                    "{patch:?} chart selects absent port {port:?} at slot {slot}"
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
                    "{patch:?} {identity:?} check failed at ({row}, {column})"
                )
            }
            Self::TraceMismatch { edge } => write!(f, "trace differs at target edge {edge}"),
            Self::WorkMismatch { row } => write!(f, "work differs from the receipt at test {row}"),
            Self::GlobalEquilibrium { edge } => {
                write!(f, "adjoint is unbalanced at target edge {edge}")
            }
            Self::PatchEquilibrium { patch, column } => {
                write!(f, "{patch:?} adjoint is unbalanced at column {column}")
            }
            Self::PrimalExceedsBudget => f.write_str("primal squared curl exceeds the budget"),
            Self::AdjointDoesNotExclude => {
                f.write_str("adjoint squared pairing does not strictly exceed the energy threshold")
            }
            Self::ArithmeticOutOfRange(check) => {
                write!(f, "{check:?} rational replay exceeds 128-bit range")
            }
            Self::Allocation => f.write_str("could not reserve Whitney patch replay storage"),
        }
    }
}

impl std::error::Error for WhitneyPatchError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Geometry(error) => Some(error),
            _ => None,
        }
    }
}

/// An original signed-work source declared together with its physical test frame.
///
/// Borrowing the frozen source for a receipt fixes the meshes, oriented edge order,
/// test coefficients and physical scale for the receipt's lifetime.
#[derive(Debug)]
pub struct WhitneyPatchSource<'a> {
    geometry: WhitneyPatchGeometry<'a>,
    frozen: FrozenWorkSource<'a>,
}

impl<'a> WhitneyPatchSource<'a> {
    /// Bind an original coefficient vector and signed Gram to a physical declaration.
    /// Geometry and the Gram entries are checked when the curl system is admitted.
    pub fn new(
        geometry: WhitneyPatchGeometry<'a>,
        gram: FrozenWorkGram<'a>,
        coefficients: FrozenWorkCoordinates<'a>,
    ) -> Result<Self, FrozenWorkError> {
        let frozen = FrozenWorkSource::new(geometry.tests.len(), gram, coefficients)?;
        Ok(Self { geometry, frozen })
    }

    /// Borrow the original registration to check or evaluate signed moments.
    pub const fn frozen_work(&self) -> &FrozenWorkSource<'a> {
        &self.frozen
    }
}

/// One physical Whitney work and curl problem on a checked common refinement.
///
/// Registration binds the original receipt by identity and compares its entire
/// signed cross Gram with the assembled geometry. All replay paths use that
/// receipt and the same disjoint target cell ownership.
#[derive(Debug)]
pub struct WhitneyPatchCurlSystem<'a> {
    receipt: FrozenWorkReceipt<'a>,
    global: Block,
    patches: [Patch; 2],
    shared: Vec<usize>,
}

#[derive(Debug)]
struct Patch {
    edges: Vec<usize>,
    block: Block,
}

#[derive(Debug)]
struct Block {
    work: Matrix,
    trace: Matrix,
    curl_gram: Matrix,
}

impl<'a> WhitneyPatchCurlSystem<'a> {
    /// Check overlap, orientation, the physical metrics, and the original signed work frame.
    pub fn new(
        source: &'a WhitneyPatchSource<'a>,
        receipt: FrozenWorkReceipt<'a>,
    ) -> Result<Self, WhitneyPatchError> {
        if !receipt.belongs_to(&source.frozen) {
            return Err(WhitneyPatchError::ForeignReceipt);
        }
        let geometry = &source.geometry;
        let (source_columns, gram) = source.frozen.signed_gram();
        let work_rows = receipt.moments().numerators.len();
        if source_columns != geometry.source.edges.len() {
            return Err(WhitneyPatchError::SourceFrameShape);
        }
        let GeometryAssembly {
            cross_gram,
            patches: [left, right],
        } = geometry::assemble(geometry).map_err(WhitneyPatchError::Geometry)?;
        if let Some(entry) = differing_gram_entry(&cross_gram, gram) {
            return Err(WhitneyPatchError::SourceGramMismatch {
                row: entry / source_columns,
                edge: entry % source_columns,
            });
        }

        let check = WhitneyPatchCheck::Assembly;
        let mut shared =
            matrix::reserve(left.edges.len().min(right.edges.len())).map_err(|e| check.table(e))?;
        shared.extend(
            left.edges
                .iter()
                .copied()
                .filter(|edge| right.edges.binary_search(edge).is_ok()),
        );
        let patches = [
            Patch::new(left, work_rows, &shared).map_err(|e| check.table(e))?,
            Patch::new(right, work_rows, &shared).map_err(|e| check.table(e))?,
        ];
        let global = Block::global(&patches, geometry.target.edges.len(), work_rows)
            .map_err(|e| check.table(e))?;
        Ok(Self {
            receipt,
            global,
            patches,
            shared,
        })
    }

    /// Borrow the original signed-work receipt used by every replay path.
    pub const fn receipt(&self) -> FrozenWorkReceipt<'a> {
        self.receipt
    }

    /// Map local field coordinates to the registered global target edge order.
    pub fn patch_edges(&self, patch: PatchSide) -> &[usize] {
        &self.patches[patch.index()].edges
    }

    /// Global target edge indices used by both patches, in reaction order.
    pub fn shared_edges(&self) -> &[usize] {
        &self.shared
    }

    /// Certify original work and a closed curl budget for one global field.
    pub fn check_global_primal(
        &self,
        budget: SquaredCurlBudget,
        field: &[RationalValue],
    ) -> Result<(), WhitneyPatchError> {
        let block = &self.global;
        let v = decode(field, block.columns(), WhitneyPatchVector::GlobalField)?;
        self.primal(budget, &[Trial::new(block, &v)])
    }

    /// Certify a strict lower bound using a global adjoint field and work covector.
    pub fn check_global_adjoint(
        &self,
        budget: SquaredCurlBudget,
        field: &[RationalValue],
        work_multipliers: &[RationalValue],
    ) -> Result<(), WhitneyPatchError> {
        let block = &self.global;
        let v = decode(field, block.columns(), WhitneyPatchVector::GlobalField)?;
        let y = self.work_multipliers(work_multipliers)?;
        let y = &y[..block.work.rows];
        let trial = Trial::new(block, &v);
        trial.equilibrium(y, &[], None)?;
        self.lower_bound(budget, &[trial], y)
    }

    /// Certify shared trace, original work and a closed curl budget for local fields.
    pub fn check_patch_primal(
        &self,
        budget: SquaredCurlBudget,
        field: WhitneyPatchCoordinates<'_>,
    ) -> Result<(), WhitneyPatchError> {
        self.patch_primal(
            budget,
            self.local_blocks(),
            field,
            WhitneyPatchVector::LocalField,
        )
    }

    /// Certify strict exclusion through local equilibrium and opposite shared reactions.
    ///
    /// The two fields need not agree on shared edges, as for
    /// [`WhitneyPatchChainCurlSystem`].
    ///
    /// [`WhitneyPatchChainCurlSystem`]: crate::replay::whitney::WhitneyPatchChainCurlSystem
    pub fn check_patch_adjoint(
        &self,
        budget: SquaredCurlBudget,
        witness: WhitneyPatchAdjoint<'_>,
    ) -> Result<(), WhitneyPatchError> {
        self.patch_adjoint(
            budget,
            self.local_blocks(),
            witness,
            WhitneyPatchVector::LocalField,
        )
    }

    fn local_blocks(&self) -> [&Block; 2] {
        [&self.patches[0].block, &self.patches[1].block]
    }

    fn work_multipliers(&self, y: &[RationalValue]) -> Result<Coefficients, WhitneyPatchError> {
        decode(
            y,
            self.global.work.rows,
            WhitneyPatchVector::WorkMultipliers,
        )
    }

    fn patch_primal(
        &self,
        budget: SquaredCurlBudget,
        blocks: [&Block; 2],
        field: WhitneyPatchCoordinates<'_>,
        label: fn(PatchSide) -> WhitneyPatchVector,
    ) -> Result<(), WhitneyPatchError> {
        let [left, right] = decode_pair(blocks, field, label)?;
        let trials = [Trial::new(blocks[0], &left), Trial::new(blocks[1], &right)];
        self.check_trace(&trials, WhitneyPatchCheck::Primal)?;
        self.primal(budget, &trials)
    }

    fn patch_adjoint(
        &self,
        budget: SquaredCurlBudget,
        blocks: [&Block; 2],
        witness: WhitneyPatchAdjoint<'_>,
        label: fn(PatchSide) -> WhitneyPatchVector,
    ) -> Result<(), WhitneyPatchError> {
        let [left, right] = decode_pair(blocks, witness.field, label)?;
        let y = self.work_multipliers(witness.work_multipliers)?;
        let y = &y[..self.global.work.rows];
        let reaction = decode(
            witness.left_reaction,
            self.shared.len(),
            WhitneyPatchVector::Reaction,
        )?;
        let reaction = &reaction[..self.shared.len()];
        let trials = [Trial::new(blocks[0], &left), Trial::new(blocks[1], &right)];
        for (trial, patch) in trials.iter().zip(PatchSide::BOTH) {
            trial.equilibrium(y, reaction, Some(patch))?;
        }
        self.lower_bound(budget, &trials, y)
    }

    fn check_trace(
        &self,
        trials: &[Trial<'_>; 2],
        check: WhitneyPatchCheck,
    ) -> Result<(), WhitneyPatchError> {
        for (row, &edge) in self.shared.iter().enumerate() {
            if !trials[0]
                .trace(row, check)?
                .same(trials[1].trace(row, check)?)
            {
                return Err(WhitneyPatchError::TraceMismatch { edge });
            }
        }
        Ok(())
    }

    fn primal(
        &self,
        budget: SquaredCurlBudget,
        trials: &[Trial<'_>],
    ) -> Result<(), WhitneyPatchError> {
        let check = WhitneyPatchCheck::Primal;
        let moments = self.receipt.moments();
        for (row, &numerator) in moments.numerators.iter().enumerate() {
            let mut work = Rational::ZERO;
            for trial in trials {
                work = check.exact(work.add(trial.work(row, check)?))?;
            }
            if !work.same(Rational::from_word(
                numerator,
                u64::from(moments.denominator.get()),
            )) {
                return Err(WhitneyPatchError::WorkMismatch { row });
            }
        }
        if !check.exact(total_energy(trials, check)?.at_most(budget_word(budget)))? {
            return Err(WhitneyPatchError::PrimalExceedsBudget);
        }
        Ok(())
    }

    fn lower_bound(
        &self,
        budget: SquaredCurlBudget,
        trials: &[Trial<'_>],
        y: &[Rational],
    ) -> Result<(), WhitneyPatchError> {
        let check = WhitneyPatchCheck::Adjoint;
        let energy = total_energy(trials, check)?;
        let moments = self.receipt.moments();
        let denominator = u64::from(moments.denominator.get());
        let pairing = check.exact(dot(
            y.iter().copied(),
            moments
                .numerators
                .iter()
                .map(|&n| Rational::from_word(n, denominator)),
        ))?;
        let threshold = check.exact(budget_word(budget).mul(energy))?;
        if !check.exact(pairing.strict_point(threshold))? {
            return Err(WhitneyPatchError::AdjointDoesNotExclude);
        }
        Ok(())
    }
}

impl Patch {
    fn new(data: PatchGeometry, work_rows: usize, shared: &[usize]) -> Result<Self, TableError> {
        let n = data.edges.len();
        let work = Matrix::from_entries(work_rows, n, data.work);
        let mut trace = Matrix::zero(shared.len(), n)?;
        for (row, edge) in shared.iter().enumerate() {
            let col = data
                .edges
                .binary_search(edge)
                .expect("trace edge is present on the patch");
            trace.set(row, col, Rational::ONE);
        }
        let curl = Matrix::from_entries(data.weights.len(), n, data.curl);
        let curl_gram = curl.weighted_gram(&data.weights)?;
        Ok(Self {
            edges: data.edges,
            block: Block {
                work,
                trace,
                curl_gram,
            },
        })
    }
}

impl Block {
    fn columns(&self) -> usize {
        self.curl_gram.columns
    }

    fn global(patches: &[Patch; 2], columns: usize, rows: usize) -> Result<Self, TableError> {
        let mut work = Matrix::zero(rows, columns)?;
        let trace = Matrix::zero(0, columns)?;
        let mut curl_gram = Matrix::zero(columns, columns)?;
        for patch in patches {
            for (local, &edge) in patch.edges.iter().enumerate() {
                for row in 0..rows {
                    work.add_to(row, edge, patch.block.work.at(row, local))?;
                }
                for (local_b, &edge_b) in patch.edges.iter().enumerate() {
                    curl_gram.add_to(edge, edge_b, patch.block.curl_gram.at(local, local_b))?;
                }
            }
        }
        Ok(Self {
            work,
            trace,
            curl_gram,
        })
    }
}

struct Trial<'a> {
    block: &'a Block,
    field: &'a [Rational],
}

impl<'a> Trial<'a> {
    fn new(block: &'a Block, field: &'a Coefficients) -> Self {
        Self {
            block,
            field: &field[..block.columns()],
        }
    }

    fn trace(&self, row: usize, check: WhitneyPatchCheck) -> Result<Rational, WhitneyPatchError> {
        check.exact(dot(
            self.block.trace.row(row).iter().copied(),
            self.field.iter().copied(),
        ))
    }

    fn work(&self, row: usize, check: WhitneyPatchCheck) -> Result<Rational, WhitneyPatchError> {
        check.exact(dot(
            self.block.work.row(row).iter().copied(),
            self.field.iter().copied(),
        ))
    }

    fn equilibrium(
        &self,
        y: &[Rational],
        reaction: &[Rational],
        patch: Option<PatchSide>,
    ) -> Result<(), WhitneyPatchError> {
        let check = WhitneyPatchCheck::Adjoint;
        for col in 0..self.field.len() {
            let energy = check.exact(dot(
                self.block.curl_gram.row(col).iter().copied(),
                self.field.iter().copied(),
            ))?;
            let work = check.exact(dot(self.block.work.column(col), y.iter().copied()))?;
            let reaction =
                check.exact(dot(self.block.trace.column(col), reaction.iter().copied()))?;
            let force = if patch == Some(PatchSide::Right) {
                check.exact(work.sub(reaction))?
            } else {
                check.exact(work.add(reaction))?
            };
            if !energy.same(force) {
                return Err(match patch {
                    Some(patch) => WhitneyPatchError::PatchEquilibrium { patch, column: col },
                    None => WhitneyPatchError::GlobalEquilibrium { edge: col },
                });
            }
        }
        Ok(())
    }
}

fn total_energy(
    trials: &[Trial<'_>],
    check: WhitneyPatchCheck,
) -> Result<Rational, WhitneyPatchError> {
    let mut total = Rational::ZERO;
    for trial in trials {
        for (row, &value) in trial.field.iter().enumerate() {
            let action = check.exact(dot(
                trial.block.curl_gram.row(row).iter().copied(),
                trial.field.iter().copied(),
            ))?;
            total = check.exact(total.add(check.exact(value.mul(action))?))?;
        }
    }
    Ok(total)
}

fn budget_word(budget: SquaredCurlBudget) -> Rational {
    Rational::from_word(budget.numerator as i64, u64::from(budget.denominator.get()))
}

fn differing_gram_entry(assembled: &[Rational], gram: FrozenWorkGram<'_>) -> Option<usize> {
    debug_assert_eq!(assembled.len(), gram.numerators.len());
    let denominator = u64::from(gram.denominator.get());
    assembled
        .iter()
        .zip(gram.numerators)
        .position(|(&physical, &supplied)| {
            !physical.same(Rational::from_word(i64::from(supplied), denominator))
        })
}

fn decode_pair(
    blocks: [&Block; 2],
    field: WhitneyPatchCoordinates<'_>,
    label: fn(PatchSide) -> WhitneyPatchVector,
) -> Result<[Coefficients; 2], WhitneyPatchError> {
    Ok([
        decode(field.left, blocks[0].columns(), label(PatchSide::Left))?,
        decode(field.right, blocks[1].columns(), label(PatchSide::Right))?,
    ])
}

fn decode(
    words: &[RationalValue],
    expected: usize,
    vector: WhitneyPatchVector,
) -> Result<Coefficients, WhitneyPatchError> {
    check_shape(words.len(), expected, vector)?;
    let mut coefficients = [Rational::ZERO; MAX_DIMENSION];
    for (slot, &word) in coefficients.iter_mut().zip(words) {
        *slot = decode_word(word);
    }
    Ok(coefficients)
}

fn decode_word(word: RationalValue) -> Rational {
    Rational::from_word(word.numerator, word.denominator.get())
}

fn check_shape(
    actual: usize,
    expected: usize,
    vector: WhitneyPatchVector,
) -> Result<(), WhitneyPatchError> {
    if actual != expected {
        return Err(WhitneyPatchError::Shape {
            vector,
            expected,
            actual,
        });
    }
    Ok(())
}

impl WhitneyPatchCheck {
    fn table(self, error: TableError) -> WhitneyPatchError {
        match error {
            TableError::Allocation => WhitneyPatchError::Allocation,
            TableError::Arithmetic => WhitneyPatchError::ArithmeticOutOfRange(self),
        }
    }

    fn exact<T>(self, value: Option<T>) -> Result<T, WhitneyPatchError> {
        value.ok_or(WhitneyPatchError::ArithmeticOutOfRange(self))
    }
}
