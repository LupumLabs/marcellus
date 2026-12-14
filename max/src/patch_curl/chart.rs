use super::{
    Block, PatchSide, Rational, RationalValue, SquaredCurlBudget, WhitneyPatchAdjoint,
    WhitneyPatchCheck, WhitneyPatchCoordinates, WhitneyPatchCurlSystem, WhitneyPatchError,
    WhitneyPatchVector, decode_word,
    matrix::{self, Matrix, TableError, dot},
};

/// One retained row of the full trace and work map.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhitneyPort {
    /// Trace of a shared global target edge on an incident seam.
    SharedEdge(usize),
    /// Work against an original test row.
    Work(usize),
}

/// A selected coordinate projection and its proposed stationary lift.
#[derive(Clone, Copy, Debug)]
pub struct WhitneyChartEvidence<'a> {
    /// Independent coordinates in reduced witness order.
    pub ports: &'a [WhitneyPort],
    /// Local edges by selected coordinates, in row-major order.
    pub lift: &'a [RationalValue],
}

/// Replayed identities for a local stationary section.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhitneyChartIdentity {
    /// The selected coordinates of the lift equal the identity.
    RightInverse,
    /// The full trace and work map factors through the selected coordinates.
    Complete,
    /// The lift is curl-energy orthogonal to the discarded directions.
    Stationary,
}

/// Stationary charts for both patches of one physical problem.
///
/// A chart preserves the full registered trace and work action. The two
/// reduced energy matrices retain stationarity against the eliminated fields.
#[derive(Debug)]
pub struct WhitneyPatchCharts<'model, 'source> {
    system: &'model WhitneyPatchCurlSystem<'source>,
    reduced: [Block; 2],
}

impl<'source> WhitneyPatchCurlSystem<'source> {
    /// Verify a complete stationary section on each patch and prepare reduced replay.
    ///
    /// For the full trace and work map `H`, selected rows `P`, lift `L`, and
    /// curl Gram `A`, checks `PL = I`, `H = HLP`, and `LᵀA = (LᵀAL)P`.
    pub fn check_charts(
        &self,
        left: WhitneyChartEvidence<'_>,
        right: WhitneyChartEvidence<'_>,
    ) -> Result<WhitneyPatchCharts<'_, 'source>, WhitneyPatchError> {
        let reduced = [
            self.check_chart(PatchSide::Left, left)?,
            self.check_chart(PatchSide::Right, right)?,
        ];
        Ok(WhitneyPatchCharts {
            system: self,
            reduced,
        })
    }

    fn check_chart(
        &self,
        patch: PatchSide,
        evidence: WhitneyChartEvidence<'_>,
    ) -> Result<Block, WhitneyPatchError> {
        let block = &self.patches[patch.index()].block;
        verify_chart(block, &self.shared, evidence).map_err(|failure| match failure {
            ChartFailure::Table(error) => WhitneyPatchCheck::Chart(patch).table(error),
            ChartFailure::Width {
                local_width,
                actual,
            } => WhitneyPatchError::ChartWidth {
                patch,
                local_width,
                actual,
            },
            ChartFailure::LiftLength { expected, actual } => WhitneyPatchError::Shape {
                vector: WhitneyPatchVector::ChartLift(patch),
                expected,
                actual,
            },
            ChartFailure::Port { slot, port } => WhitneyPatchError::ChartPort { patch, slot, port },
            ChartFailure::Identity {
                identity,
                row,
                column,
            } => WhitneyPatchError::ChartMismatch {
                patch,
                identity,
                row,
                column,
            },
        })
    }
}

impl WhitneyPatchCharts<'_, '_> {
    /// The two checked chart widths, in left then right order.
    pub fn widths(&self) -> [usize; 2] {
        [self.reduced[0].columns(), self.reduced[1].columns()]
    }

    /// Certify primal admission using only the reduced coordinates.
    pub fn check_primal(
        &self,
        budget: SquaredCurlBudget,
        field: WhitneyPatchCoordinates<'_>,
    ) -> Result<(), WhitneyPatchError> {
        self.system.patch_primal(
            budget,
            self.blocks(),
            field,
            WhitneyPatchVector::ReducedField,
        )
    }

    /// Certify strict exclusion using reduced equilibrium and the shared reaction.
    ///
    /// The two reduced fields need not agree on shared edges.
    pub fn check_adjoint(
        &self,
        budget: SquaredCurlBudget,
        witness: WhitneyPatchAdjoint<'_>,
    ) -> Result<(), WhitneyPatchError> {
        self.system.patch_adjoint(
            budget,
            self.blocks(),
            witness,
            WhitneyPatchVector::ReducedField,
        )
    }

    fn blocks(&self) -> [&Block; 2] {
        [&self.reduced[0], &self.reduced[1]]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ChartFailure {
    Table(TableError),
    Width {
        local_width: usize,
        actual: usize,
    },
    LiftLength {
        expected: usize,
        actual: usize,
    },
    Port {
        slot: usize,
        port: WhitneyPort,
    },
    Identity {
        identity: WhitneyChartIdentity,
        row: usize,
        column: usize,
    },
}

impl From<TableError> for ChartFailure {
    fn from(error: TableError) -> Self {
        Self::Table(error)
    }
}

// Trace rows use the strictly increasing global indices in trace_edges.
pub(super) fn verify_chart(
    block: &Block,
    trace_edges: &[usize],
    evidence: WhitneyChartEvidence<'_>,
) -> Result<Block, ChartFailure> {
    debug_assert_eq!(trace_edges.len(), block.trace.rows);
    debug_assert!(trace_edges.windows(2).all(|pair| pair[0] < pair[1]));

    let width = evidence.ports.len();
    let local_width = block.columns();
    if width > local_width {
        return Err(ChartFailure::Width {
            local_width,
            actual: width,
        });
    }
    let expected = local_width * width;
    let actual = evidence.lift.len();
    if actual != expected {
        return Err(ChartFailure::LiftLength { expected, actual });
    }
    let mut projection = Matrix::zero(width, local_width)?;
    for (slot, &port) in evidence.ports.iter().enumerate() {
        let row = match port {
            WhitneyPort::SharedEdge(edge) => trace_edges
                .binary_search(&edge)
                .ok()
                .map(|row| block.trace.row(row)),
            WhitneyPort::Work(row) if row < block.work.rows => Some(block.work.row(row)),
            WhitneyPort::Work(_) => None,
        };
        let Some(row) = row else {
            return Err(ChartFailure::Port { slot, port });
        };
        for (column, &value) in row.iter().enumerate() {
            projection.set(slot, column, value);
        }
    }

    let mut values = matrix::reserve(actual)?;
    values.extend(evidence.lift.iter().copied().map(decode_word));
    let lift = Matrix::from_entries(local_width, width, values);
    for row in 0..width {
        for column in 0..width {
            let identity = if row == column {
                Rational::ONE
            } else {
                Rational::ZERO
            };
            let entry = dot(projection.row(row).iter().copied(), lift.column(column))
                .ok_or(TableError::Arithmetic)?;
            if !identity.same(entry) {
                return Err(ChartFailure::Identity {
                    identity: WhitneyChartIdentity::RightInverse,
                    row,
                    column,
                });
            }
        }
    }

    let trace = block.trace.product(&lift)?;
    let work = block.work.product(&lift)?;
    check_factor(
        &block.trace,
        &trace,
        &projection,
        WhitneyChartIdentity::Complete,
        0,
    )?;
    check_factor(
        &block.work,
        &work,
        &projection,
        WhitneyChartIdentity::Complete,
        block.trace.rows,
    )?;
    let adjoint = lift.transpose_product(&block.curl_gram)?;
    let curl_gram = adjoint.product(&lift)?;
    check_factor(
        &adjoint,
        &curl_gram,
        &projection,
        WhitneyChartIdentity::Stationary,
        0,
    )?;

    Ok(Block {
        work,
        trace,
        curl_gram,
    })
}

fn check_factor(
    full: &Matrix,
    reduced: &Matrix,
    projection: &Matrix,
    identity: WhitneyChartIdentity,
    row_offset: usize,
) -> Result<(), ChartFailure> {
    for row in 0..full.rows {
        for column in 0..full.columns {
            let entry = dot(reduced.row(row).iter().copied(), projection.column(column))
                .ok_or(TableError::Arithmetic)?;
            if !entry.same(full.at(row, column)) {
                return Err(ChartFailure::Identity {
                    identity,
                    row: row_offset + row,
                    column,
                });
            }
        }
    }
    Ok(())
}
