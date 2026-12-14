use std::fmt;

const MAX_TERMS: usize = 64;

/// One nonzero coefficient in an original state column.
#[derive(Clone, Copy, Debug)]
pub struct ExteriorStencilTerm {
    /// Index in the model's original state column directory.
    pub column: usize,
    /// Coefficient numerator over the model denominator.
    pub numerator: i32,
}

/// The physical owner of an original residual row.
#[derive(Clone, Copy, Debug)]
pub enum ExteriorRowOwner {
    /// The row is retained when this vertex is retained.
    Vertex(usize),
    /// The row is retained when both distinct endpoint vertices are retained.
    Seam(usize, usize),
}

/// One complete row of the original defect.
#[derive(Clone, Copy, Debug)]
pub struct ExteriorDefectRow {
    /// Owner in the model's original vertex directory.
    pub owner: ExteriorRowOwner,
    /// Exclusive end in the model's flat array of nonzero defect entries.
    /// The previous row's end is this row's start. The first row starts at zero.
    pub end: usize,
}

/// One nonzero weight on an original residual row.
#[derive(Clone, Copy, Debug)]
pub struct ExteriorFactorTerm {
    /// Decoded ID in the model's original defect row directory.
    pub row: usize,
    /// Weight numerator over the witness denominator.
    pub numerator: i32,
}

/// Decoded integer words for a proposed scalar exact cancellation.
#[derive(Clone, Copy, Debug)]
pub struct ExteriorCancellationWitness<'a> {
    /// Common positive denominator of the factor weights.
    pub denominator: u32,
    /// Nonzero weights in strictly increasing original row order.
    pub factor: &'a [ExteriorFactorTerm],
}

/// Refusal to admit an original defect and target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExteriorModelError {
    /// Model coefficients have a zero denominator.
    ZeroDenominator,
    /// The target stencil is out of range, noncanonical, or too wide.
    TargetStencil,
    /// A row has an out-of-range vertex or a seam with coincident endpoints.
    RowOwner(usize),
    /// A row's stencil is out of range, noncanonical, or too wide.
    RowStencil(usize),
    /// Some entries follow the last registered row.
    UnassignedTerms,
}

impl fmt::Display for ExteriorModelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroDenominator => f.write_str("exterior model denominator is zero"),
            Self::TargetStencil => f.write_str("invalid exterior target stencil"),
            Self::RowOwner(row) => write!(f, "invalid owner for original residual row {row}"),
            Self::RowStencil(row) => write!(f, "invalid stencil for original residual row {row}"),
            Self::UnassignedTerms => f.write_str("defect entries follow the last original row"),
        }
    }
}

impl std::error::Error for ExteriorModelError {}

/// Refusal to certify a proposed exact cancellation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExteriorCancellationError {
    /// The witness denominator is zero.
    ZeroDenominator,
    /// The factor or the total inspected stencil entries exceed the profile.
    TermLimit,
    /// An original row ID is out of range, repeated, or out of order.
    RowId(usize),
    /// A factor entry names a row with a zero weight.
    ZeroWeight(usize),
    /// The actual row owner lies outside the retained region.
    OutsideRegion(usize),
    /// The supplied factor fails the full original stencil identity.
    IdentityMismatch,
}

impl fmt::Display for ExteriorCancellationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroDenominator => f.write_str("exterior factor denominator is zero"),
            Self::TermLimit => write!(
                f,
                "exterior cancellation exceeds its {MAX_TERMS}-term limit"
            ),
            Self::RowId(row) => write!(f, "invalid factor row ID {row}"),
            Self::ZeroWeight(row) => {
                write!(f, "zero factor weight for original residual row {row}")
            }
            Self::OutsideRegion(row) => {
                write!(f, "original residual row {row} is outside the region")
            }
            Self::IdentityMismatch => f.write_str("factor does not reproduce the original target"),
        }
    }
}

impl std::error::Error for ExteriorCancellationError {}

/// Registered original defect and scalar target with a retained vertex region.
///
/// Borrowed rows define the model's complete linear maps. The caller supplies
/// the assembled original equation and its physical directories independently
/// of the proposed factor. Row IDs are positions in the original defect
/// directory. Column IDs include any halo outside the retained region.
#[derive(Clone, Copy, Debug)]
pub struct ExteriorCancellationModel<'a> {
    state_columns: usize,
    denominator: u32,
    retained_vertices: &'a [bool],
    defect: &'a [ExteriorDefectRow],
    entries: &'a [ExteriorStencilTerm],
    target: &'a [ExteriorStencilTerm],
}

impl<'a> ExteriorCancellationModel<'a> {
    /// Admit all original defect rows and the scalar target over a common positive denominator.
    ///
    /// The row ends partition `entries`, including empty rows. All stencils
    /// list at most 64 nonzero entries in strictly increasing column order.
    /// Missing columns denote structural zeros. Vertex IDs index the
    /// retained-region mask.
    #[allow(
        clippy::question_mark,
        reason = "Keep the result branches explicit for extraction"
    )]
    pub fn new(
        state_columns: usize,
        denominator: u32,
        retained_vertices: &'a [bool],
        defect: &'a [ExteriorDefectRow],
        entries: &'a [ExteriorStencilTerm],
        target: &'a [ExteriorStencilTerm],
    ) -> Result<Self, ExteriorModelError> {
        if denominator == 0 {
            return Err(ExteriorModelError::ZeroDenominator);
        }
        if !stencil_valid(state_columns, target, 0, target.len()) {
            return Err(ExteriorModelError::TargetStencil);
        }
        if let Err(error) = admit_rows(state_columns, retained_vertices.len(), defect, entries) {
            return Err(error);
        }
        Ok(Self {
            state_columns,
            denominator,
            retained_vertices,
            defect,
            entries,
            target,
        })
    }

    /// Return the size of the original state column directory.
    pub const fn state_columns(&self) -> usize {
        self.state_columns
    }

    /// Return the common denominator of the admitted defect and target.
    pub const fn denominator(&self) -> u32 {
        self.denominator
    }

    /// Check that the proposed factor uses retained original rows and reproduces the target.
    ///
    /// At most 64 factor entries and 64 combined selected-stencil and target
    /// entries are allowed. Overlap is counted per stencil. Acceptance gives
    /// exact target correction with the original residual for compatible loads.
    /// An identity mismatch rejects this particular factor.
    pub fn verify_cancellation(
        &self,
        witness: &ExteriorCancellationWitness<'_>,
    ) -> Result<(), ExteriorCancellationError> {
        (*self).verify_words(*witness)
    }

    #[allow(
        clippy::question_mark,
        reason = "Keep the result branches explicit for extraction"
    )]
    fn verify_words(
        self,
        witness: ExteriorCancellationWitness<'_>,
    ) -> Result<(), ExteriorCancellationError> {
        if let Err(error) = self.check_factor(witness) {
            return Err(error);
        }
        if !self.stencil_matches(witness, self.target, 0, self.target.len()) {
            return Err(ExteriorCancellationError::IdentityMismatch);
        }
        let mut i = 0;
        while i < witness.factor.len() {
            let (start, end) = self.defect_bounds(witness.factor[i].row);
            if !self.stencil_matches(witness, self.entries, start, end) {
                return Err(ExteriorCancellationError::IdentityMismatch);
            }
            i += 1;
        }
        Ok(())
    }

    fn check_factor(
        self,
        witness: ExteriorCancellationWitness<'_>,
    ) -> Result<(), ExteriorCancellationError> {
        if witness.denominator == 0 {
            return Err(ExteriorCancellationError::ZeroDenominator);
        }
        if witness.factor.len() > MAX_TERMS {
            return Err(ExteriorCancellationError::TermLimit);
        }
        let mut count = self.target.len();
        let mut i = 0;
        while i < witness.factor.len() {
            let term = witness.factor[i];
            if term.row >= self.defect.len() || (i > 0 && witness.factor[i - 1].row >= term.row) {
                return Err(ExteriorCancellationError::RowId(term.row));
            }
            if term.numerator == 0 {
                return Err(ExteriorCancellationError::ZeroWeight(term.row));
            }
            let row = self.defect[term.row];
            if !owner_retained(row.owner, self.retained_vertices) {
                return Err(ExteriorCancellationError::OutsideRegion(term.row));
            }
            let (start, end) = self.defect_bounds(term.row);
            count += end - start;
            if count > MAX_TERMS {
                return Err(ExteriorCancellationError::TermLimit);
            }
            i += 1;
        }
        Ok(())
    }

    fn defect_bounds(self, row: usize) -> (usize, usize) {
        let start = if row == 0 {
            0
        } else {
            self.defect[row - 1].end
        };
        (start, self.defect[row].end)
    }

    fn stencil_matches(
        self,
        witness: ExteriorCancellationWitness<'_>,
        terms: &[ExteriorStencilTerm],
        start: usize,
        end: usize,
    ) -> bool {
        let mut i = start;
        while i < end {
            if !self.column_matches(witness, terms[i].column) {
                return false;
            }
            i += 1;
        }
        true
    }

    fn column_matches(self, witness: ExteriorCancellationWitness<'_>, column: usize) -> bool {
        let mut total = 0_i128;
        let mut i = 0;
        // At most 64 products of signed 32-bit words contribute to each prefix.
        while i < witness.factor.len() {
            let term = witness.factor[i];
            let (start, end) = self.defect_bounds(term.row);
            total += term.numerator as i128 * coefficient(self.entries, start, end, column) as i128;
            i += 1;
        }
        total
            == witness.denominator as i128
                * coefficient(self.target, 0, self.target.len(), column) as i128
    }
}

fn admit_rows(
    state_columns: usize,
    vertex_count: usize,
    defect: &[ExteriorDefectRow],
    entries: &[ExteriorStencilTerm],
) -> Result<(), ExteriorModelError> {
    let mut i = 0;
    let mut start = 0;
    while i < defect.len() {
        let row = defect[i];
        if !owner_valid(row.owner, vertex_count) {
            return Err(ExteriorModelError::RowOwner(i));
        }
        if !stencil_valid(state_columns, entries, start, row.end) {
            return Err(ExteriorModelError::RowStencil(i));
        }
        start = row.end;
        i += 1;
    }
    if start != entries.len() {
        return Err(ExteriorModelError::UnassignedTerms);
    }
    Ok(())
}

fn owner_valid(owner: ExteriorRowOwner, vertex_count: usize) -> bool {
    match owner {
        ExteriorRowOwner::Vertex(vertex) => vertex < vertex_count,
        ExteriorRowOwner::Seam(left, right) => {
            left < vertex_count && right < vertex_count && left != right
        }
    }
}

fn owner_retained(owner: ExteriorRowOwner, retained_vertices: &[bool]) -> bool {
    match owner {
        ExteriorRowOwner::Vertex(vertex) => retained_vertices[vertex],
        ExteriorRowOwner::Seam(left, right) => retained_vertices[left] && retained_vertices[right],
    }
}

fn stencil_valid(
    state_columns: usize,
    terms: &[ExteriorStencilTerm],
    start: usize,
    end: usize,
) -> bool {
    if start > end || end > terms.len() {
        return false;
    }
    if end - start > MAX_TERMS {
        return false;
    }
    let mut i = start;
    while i < end {
        let term = terms[i];
        if term.column >= state_columns || term.numerator == 0 {
            return false;
        }
        if i > start && terms[i - 1].column >= term.column {
            return false;
        }
        i += 1;
    }
    true
}

fn coefficient(terms: &[ExteriorStencilTerm], start: usize, end: usize, column: usize) -> i32 {
    let mut i = start;
    while i < end {
        let term = terms[i];
        if term.column == column {
            return term.numerator;
        }
        i += 1;
    }
    0
}

mod positive_path;

pub use positive_path::{
    ExteriorPathError, ExteriorPathVertex, ExteriorPositivePath, ExteriorPrefixCertificate,
    ExteriorPrefixError, ExteriorPrefixWitness,
};
