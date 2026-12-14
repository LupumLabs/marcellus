use super::{ExteriorCancellationModel, ExteriorRowOwner};
use std::fmt;

const MAX_PREFIX: usize = 16;

/// Exact path data in the model's coefficient scale.
#[derive(Clone, Copy, Debug)]
pub struct ExteriorPathVertex {
    /// Exchange the active and weak physical ports at this vertex.
    pub swapped: bool,
    /// Signed attenuation numerator to the next vertex, or zero at the endpoint.
    pub edge: i32,
    /// Weak defect coefficient numerator.
    pub weak: i32,
}

/// Decoded unit-metric exterior prefix and prepared factor.
#[derive(Clone, Copy, Debug)]
pub struct ExteriorPrefixWitness<'a> {
    /// Common denominator of the recorded vertex coefficients.
    pub model_denominator: u32,
    /// Retained vertex words in original path order.
    pub vertices: &'a [ExteriorPathVertex],
    /// Swap bit of the first omitted vertex, which determines the physical halo column.
    pub halo_swapped: bool,
    /// Common positive denominator of the prepared weights.
    pub factor_denominator: u64,
    /// One numerator on the original active row of each retained vertex.
    pub weights: &'a [i64],
}

/// Refusal to bind an admitted exterior model to the positive path grammar.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExteriorPathError {
    /// The retained prefix is empty, exceeds 16 vertices, or has no halo vertex.
    PrefixLength,
    /// The original directories do not have three coordinates per path vertex.
    OriginalShape,
    /// The root has a swapped port or a non-unit weak defect.
    Root,
    /// The original target is not half of the physical root a port.
    Target,
    /// The retained-vertex mask disagrees with the prefix.
    Region(usize),
    /// A vertex has an invalid attenuation or weak coefficient.
    Coefficients(usize),
    /// The original row has a different owner or complete stencil.
    Row(usize),
}

impl fmt::Display for ExteriorPathError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PrefixLength => f.write_str("expected 1 to 16 prefix vertices and a halo vertex"),
            Self::OriginalShape => f.write_str("invalid original path directory dimensions"),
            Self::Root => f.write_str("invalid original path root"),
            Self::Target => f.write_str("invalid original path target"),
            Self::Region(vertex) => write!(f, "retained region disagrees at vertex {vertex}"),
            Self::Coefficients(vertex) => write!(f, "invalid path coefficients at vertex {vertex}"),
            Self::Row(row) => write!(
                f,
                "original path row {row} has a different owner or stencil"
            ),
        }
    }
}

impl std::error::Error for ExteriorPathError {}

/// Refusal to replay or evaluate a prepared unit-metric exterior prefix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExteriorPrefixError {
    /// The witness coefficient scale differs from that of the admitted model.
    ModelScale,
    /// The vertex or weight slice has the wrong length.
    Shape,
    /// The witness names the wrong physical active halo column.
    Halo,
    /// A recorded vertex differs from the admitted data.
    Vertex(usize),
    /// The weight denominator is zero.
    FactorScale,
    /// A weight numerator does not satisfy the exact prefix recurrence.
    Weight(usize),
    /// The residual has the wrong original row count.
    ResidualLength,
}

impl fmt::Display for ExteriorPrefixError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ModelScale => f.write_str("prefix uses a different model coefficient scale"),
            Self::Shape => f.write_str("prefix vertex or weight count disagrees with the model"),
            Self::Halo => f.write_str("prefix uses a different physical halo column"),
            Self::Vertex(vertex) => write!(f, "prefix data disagree at vertex {vertex}"),
            Self::FactorScale => f.write_str("prefix weight denominator is zero"),
            Self::Weight(vertex) => write!(f, "prefix weight recurrence fails at vertex {vertex}"),
            Self::ResidualLength => f.write_str("wrong original residual row count"),
        }
    }
}

impl std::error::Error for ExteriorPrefixError {}

/// The exterior path unit-metric grammar bound to complete original stencils.
///
/// Each original directory uses slots a, b, c in vertex order. The state,
/// residual, and scalar target metrics are Euclidean.
#[derive(Clone, Copy, Debug)]
pub struct ExteriorPositivePath<'a> {
    model: ExteriorCancellationModel<'a>,
    vertices: &'a [ExteriorPathVertex],
    prefix_len: usize,
}

/// A prepared prefix factor verified on an admitted original path.
#[derive(Clone, Copy, Debug)]
pub struct ExteriorPrefixCertificate<'a> {
    witness: ExteriorPrefixWitness<'a>,
    original_rows: usize,
    tail_denominator: u64,
}

impl<'a> ExteriorPositivePath<'a> {
    /// Bind a previously admitted original model to the whole path, including its exterior.
    ///
    /// At vertex `j`, ports a and c are active and weak respectively, with
    /// their roles exchanged if `swapped`. Port b is the dummy. In the model
    /// denominator `s`, the complete rows have these numerator words.
    ///
    /// - The active row has diagonal `s` and `-edge` in the next vertex's
    ///   active column. The last vertex has only the diagonal and `edge = 0`.
    /// - The dummy row has only diagonal `s`.
    /// - The weak row has only diagonal `weak` or is empty if `weak = 0`.
    ///
    /// Each row is owned by `ExteriorRowOwner::Vertex(j)`. Interior edges
    /// satisfy `0 < 2 * abs(edge) <= s` and weak numerators lie in `[0, s]`.
    /// The root is unswapped with unit weak coefficient. The scalar target
    /// reads half of its a coordinate. The retained region is the specified
    /// prefix of one to sixteen vertices, with at least one omitted vertex.
    ///
    /// A successful admission can require prefix weights whose common denominator
    /// exceeds the representable range of `ExteriorPrefixWitness`.
    #[allow(
        clippy::question_mark,
        reason = "Keep the result branches explicit for extraction"
    )]
    pub fn new(
        model: ExteriorCancellationModel<'a>,
        vertices: &'a [ExteriorPathVertex],
        prefix_len: usize,
    ) -> Result<Self, ExteriorPathError> {
        if prefix_len == 0 || prefix_len > MAX_PREFIX || prefix_len >= vertices.len() {
            return Err(ExteriorPathError::PrefixLength);
        }
        if !model.state_columns.is_multiple_of(3)
            || model.state_columns / 3 != vertices.len()
            || model.state_columns != model.defect.len()
            || model.retained_vertices.len() != vertices.len()
        {
            return Err(ExteriorPathError::OriginalShape);
        }
        let scale = model.denominator as i64;
        if vertices[0].swapped || vertices[0].weak as i64 != scale {
            return Err(ExteriorPathError::Root);
        }
        if model.target.len() != 1
            || model.target[0].column != 0
            || 2 * model.target[0].numerator as i64 != scale
        {
            return Err(ExteriorPathError::Target);
        }
        if let Err(error) = bind_vertices(model, vertices, prefix_len) {
            return Err(error);
        }
        Ok(Self {
            model,
            vertices,
            prefix_len,
        })
    }

    /// Verify a prepared common factor and its complete retained rows and halo.
    ///
    /// Replay reads the prefix and the first omitted switch. The path admission
    /// already established the exterior grammar and original coefficient meanings.
    #[allow(
        clippy::question_mark,
        reason = "Keep the result branches explicit for extraction"
    )]
    pub fn verify_prefix<'w>(
        self,
        witness: ExteriorPrefixWitness<'w>,
    ) -> Result<ExteriorPrefixCertificate<'w>, ExteriorPrefixError> {
        if witness.model_denominator != self.model.denominator {
            return Err(ExteriorPrefixError::ModelScale);
        }
        if witness.vertices.len() != self.prefix_len || witness.weights.len() != self.prefix_len {
            return Err(ExteriorPrefixError::Shape);
        }
        if witness.factor_denominator == 0 {
            return Err(ExteriorPrefixError::FactorScale);
        }
        if witness.halo_swapped != self.vertices[self.prefix_len].swapped {
            return Err(ExteriorPrefixError::Halo);
        }
        let tail_denominator = match replay_prefix(self.vertices, witness) {
            Ok(denominator) => denominator,
            Err(error) => return Err(error),
        };
        Ok(ExteriorPrefixCertificate {
            witness,
            original_rows: self.model.defect.len(),
            tail_denominator,
        })
    }
}

impl ExteriorPrefixCertificate<'_> {
    /// Upper bound on squared tail gain in the full original residual metric.
    /// Returns the numerator and denominator.
    pub const fn tail_squared_gain(&self) -> (u64, u64) {
        (1, self.tail_denominator)
    }

    /// Upper bound on squared gain of the factor on the full original residual space.
    /// Returns the numerator and denominator.
    pub const fn evaluation_squared_gain(&self) -> (u64, u64) {
        (1, 3)
    }

    /// Common denominator of the prepared factor.
    pub const fn factor_denominator(&self) -> u64 {
        self.witness.factor_denominator
    }

    /// Apply the prepared factor to numerator words in original residual row order.
    ///
    /// Divide the returned numerator by the factor denominator and the residual's
    /// independently supplied positive denominator. Only retained active rows are read.
    pub fn evaluate(self, residual: &[i32]) -> Result<i128, ExteriorPrefixError> {
        if residual.len() != self.original_rows {
            return Err(ExteriorPrefixError::ResidualLength);
        }
        let mut total = 0_i128;
        let mut i = 0;
        // At most 16 products of a signed 64-bit and a signed 32-bit word.
        while i < self.witness.weights.len() {
            let row = active_index(i, self.witness.vertices[i].swapped);
            total += self.witness.weights[i] as i128 * residual[row] as i128;
            i += 1;
        }
        Ok(total)
    }
}

fn replay_prefix(
    actual_vertices: &[ExteriorPathVertex],
    witness: ExteriorPrefixWitness<'_>,
) -> Result<u64, ExteriorPrefixError> {
    let mut tail_denominator = 3;
    let mut i = 0;
    while i < witness.vertices.len() {
        let actual = actual_vertices[i];
        let word = witness.vertices[i];
        if actual.swapped != word.swapped || actual.edge != word.edge || actual.weak != word.weak {
            return Err(ExteriorPrefixError::Vertex(i));
        }
        let weight = witness.weights[i] as i128;
        if i == 0 {
            if 2 * weight != witness.factor_denominator as i128 {
                return Err(ExteriorPrefixError::Weight(i));
            }
        } else if weight * witness.model_denominator as i128
            != witness.weights[i - 1] as i128 * witness.vertices[i - 1].edge as i128
        {
            return Err(ExteriorPrefixError::Weight(i));
        }
        tail_denominator *= 4;
        i += 1;
    }
    Ok(tail_denominator)
}

fn active_index(vertex: usize, swapped: bool) -> usize {
    3 * vertex + if swapped { 2 } else { 0 }
}

fn bind_vertices(
    model: ExteriorCancellationModel<'_>,
    vertices: &[ExteriorPathVertex],
    prefix_len: usize,
) -> Result<(), ExteriorPathError> {
    let scale = model.denominator as i64;
    let mut i = 0;
    while i < vertices.len() {
        if model.retained_vertices[i] != (i < prefix_len) {
            return Err(ExteriorPathError::Region(i));
        }
        let word = vertices[i];
        let edge = word.edge as i64;
        if word.weak < 0 || word.weak as i64 > scale {
            return Err(ExteriorPathError::Coefficients(i));
        }
        let next = if i + 1 < vertices.len() {
            if edge == 0 || 2 * edge < -scale || 2 * edge > scale {
                return Err(ExteriorPathError::Coefficients(i));
            }
            active_index(i + 1, vertices[i + 1].swapped)
        } else {
            if edge != 0 {
                return Err(ExteriorPathError::Coefficients(i));
            }
            0
        };
        let active = active_index(i, word.swapped);
        let dummy = 3 * i + 1;
        let weak = active_index(i, !word.swapped);
        if !row_matches(model, active, i, scale, next, -edge) {
            return Err(ExteriorPathError::Row(active));
        }
        if !row_matches(model, dummy, i, scale, 0, 0) {
            return Err(ExteriorPathError::Row(dummy));
        }
        if !row_matches(model, weak, i, word.weak as i64, 0, 0) {
            return Err(ExteriorPathError::Row(weak));
        }
        i += 1;
    }
    Ok(())
}

fn row_matches(
    model: ExteriorCancellationModel<'_>,
    row: usize,
    vertex: usize,
    diagonal: i64,
    next: usize,
    coupling: i64,
) -> bool {
    let original = model.defect[row];
    if !owned_by_vertex(original.owner, vertex) {
        return false;
    }
    let (mut i, end) = model.defect_bounds(row);
    if diagonal != 0 {
        if i == end {
            return false;
        }
        let term = model.entries[i];
        if term.column != row || term.numerator as i64 != diagonal {
            return false;
        }
        i += 1;
    }
    if coupling != 0 {
        if i == end {
            return false;
        }
        let term = model.entries[i];
        if term.column != next || term.numerator as i64 != coupling {
            return false;
        }
        i += 1;
    }
    i == end
}

fn owned_by_vertex(owner: ExteriorRowOwner, vertex: usize) -> bool {
    match owner {
        ExteriorRowOwner::Vertex(owner) => owner == vertex,
        ExteriorRowOwner::Seam(..) => false,
    }
}
