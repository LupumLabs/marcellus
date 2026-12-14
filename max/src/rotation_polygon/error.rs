use std::fmt;

/// Refusal to register the original action and energy model.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolygonRegistrationError {
    /// A resource limit is outside the supported profile.
    Limits,
    /// The registered precision is zero or exceeds the admitted limit.
    Precision,
    /// The complete rotation matrix disagrees with the registered damping.
    Rotation,
    /// The complete reset matrix disagrees with the reset action.
    Reset,
    /// The complete matrix disagrees with the physical energy metric.
    Metric,
}

impl fmt::Display for PolygonRegistrationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let message = match self {
            Self::Limits => "polygon limits are outside the supported profile",
            Self::Precision => "polygon precision is outside the admitted limit",
            Self::Rotation => "polygon rotation matrix differs from the admitted action",
            Self::Reset => "polygon reset matrix differs from the admitted action",
            Self::Metric => "polygon energy matrix differs from the admitted metric",
        };
        f.write_str(message)
    }
}

impl std::error::Error for PolygonRegistrationError {}

/// Refusal to certify a decoded sparse polygon.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolygonReplayError {
    /// Witness precision differs from the registered precision.
    Precision,
    /// The vertex count is zero or exceeds the admitted limit.
    VertexCount,
    /// There is a missing or surplus rotation row.
    RowCount,
    /// A vertex denominator is zero or one of its words exceeds the admitted width.
    VertexWords(usize),
    /// A vertex lies outside the disk of radius 1/4.
    Disk(usize),
    /// The vertex directory has no exact reset anchor.
    Anchor,
    /// A checked vertex arithmetic operation exceeded its working width.
    Arithmetic(usize),
    /// A rotation row failed replay.
    RotationRow(usize, PolygonRowError),
}

impl fmt::Display for PolygonReplayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Precision => f.write_str("polygon witness precision differs from registration"),
            Self::VertexCount => f.write_str("polygon witness vertex count is outside the limit"),
            Self::RowCount => f.write_str("polygon witness needs one rotation row per vertex"),
            Self::VertexWords(i) => write!(f, "invalid words for polygon vertex {i}"),
            Self::Disk(i) => write!(f, "polygon vertex {i} lies outside the physical disk"),
            Self::Anchor => f.write_str("polygon witness is missing the reset anchor"),
            Self::Arithmetic(i) => write!(f, "arithmetic limit reached at polygon vertex {i}"),
            Self::RotationRow(i, err) => write!(f, "polygon rotation row {i}: {err}"),
        }
    }
}

impl std::error::Error for PolygonReplayError {}

/// Reason a single rotation row failed sparse replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolygonRowError {
    /// The row has fewer than one or more than three terms.
    TermCount,
    /// The denominator is zero or a coefficient exceeds the admitted width.
    Words,
    /// A decoded vertex index lies outside the original witness directory.
    VertexId(usize),
    /// A weight is strictly negative.
    NegativeWeight(usize),
    /// The weights fail to sum to one.
    WeightSum,
    /// The weighted vertex coordinates fail to match the transported vertex.
    AffineMismatch,
    /// A checked arithmetic operation exceeded its working width.
    Arithmetic,
}

impl fmt::Display for PolygonRowError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TermCount => f.write_str("expected one to three terms"),
            Self::Words => f.write_str("invalid coefficient words"),
            Self::VertexId(i) => write!(f, "vertex ID {i} is outside the directory"),
            Self::NegativeWeight(i) => write!(f, "weight at term {i} is negative"),
            Self::WeightSum => f.write_str("weights fail to sum to one"),
            Self::AffineMismatch => f.write_str("vertex transport identity failed"),
            Self::Arithmetic => f.write_str("arithmetic limit reached"),
        }
    }
}

impl std::error::Error for PolygonRowError {}
