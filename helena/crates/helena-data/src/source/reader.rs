use helena::{Result, SourceKind, Tensor};

use super::parse::{parse_matrix, parse_vector};

/// Parses one source item's serialized bytes into its feature tensor.
pub trait SourceReader {
    /// Decode a single item's features from `bytes`.
    fn read_item(&self, bytes: &[u8]) -> Result<Tensor>;
}

/// Built-in baseline readers for the P0 source modalities.
///
/// A reader is chosen from a manifest's [`SourceKind`] with
/// [`for_kind`](Self::for_kind), which is *total*: every kind of the closed
/// [`SourceKind`] enum has a reader, so selection cannot fail. That totality is
/// the point of parsing `source_type` into an enum once — the old stringly
/// `from_source_type(&str) -> Result<Self>` fallible lookup (with its
/// `Error::Unsupported` arm) is gone, replaced by an exhaustive match the
/// compiler keeps honest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuiltinReader {
    /// One feature row per item.
    Tabular,
    /// Equal-length rows laid out as `[steps, channels]`.
    TimeSeries,
    /// One embedding vector per item.
    Embedding,
}

impl BuiltinReader {
    /// The baseline reader for a source modality.
    ///
    /// Total: every source kind has a reader, so selection cannot fail — the
    /// old stringly `from_source_type(&str) -> Result<Self>` lookup (with its
    /// `Error::Unsupported` arm) is gone. [`SourceKind`] is `#[non_exhaustive]`
    /// in the core, so a wildcard arm is required for forward compatibility; a
    /// modality added there without a reader here falls back to the vector
    /// reader (rank-1 features), the most general baseline parse.
    pub fn for_kind(kind: SourceKind) -> Self {
        match kind {
            SourceKind::Tabular => Self::Tabular,
            SourceKind::TimeSeries => Self::TimeSeries,
            SourceKind::Embeddings => Self::Embedding,
            _ => Self::Embedding,
        }
    }
}

impl SourceReader for BuiltinReader {
    fn read_item(&self, bytes: &[u8]) -> Result<Tensor> {
        match self {
            Self::Tabular | Self::Embedding => parse_vector(bytes),
            Self::TimeSeries => parse_matrix(bytes),
        }
    }
}
