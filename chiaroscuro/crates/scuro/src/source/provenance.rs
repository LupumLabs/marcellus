use std::fmt;

use serde::Serialize;

use super::SourceDocumentId;

/// A non-empty half-open byte range in a verified source document.
///
/// Byte offsets deliberately carry no UTF-8 or line-column interpretation.
/// Parsers may derive presentation coordinates while this value remains exact
/// for XML, HTML, JSON, and other source syntaxes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct SourceSpan {
    pub(super) document: SourceDocumentId,
    pub(super) start: u64,
    pub(super) end: u64,
}

impl SourceSpan {
    #[must_use]
    pub const fn document(self) -> SourceDocumentId {
        self.document
    }

    #[must_use]
    pub const fn start(self) -> u64 {
        self.start
    }

    #[must_use]
    pub const fn end(self) -> u64 {
        self.end
    }

    #[must_use]
    pub const fn len(self) -> u64 {
        self.end - self.start
    }

    #[must_use]
    pub const fn is_empty(self) -> bool {
        false
    }
}

/// Why a source byte range could not be bound to package provenance.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidSourceSpan {
    #[error("source document does not belong to this package")]
    UnknownDocument,
    #[error("source span must be non-empty and ordered, got {start}..{end}")]
    EmptyOrReversed { start: u64, end: u64 },
    #[error("source span ends at {end}, past the document's {document_length}-byte length")]
    OutOfBounds { end: u64, document_length: u64 },
}

/// A source-faithful parsed value bound to exact filing bytes.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct RawRecord<R> {
    pub(super) source: SourceSpan,
    pub(super) value: R,
}

impl<R> fmt::Debug for RawRecord<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RawRecord")
            .field("source", &self.source)
            .field("value_type", &std::any::type_name::<R>())
            .finish_non_exhaustive()
    }
}

impl<R> RawRecord<R> {
    #[must_use]
    pub const fn source(&self) -> SourceSpan {
        self.source
    }

    #[must_use]
    pub const fn value(&self) -> &R {
        &self.value
    }

    #[must_use]
    pub fn into_value(self) -> R {
        self.value
    }

    /// Validate a source-faithful value into a distinct semantic type.
    ///
    /// Success retains the raw value and its provenance beside the validated
    /// value. Failure returns both the typed diagnostic and the untouched raw
    /// record so callers do not need to reparse or discard evidence.
    ///
    /// # Errors
    /// Returns [`ValidationFailure`] when `validate` rejects the raw value.
    pub fn validate<V, E>(
        self,
        validate: impl FnOnce(&R, SourceSpan) -> Result<V, E>,
    ) -> Result<ValidatedRecord<R, V>, ValidationFailure<R, E>> {
        match validate(&self.value, self.source) {
            Ok(value) => Ok(ValidatedRecord { raw: self, value }),
            Err(error) => Err(ValidationFailure { raw: self, error }),
        }
    }
}

/// A validated semantic value retaining the source-faithful record it came
/// from.
///
/// There is no direct constructor. Values cross this boundary only through
/// [`RawRecord::validate`].
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct ValidatedRecord<R, V> {
    raw: RawRecord<R>,
    value: V,
}

impl<R, V> fmt::Debug for ValidatedRecord<R, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ValidatedRecord")
            .field("source", &self.source())
            .field("raw_type", &std::any::type_name::<R>())
            .field("value_type", &std::any::type_name::<V>())
            .finish_non_exhaustive()
    }
}

impl<R, V> ValidatedRecord<R, V> {
    #[must_use]
    pub const fn source(&self) -> SourceSpan {
        self.raw.source
    }

    #[must_use]
    pub const fn raw(&self) -> &R {
        &self.raw.value
    }

    #[must_use]
    pub const fn value(&self) -> &V {
        &self.value
    }

    #[must_use]
    pub fn into_parts(self) -> (RawRecord<R>, V) {
        (self.raw, self.value)
    }
}

/// A failed raw-to-validated transition that preserves the source record.
#[derive(Clone, PartialEq, Eq)]
pub struct ValidationFailure<R, E> {
    raw: RawRecord<R>,
    error: E,
}

impl<R, E> fmt::Debug for ValidationFailure<R, E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ValidationFailure")
            .field("source", &self.source())
            .field("raw_type", &std::any::type_name::<R>())
            .field("error_type", &std::any::type_name::<E>())
            .finish_non_exhaustive()
    }
}

impl<R, E> ValidationFailure<R, E> {
    #[must_use]
    pub const fn source(&self) -> SourceSpan {
        self.raw.source
    }

    #[must_use]
    pub const fn raw(&self) -> &R {
        &self.raw.value
    }

    #[must_use]
    pub const fn error(&self) -> &E {
        &self.error
    }

    #[must_use]
    pub fn into_parts(self) -> (RawRecord<R>, E) {
        (self.raw, self.error)
    }
}
