//! The durability vocabulary's error taxonomy.

use std::path::PathBuf;

/// Failure of a rim I/O operation.
///
/// Outer crates wrap this with `#[from]` (the refoundation's `error` doctrine):
/// the `#[from]` on [`IoError::Io`] and [`IoError::Json`] lets `?` lift a bare
/// [`std::io::Error`] or [`serde_json::Error`] into an `IoError` inside this
/// crate. The other variants preserve structured trust-boundary rejections that
/// a bare `io::Error` would flatten into an opaque string.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum IoError {
    /// An underlying filesystem operation failed.
    #[error("i/o error: {0}")]
    Io(#[from] std::io::Error),

    /// A JSON payload failed to serialize or deserialize.
    #[error("json error: {0}")]
    Json(#[from] serde_json::Error),

    /// A bounded read hit a file larger than its caller-supplied cap.
    ///
    /// `actual` is the smallest observed size that already exceeds `limit`; the
    /// read is refused before the payload is allocated, so `actual` is not a
    /// full byte count of an over-cap file (see [`crate::read_bounded`]).
    #[error("file is {actual} bytes, exceeding the maximum of {limit}")]
    TooLarge {
        /// The caller-supplied upper bound, in bytes.
        limit: u64,
        /// An observed size known to exceed `limit`, in bytes.
        actual: u64,
    },

    /// A bounded input handle did not identify a regular file.
    #[error("bounded input is not a regular file")]
    NotRegularFile,

    /// A bounded input was observed changing identity or contents during one read.
    #[error("bounded input changed while being read")]
    ChangedWhileReading,

    /// A directory is not owned by the process's effective user.
    #[error("directory is not owned by the effective user")]
    DirectoryNotOwned,

    /// A directory grants write access through group or other mode bits.
    #[error("directory is writable by group or other principals")]
    DirectoryWritableByOthers,

    /// A directory carries an extended ACL outside the owner-only policy.
    #[error("directory has an extended ACL")]
    DirectoryHasExtendedAcl,

    /// A staged pathname no longer identifies the entry created through its capability.
    #[error("staged entry changed before publication")]
    ChangedBeforePublication,

    /// Bounded directory synchronization or cleanup exhausted its traversal budget.
    #[error("directory traversal limit exceeded: {0}")]
    TraversalLimitExceeded(&'static str),

    /// A path failed a confinement guard: it escaped its directory (a separator,
    /// `..`, or an absolute path) or resolved through a symlink.
    #[error("unsafe path: {0}")]
    UnsafePath(String),
}

/// Failure while atomically writing a previously absent file.
#[derive(Debug, thiserror::Error)]
pub enum AtomicWriteError<E> {
    /// The filesystem capability or publication step failed.
    #[error(transparent)]
    Storage(#[from] IoError),

    /// The caller-supplied writer failed before publication.
    #[error("staged writer failed: {0}")]
    Writer(E),
}

/// Failure before or after a staged-directory namespace mutation.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum NamespaceMutationError {
    /// The namespace was not changed.
    #[error(transparent)]
    BeforeMutation(#[from] IoError),

    /// A multi-entry cleanup changed the namespace before failing.
    #[error("namespace cleanup partially completed: {0}")]
    PartiallyMutated(#[source] IoError),

    /// The namespace changed, but its crash durability could not be confirmed.
    #[error("namespace mutation completed but directory synchronization failed: {0}")]
    DurabilityUncertain(#[source] IoError),
}

impl IoError {
    /// Build an [`IoError::UnsafePath`] naming the rejected path.
    pub(crate) fn unsafe_path(reason: impl Into<String>) -> Self {
        IoError::UnsafePath(reason.into())
    }

    /// Build an [`IoError::UnsafePath`] rejecting `path` for the stated reason.
    pub(crate) fn unsafe_display(path: &std::path::Path, reason: &str) -> Self {
        IoError::UnsafePath(format!("{}: {reason}", path.display()))
    }
}

/// Convenience for callers that want to name a rejected path directly.
impl From<PathBuf> for IoError {
    fn from(path: PathBuf) -> Self {
        IoError::UnsafePath(path.display().to_string())
    }
}
