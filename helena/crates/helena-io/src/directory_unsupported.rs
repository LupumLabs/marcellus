//! Unsupported-platform form of the directory capability.

use std::fs::File;
use std::io::{self, Write};
use std::marker::PhantomData;
use std::path::Path;

use crate::{AtomicWriteError, IoError, NamespaceMutationError};

/// A descriptor-relative directory capability unavailable on this target.
///
/// Construction fails with [`std::io::ErrorKind::Unsupported`]. Keeping the
/// type present lets cross-platform callers fail at runtime without weakening
/// the capability contract or breaking target compilation.
#[derive(Debug)]
pub struct AnchoredDir {
    _private: (),
}

/// Unavailable owner-exclusive directory capability for this target.
#[derive(Debug)]
pub struct OwnerExclusiveDir {
    directory: AnchoredDir,
}

/// Unavailable staged directory capability for this target.
#[derive(Debug)]
pub struct StagedDir {
    _private: (),
}

/// Unavailable staged subdirectory capability for this target.
#[derive(Debug)]
pub struct StagedSubdir<'stage> {
    _stage: PhantomData<&'stage mut StagedDir>,
}

/// Unavailable write-only staged-file view for this target.
#[derive(Debug)]
pub struct AtomicFileWriter<'file> {
    _file: PhantomData<&'file mut File>,
}

impl Write for AtomicFileWriter<'_> {
    fn write(&mut self, _buffer: &[u8]) -> io::Result<usize> {
        Err(unsupported_io())
    }

    fn flush(&mut self) -> io::Result<()> {
        Err(unsupported_io())
    }
}

impl AnchoredDir {
    /// Reject construction on platforms without the required directory API.
    pub fn open(_path: impl AsRef<Path>) -> Result<Self, IoError> {
        Err(unsupported())
    }

    /// Reject descriptor-relative file opening on unsupported platforms.
    pub fn open_file(&self, _relative: impl AsRef<Path>) -> Result<File, IoError> {
        Err(unsupported())
    }

    /// Reject descriptor-relative bounded reads on unsupported platforms.
    pub fn read_bounded(
        &self,
        _relative: impl AsRef<Path>,
        _maximum: u64,
    ) -> Result<Vec<u8>, IoError> {
        Err(unsupported())
    }

    /// Reject conversion to a mutation capability on unsupported platforms.
    pub fn into_owner_exclusive(self) -> Result<OwnerExclusiveDir, IoError> {
        Err(unsupported())
    }

    /// Reject directory synchronization on unsupported platforms.
    pub fn sync(&self) -> Result<(), IoError> {
        Err(unsupported())
    }
}

impl OwnerExclusiveDir {
    /// Reject owner-exclusive construction on unsupported platforms.
    pub fn open(_path: impl AsRef<Path>) -> Result<Self, IoError> {
        Err(unsupported())
    }

    /// Borrow this unavailable capability's read-only directory view.
    pub const fn as_anchored(&self) -> &AnchoredDir {
        &self.directory
    }

    /// Reject descriptor-relative bounded reads on unsupported platforms.
    pub fn read_bounded(
        &self,
        _relative: impl AsRef<Path>,
        _maximum: u64,
    ) -> Result<Vec<u8>, IoError> {
        Err(unsupported())
    }

    /// Reject descriptor-relative directory creation on unsupported platforms.
    pub fn create_dir(&self, _relative: impl AsRef<Path>) -> Result<Self, IoError> {
        Err(unsupported())
    }

    /// Reject private staging-directory creation on unsupported platforms.
    pub fn create_staging_dir(&self, _prefix: &str) -> Result<StagedDir, IoError> {
        Err(unsupported())
    }

    /// Reject descriptor-relative atomic publication on unsupported platforms.
    pub fn write_new_atomic<T, E>(
        &self,
        _relative: impl AsRef<Path>,
        _write: impl FnOnce(&mut AtomicFileWriter<'_>) -> Result<T, E>,
    ) -> Result<T, AtomicWriteError<E>> {
        Err(unsupported().into())
    }

    /// Reject descriptor-relative atomic replacement on unsupported platforms.
    pub fn write_replace_atomic<T, E>(
        &self,
        _relative: impl AsRef<Path>,
        _write: impl FnOnce(&mut AtomicFileWriter<'_>) -> Result<T, E>,
    ) -> Result<T, AtomicWriteError<E>> {
        Err(unsupported().into())
    }

    /// Reject directory synchronization on unsupported platforms.
    pub fn sync(&self) -> Result<(), IoError> {
        Err(unsupported())
    }

    /// Reject descriptor-relative file removal on unsupported platforms.
    pub fn remove_file(&self, _relative: impl AsRef<Path>) -> Result<(), IoError> {
        Err(unsupported())
    }

    /// Reject descriptor-relative directory removal on unsupported platforms.
    pub fn remove_dir(&self, _relative: impl AsRef<Path>) -> Result<(), IoError> {
        Err(unsupported())
    }
}

impl StagedDir {
    /// Reject staged-root atomic publication on unsupported platforms.
    pub fn write_new_atomic<T, E>(
        &mut self,
        _relative: impl AsRef<Path>,
        _write: impl FnOnce(&mut AtomicFileWriter<'_>) -> Result<T, E>,
    ) -> Result<T, AtomicWriteError<E>> {
        Err(unsupported().into())
    }

    /// Reject staged child creation on unsupported platforms.
    pub fn create_dir(&mut self, _relative: impl AsRef<Path>) -> Result<StagedSubdir<'_>, IoError> {
        Err(unsupported())
    }

    /// Reject staged-directory publication on unsupported platforms.
    pub fn publish_new(self, _destination: impl AsRef<Path>) -> Result<(), NamespaceMutationError> {
        Err(unsupported().into())
    }

    /// Reject staged-directory cleanup on unsupported platforms.
    pub fn discard(self) -> Result<(), NamespaceMutationError> {
        Err(unsupported().into())
    }
}

impl StagedSubdir<'_> {
    /// Reject staged-subdirectory atomic publication on unsupported platforms.
    pub fn write_new_atomic<T, E>(
        &mut self,
        _relative: impl AsRef<Path>,
        _write: impl FnOnce(&mut AtomicFileWriter<'_>) -> Result<T, E>,
    ) -> Result<T, AtomicWriteError<E>> {
        Err(unsupported().into())
    }

    /// Reject staged descendant creation on unsupported platforms.
    pub fn create_dir(&mut self, _relative: impl AsRef<Path>) -> Result<StagedSubdir<'_>, IoError> {
        Err(unsupported())
    }
}

fn unsupported() -> IoError {
    IoError::Io(unsupported_io())
}

fn unsupported_io() -> std::io::Error {
    std::io::Error::new(
        std::io::ErrorKind::Unsupported,
        "descriptor-relative directory capabilities require macOS, Linux, or Android",
    )
}
