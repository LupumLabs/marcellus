//! Scientific field export, trajectory checkpoints and atomic file publication.
//!
//! Use [`write_vti`] and [`PvdSeries`] for ParaView output and [`checkpoint`] for restarts.
//! File writers stage a unique sibling, flush with `sync_all` and rename atomically.
//!
//! Names starting with `.mhd.tmp.` (ASCII case insensitive) are reserved for staging.
//! Only missing targets and regular files may be published in a caller-controlled
//! directory. Symbolic links and special files are refused before staging.
//! Replacing one hard link leaves other names and open handles on the old file.
//! On Unix new files are owner-private. Replacement retains a regular file's ordinary
//! permission bits, without copying ownership, special bits or ACLs.
//!
//! A failure before rename leaves the destination unchanged. On filesystems such
//! as NFS a rename may take effect even when it reports failure. After
//! [`IoError::Rename`], check the destination before retrying. Staging cleanup is
//! best effort. On non-Unix targets an uncertain rename can leave a staging file.
//! The parent directory is not synced for crash durability.

use std::{
    fs::{self, OpenOptions},
    hash::{BuildHasher, RandomState},
    io::Write,
    path::{Component, Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};

use thiserror::Error;

use crate::hall_ct::HallCtError;

pub mod checkpoint;
mod vtk;

pub use vtk::{
    PvdSeries, VtiEncoding, VtiField, VtiGrid, encode_vti, write_coupled_hall_vti,
    write_hall_ct_vti, write_owned_mhd_vti, write_periodic_mhd_vti, write_vti,
};

#[cfg(test)]
mod tests;

const STAGING_PREFIX: &str = ".mhd.tmp.";
static ATOMIC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Domain errors for field export, series indexing, and atomic file persistence.
#[derive(Debug, Error)]
#[non_exhaustive]
pub enum IoError {
    /// Grid extent on `axis` was zero.
    #[error("grid extent on axis {axis} must be nonzero")]
    EmptyExtent {
        /// Zero-based axis index (`0 = x`, `1 = y`, `2 = z`).
        axis: usize,
    },
    /// Grid extent on `axis` exceeded the signed 32-bit VTK `ImageData` extent/point limit.
    #[error(
        "grid extent {extent} on axis {axis} exceeds VTK signed 32-bit ImageData point-extent limit"
    )]
    ExtentExceedsVtkLimit {
        /// Zero-based axis index (`0 = x`, `1 = y`, `2 = z`).
        axis: usize,
        /// Supplied cell extent.
        extent: usize,
    },
    /// Grid spacing on `axis` was non-finite or non-positive.
    #[error("grid spacing on axis {axis} must be finite and strictly positive")]
    InvalidSpacing {
        /// Zero-based axis index (`0 = x`, `1 = y`, `2 = z`).
        axis: usize,
    },
    /// Grid origin coordinate on `axis` was non-finite.
    #[error("grid origin on axis {axis} must be finite")]
    InvalidOrigin {
        /// Zero-based axis index (`0 = x`, `1 = y`, `2 = z`).
        axis: usize,
    },
    /// The upper physical endpoint is not representable in binary64.
    #[error("grid upper endpoint on axis {axis} must be finite")]
    NonFiniteEndpoint {
        /// Zero-based axis index.
        axis: usize,
    },
    /// Cell count `nx * ny * nz` overflowed `usize`.
    #[error("grid cell count overflows host address space")]
    CellCountOverflow,
    /// The point lattice cannot be indexed by a signed 64-bit VTK identifier.
    #[error("grid point count exceeds the VTK 64-bit index limit")]
    PointCountOverflow,
    /// A field slice length did not match the grid's cell or face count.
    #[error("field '{name}' expected {expected} entries, received {actual}")]
    FieldLengthMismatch {
        /// Field name.
        name: String,
        /// Expected element count.
        expected: usize,
        /// Supplied element count.
        actual: usize,
    },
    /// A VTI field name was empty, overly long, or contained disallowed characters.
    #[error("invalid VTI field name '{name}'")]
    InvalidFieldName {
        /// First 128 bytes of the rejected name, truncated to a character boundary.
        name: String,
    },
    /// Two fields in the same VTI file shared an identical name.
    #[error("duplicate VTI field name '{name}'")]
    DuplicateFieldName {
        /// Repeated field name.
        name: String,
    },
    /// A field contained `NaN` or an infinite value.
    #[error("non-finite value in field '{field}' at index {index}")]
    NonFiniteValue {
        /// Field name.
        field: String,
        /// Flat element index (or component-flattened index for vector fields).
        index: usize,
    },
    /// A VTI binary array exceeded the 32-bit VTK `UInt32` header length limit.
    #[error("binary VTI payload of {bytes} bytes exceeds 32-bit VTK UInt32 header limit")]
    BinaryPayloadTooLarge {
        /// Required raw byte count.
        bytes: usize,
    },
    /// A PVD collection timestep was non-finite.
    #[error("PVD timestep must be finite")]
    InvalidTimestep,
    /// A PVD collection timestep decreased relative to the previous entry.
    #[error("PVD timestep {next} precedes previous timestep {previous}")]
    NonMonotoneTimestep {
        /// Previous recorded timestep.
        previous: f64,
        /// Newly supplied timestep.
        next: f64,
    },
    /// A PVD entry path was empty, absolute, contained traversal, or used invalid characters.
    #[error("invalid relative PVD dataset path '{path}'")]
    InvalidRelativePath {
        /// First 1024 bytes of the rejected path, truncated to a character boundary.
        path: String,
    },
    /// The target is non-regular, unnamed, or in the reserved staging namespace.
    #[error("target path must name a regular file outside the .mhd.tmp. namespace")]
    InvalidTargetPath,
    /// Could not reserve memory for encoded output buffers.
    #[error("failed to allocate I/O buffer")]
    Allocation,
    /// Underlying Hall-CT diagnostic extraction failed.
    #[error(transparent)]
    HallCt(#[from] HallCtError),
    /// Underlying filesystem error.
    #[error(transparent)]
    Filesystem(#[from] std::io::Error),
    /// The final rename reported an error. Publication may have taken effect.
    #[error("rename reported {0}, check the destination before retrying")]
    Rename(#[source] std::io::Error),
}

fn reserve_stage(parent: &Path) -> Result<(PathBuf, fs::File), IoError> {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    options.mode(0o600);
    let pid = std::process::id();
    // PIDs and counters can coincide across hosts sharing the directory.
    let salt = RandomState::new().hash_one(pid);
    for _ in 0..64 {
        let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!("{STAGING_PREFIX}{pid}.{salt:016x}.{seq}"));
        match options.open(&candidate) {
            Ok(file) => return Ok((candidate, file)),
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(err) => return Err(IoError::Filesystem(err)),
        }
    }
    Err(IoError::Filesystem(std::io::Error::new(
        std::io::ErrorKind::AlreadyExists,
        "exhausted unique temporary file attempts",
    )))
}

fn write_atomic(path: &Path, bytes: &[u8]) -> Result<(), IoError> {
    publish(
        path,
        |file| file.write_all(bytes),
        |stage, target| fs::rename(stage, target),
    )
}

fn publish(
    path: &Path,
    write: impl FnOnce(&mut fs::File) -> std::io::Result<()>,
    rename: impl FnOnce(&Path, &Path) -> std::io::Result<()>,
) -> Result<(), IoError> {
    let Some(Component::Normal(name)) = path.components().next_back() else {
        return Err(IoError::InvalidTargetPath);
    };
    // Components elide terminal separators and dot components. Require a literal file name.
    if !path
        .as_os_str()
        .as_encoded_bytes()
        .ends_with(name.as_encoded_bytes())
    {
        return Err(IoError::InvalidTargetPath);
    }
    // No writer may publish over a second writer's uncommitted bytes.
    if name
        .as_encoded_bytes()
        .get(..STAGING_PREFIX.len())
        .is_some_and(|prefix| prefix.eq_ignore_ascii_case(STAGING_PREFIX.as_bytes()))
    {
        return Err(IoError::InvalidTargetPath);
    }
    let parent = match path.parent() {
        Some(dir) if !dir.as_os_str().is_empty() => dir,
        _ => Path::new("."),
    };
    let permissions = match path.symlink_metadata() {
        Ok(meta) if meta.is_file() => Some(meta.permissions()),
        Ok(_) => return Err(IoError::InvalidTargetPath),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => None,
        Err(err) => return Err(IoError::Filesystem(err)),
    };
    let (tmp_path, mut file) = reserve_stage(parent)?;
    let prepared = (|| -> std::io::Result<()> {
        write(&mut file)?;
        if let Some(mode) = permissions {
            #[cfg(unix)]
            let mode = fs::Permissions::from_mode(mode.mode() & 0o777);
            file.set_permissions(mode)?;
        }
        file.sync_all()
    })();
    if let Err(error) = prepared {
        drop(file);
        let _ = fs::remove_file(&tmp_path);
        return Err(IoError::Filesystem(error));
    }

    #[cfg(not(unix))]
    drop(file);
    if let Err(error) = rename(&tmp_path, path) {
        // A lost acknowledgment can leave a different writer at this path.
        // Keep the original inode alive while checking for an uncommitted stage.
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            if let (Ok(ours), Ok(named)) = (file.metadata(), tmp_path.symlink_metadata())
                && (ours.dev(), ours.ino()) == (named.dev(), named.ino())
            {
                let _ = fs::remove_file(&tmp_path);
            }
        }
        return Err(IoError::Rename(error));
    }
    Ok(())
}
