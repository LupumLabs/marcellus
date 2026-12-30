//! Atomic writes: stage into a sibling temp file, then rename into place.
//!
//! Every durable artifact (WAV, checkpoint JSON, latent sidecar) goes through
//! [`write_atomic`], so a crash, full disk, or cancelled write can never leave a
//! *partial* file at the destination: a reader sees either the prior contents (or
//! no file) or the complete new file, never a truncated one. An in-place
//! `File::create` truncates the destination up front, which is exactly the
//! partial-write window this closes.
//!
//! The temp file is created in the destination's own directory so
//! [`NamedTempFile::persist`] is a same-filesystem `rename(2)` (atomic); a temp
//! under `$TMPDIR` could land on another filesystem and silently degrade to a
//! non-atomic copy. If staging fails, the `NamedTempFile` is dropped and unlinks
//! itself, so a failed write leaves no stray temp file behind (idempotent
//! cleanup).

use std::fs::File;
use std::path::Path;

use tempfile::NamedTempFile;

use crate::IoError;

/// Stage a write into a sibling temp file via `write`, fsync it, then atomically
/// rename it onto `path`.
///
/// `write` receives the staging file handle and must write the *complete*
/// contents, flushing any buffering it introduces, before it returns. The temp
/// file is `sync_all`'d before the rename so the bytes are durable on disk before
/// the rename makes them visible, closing the power-loss window as well as the
/// crash-during-write one. (Durability of the rename itself would additionally
/// need an fsync of the containing directory, which std does not expose
/// portably.)
///
/// Atomic replacement swaps the destination *inode*, so a symlink or hardlink at
/// `path` is replaced rather than written through. That is the intended semantics
/// of an atomic write (the reader never sees a half-updated file); only the
/// regular-file mode is aligned (on Unix the destination's existing mode is
/// preserved, else a fresh file is owner-only `0o600`) so the swap does not
/// silently change permissions.
///
/// # Errors
///
/// Returns [`IoError::Io`] if the temp file cannot be created, `write` fails, the
/// fsync fails, or the rename fails. Any error the caller's `write` closure
/// returns is propagated verbatim.
pub fn write_atomic(
    path: impl AsRef<Path>,
    write: impl FnOnce(&mut File) -> std::io::Result<()>,
) -> Result<(), IoError> {
    let path = path.as_ref();
    // Same directory keeps persist() a same-filesystem rename. A bare filename
    // (no parent, or an empty parent component) resolves to the current directory.
    let dir = match path.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };

    let mut tmp = NamedTempFile::new_in(dir)?;
    write(tmp.as_file_mut())?;
    align_mode(&tmp, path)?;
    tmp.as_file().sync_all()?;
    // PersistError carries the io::Error plus the temp file, which drops (and
    // unlinks) here on the error path.
    tmp.persist(path).map_err(|err| IoError::Io(err.error))?;
    Ok(())
}

/// Preserve an existing destination's Unix mode across the inode swap.
///
/// On overwrite the existing file's mode is reapplied to the staging file, so the
/// rename does not silently change an artifact's permissions. For a *new* file the
/// staging `0o600` is kept: emulating the `0o666 & ~umask` that `File::create`
/// would yield needs a racy process-global `umask` read, and broadening a new
/// artifact beyond owner-only would leak provenance identifiers and latent values
/// under a restrictive umask. Owner-only is the secure default (least privilege);
/// this is intentionally more restrictive than an in-place `File::create`.
#[cfg(unix)]
fn align_mode(tmp: &NamedTempFile, path: &Path) -> Result<(), IoError> {
    use std::fs::Permissions;
    use std::os::unix::fs::PermissionsExt;

    match std::fs::metadata(path) {
        Ok(meta) => tmp
            .as_file()
            .set_permissions(Permissions::from_mode(meta.permissions().mode() & 0o777))
            .map_err(IoError::Io),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(err) => Err(IoError::Io(err)),
    }
}

/// Non-Unix platforms manage file ACLs separately; the staging default stands.
#[cfg(not(unix))]
fn align_mode(_tmp: &NamedTempFile, _path: &Path) -> Result<(), IoError> {
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::io::Write;

    use super::*;

    /// After a successful write the destination holds the new bytes and no
    /// staging temp file lingers in the directory.
    #[test]
    fn persists_content_and_leaves_no_temp_file() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("out.bin");

        write_atomic(&path, |f| f.write_all(b"hello")).unwrap();

        assert_eq!(std::fs::read(&path).unwrap(), b"hello");
        assert_eq!(
            std::fs::read_dir(dir.path()).unwrap().count(),
            1,
            "only the destination should remain; no leftover temp file"
        );
    }

    /// A failed stage leaves the destination untouched and unlinks the temp file,
    /// so neither a partial destination nor a stray temp survives.
    #[test]
    fn failed_stage_leaves_destination_and_dir_clean() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("out.bin");
        std::fs::write(&path, b"original").unwrap();

        let err = write_atomic(&path, |_f| Err(std::io::Error::other("staging refused")));
        assert!(matches!(err, Err(IoError::Io(_))));

        assert_eq!(
            std::fs::read(&path).unwrap(),
            b"original",
            "a failed write must not disturb the existing file"
        );
        assert_eq!(
            std::fs::read_dir(dir.path()).unwrap().count(),
            1,
            "the temp file must be cleaned up on the error path"
        );
    }

    /// Persisting over an existing file replaces it atomically and cleanly.
    #[test]
    fn overwrites_existing_file() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("out.bin");

        write_atomic(&path, |f| f.write_all(b"v1")).unwrap();
        write_atomic(&path, |f| f.write_all(b"v2")).unwrap();

        assert_eq!(std::fs::read(&path).unwrap(), b"v2");
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
    }

    /// On Unix a new artifact is never group/world accessible (owner-only secure
    /// default), and overwriting preserves the destination's existing mode.
    #[cfg(unix)]
    #[test]
    fn aligns_unix_mode_for_new_and_existing_files() {
        use std::fs::Permissions;
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir().unwrap();

        let fresh = dir.path().join("fresh.bin");
        write_atomic(&fresh, |f| f.write_all(b"x")).unwrap();
        assert_eq!(
            std::fs::metadata(&fresh).unwrap().permissions().mode() & 0o077,
            0,
            "a new artifact must not be group/world accessible"
        );

        // Overwrite must preserve a deliberately broadened mode (0o644 here),
        // proving the inode swap does not silently re-restrict an existing file.
        let existing = dir.path().join("existing.bin");
        std::fs::write(&existing, b"old").unwrap();
        std::fs::set_permissions(&existing, Permissions::from_mode(0o644)).unwrap();
        write_atomic(&existing, |f| f.write_all(b"new")).unwrap();
        assert_eq!(
            std::fs::metadata(&existing).unwrap().permissions().mode() & 0o777,
            0o644,
            "overwriting should preserve the destination's existing mode"
        );
    }
}
