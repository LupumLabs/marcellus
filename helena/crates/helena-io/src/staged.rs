//! Two-phase artifact commit: stage a sibling blob, publish it last.
//!
//! A checkpoint publishes several files and their ordering is load-bearing: the
//! weights blob must be fully staged *before* the sidecar that names it, so a
//! reader that sees the sidecar always finds a complete blob beside it. This
//! module gives that ordering a type. [`stage_sibling`] writes the blob into a
//! uniquely-named temp file in the destination directory; the returned
//! [`StagedFile`] is renamed to its final name by [`StagedFile::commit`]. Dropping
//! it without committing unlinks the temp file, so an abandoned stage (an error
//! between staging and publishing) leaves no orphan behind.
//!
//! The sidecar's own write is *not* staged here — it stays a [`crate::write_atomic`]
//! so its publication is itself atomic; this type only sequences the blob before
//! it.

use std::fs::File;
use std::path::{Path, PathBuf};

use crate::IoError;
use crate::path::lone_filename;

/// A blob written into a sibling temp file, awaiting its final name.
///
/// Created by [`stage_sibling`]. Call [`commit`](StagedFile::commit) to rename it
/// into place; if it is dropped first, the temp file is removed. `commit` takes
/// `self` by value, so a staged file is published or discarded exactly once.
#[derive(Debug)]
pub struct StagedFile {
    /// Directory the temp file lives in (and where it will be published).
    dir: PathBuf,
    /// Current path of the staged temp file.
    temp: PathBuf,
    /// Set once the file is renamed away, to suppress drop-time cleanup.
    committed: bool,
}

impl StagedFile {
    /// Publish the staged file under `final_name` in its directory.
    ///
    /// `final_name` is validated with [`lone_filename`] (no separators, `..`, or
    /// absolutes), then the temp file is renamed onto `dir/final_name`, replacing
    /// any existing file there atomically (a same-directory `rename(2)`). Returns
    /// the published path.
    ///
    /// # Errors
    ///
    /// Returns [`IoError::UnsafePath`] if `final_name` escapes the directory, or
    /// [`IoError::Io`] if the rename fails (in which case the temp file is still
    /// cleaned up on drop).
    pub fn commit(mut self, final_name: &str) -> Result<PathBuf, IoError> {
        lone_filename(final_name)?;
        let dest = self.dir.join(final_name);
        std::fs::rename(&self.temp, &dest)?;
        self.committed = true;
        Ok(dest)
    }

    /// The current path of the staged temp file (before commit).
    pub fn path(&self) -> &Path {
        &self.temp
    }
}

impl Drop for StagedFile {
    fn drop(&mut self) {
        if !self.committed {
            // Best-effort cleanup; nothing actionable if the unlink fails (the
            // file may already be gone), so the error is intentionally ignored.
            let _ = std::fs::remove_file(&self.temp);
        }
    }
}

/// Stage a blob into a uniquely-named temp file in `dir`, ready to be committed.
///
/// A temp file named `{prefix}<random>` is created in `dir` (so its eventual
/// [`commit`](StagedFile::commit) is a same-directory rename), and `write` fills
/// it. `write` must write the complete contents and flush any buffering before it
/// returns; the file is `sync_all`'d afterward so the blob is durable before its
/// sidecar can point at it. On any failure the temp file is removed before
/// returning.
///
/// # Errors
///
/// Returns [`IoError::Io`] if the temp file cannot be created, `write` fails, or
/// the fsync fails.
pub fn stage_sibling(
    dir: impl AsRef<Path>,
    prefix: &str,
    write: impl FnOnce(&mut File) -> std::io::Result<()>,
) -> Result<StagedFile, IoError> {
    let dir = dir.as_ref();
    // Reserve a uniquely-named sibling temp file and keep it on disk under that
    // name; StagedFile owns its lifetime from here (cleanup on drop).
    let (mut file, temp) = tempfile::Builder::new()
        .prefix(prefix)
        .tempfile_in(dir)?
        .keep()
        .map_err(|err| IoError::Io(err.error))?;

    // Fill and fsync; on failure, unlink the reserved temp before surfacing.
    let staged = (|| {
        write(&mut file)?;
        file.sync_all()
    })();
    if let Err(err) = staged {
        let _ = std::fs::remove_file(&temp);
        return Err(IoError::Io(err));
    }

    Ok(StagedFile {
        dir: dir.to_path_buf(),
        temp,
        committed: false,
    })
}

#[cfg(test)]
mod tests {
    use std::io::Write;

    use super::*;

    /// Committing publishes the staged blob under its final name and leaves no
    /// temp file behind.
    #[test]
    fn commit_publishes_under_final_name() {
        let dir = tempfile::tempdir().unwrap();

        let staged = stage_sibling(dir.path(), "weights-", |f| f.write_all(b"payload")).unwrap();
        // Before commit the temp file exists but the final name does not.
        assert!(staged.path().exists());
        assert!(!dir.path().join("weights.bin").exists());

        let published = staged.commit("weights.bin").unwrap();

        assert_eq!(published, dir.path().join("weights.bin"));
        assert_eq!(std::fs::read(&published).unwrap(), b"payload");
        // Only the published file remains — the temp name is gone.
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
    }

    /// Dropping a staged file without committing removes the temp file.
    #[test]
    fn drop_without_commit_cleans_up() {
        let dir = tempfile::tempdir().unwrap();

        {
            let staged =
                stage_sibling(dir.path(), "weights-", |f| f.write_all(b"payload")).unwrap();
            assert!(staged.path().exists());
            // staged dropped here without commit.
        }

        assert_eq!(
            std::fs::read_dir(dir.path()).unwrap().count(),
            0,
            "an uncommitted stage must not leave an orphan temp file"
        );
    }

    /// Committing over an existing file replaces it atomically.
    #[test]
    fn commit_over_existing_replaces() {
        let dir = tempfile::tempdir().unwrap();
        let dest = dir.path().join("weights.bin");
        std::fs::write(&dest, b"old").unwrap();

        let staged = stage_sibling(dir.path(), "weights-", |f| f.write_all(b"new")).unwrap();
        let published = staged.commit("weights.bin").unwrap();

        assert_eq!(published, dest);
        assert_eq!(std::fs::read(&dest).unwrap(), b"new");
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
    }

    /// A failing `write` closure cleans up the reserved temp file.
    #[test]
    fn failed_stage_leaves_dir_clean() {
        let dir = tempfile::tempdir().unwrap();

        let err = stage_sibling(dir.path(), "weights-", |_f| {
            Err(std::io::Error::other("staging refused"))
        });
        assert!(matches!(err, Err(IoError::Io(_))));
        assert_eq!(
            std::fs::read_dir(dir.path()).unwrap().count(),
            0,
            "a failed stage must not leave a temp file"
        );
    }

    /// Committing under an escaping final name is refused.
    #[test]
    fn commit_rejects_escaping_final_name() {
        let dir = tempfile::tempdir().unwrap();
        let staged = stage_sibling(dir.path(), "weights-", |f| f.write_all(b"x")).unwrap();

        let err = staged.commit("../escape.bin");
        assert!(matches!(err, Err(IoError::UnsafePath(_))));
        // The staged file is dropped on the error path, cleaning the dir.
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 0);
    }
}
