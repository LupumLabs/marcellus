//! Persisting a fitted [`LatentNorm`] as a standalone artifact.
//!
//! The "fit stats" stage (the gradient-flow brief `DOCS-6`'s single-pass,
//! once-per-codec/dataset normalization fit) produces a [`LatentNorm`] that
//! defines the prior's target space. It is persisted beside the encoded dataset
//! so a later training run standardizes its targets against the exact same
//! statistics (NFR-010). The on-disk form is the type's own JSON (per-dimension
//! `mean` / `std`), which revalidates on reload via the construction invariant,
//! so a degenerate or tampered statistic cannot enter an apply path.
//!
//! [`LatentNorm`] is *fitted by construction* (refoundation A5): these are thin
//! [`helena_io`]-backed persistence wrappers around its validated serde.

use std::io::Write;
use std::path::Path;

use helena::{Error, LatentNorm, Result};

/// Cap on a normalization artifact read; a per-dimension `mean`/`std` pair is
/// tiny, so this only bounds a pathological or non-terminating file.
const MAX_NORMALIZATION_BYTES: u64 = 16 << 20;

/// Serialize a fitted [`LatentNorm`] to a pretty-printed JSON artifact,
/// mirroring [`crate::write_latent`].
///
/// A [`LatentNorm`] is valid by construction (private fields, validated
/// constructor and deserialization), so there is no pre-write validation to run:
/// any value reaching here already round-trips.
///
/// Written atomically via [`helena_io::write_atomic`]: staged into a sibling
/// temp file and renamed into place, so a crash never leaves a half-written
/// artifact and a symlink at `path` is replaced rather than written through.
pub fn write_normalization(normalization: &LatentNorm, path: impl AsRef<Path>) -> Result<()> {
    let bytes = serde_json::to_vec_pretty(normalization)?;
    helena_io::write_atomic(path, |file| file.write_all(&bytes)).map_err(io_err)
}

/// Reload a fitted [`LatentNorm`] written by [`write_normalization`], mirroring
/// [`crate::read_latent`].
///
/// Bounded via [`helena_io::read_json_bounded`]: at most
/// `MAX_NORMALIZATION_BYTES` are read, so an oversized or non-terminating file
/// cannot exhaust memory. Deserialization routes through the type's validated
/// `TryFrom` mirror (private fields, construct-time invariant), so a degenerate
/// or tampered statistic is rejected here at the reload boundary rather than at
/// an apply site.
pub fn read_normalization(path: impl AsRef<Path>) -> Result<LatentNorm> {
    helena_io::read_json_bounded(path, MAX_NORMALIZATION_BYTES).map_err(io_err)
}

/// Lift a rim [`helena_io::IoError`] into the workspace [`Error`], preserving the
/// structured `Io`/`Json` variants and naming a bounded-read or path rejection.
fn io_err(err: helena_io::IoError) -> Error {
    match err {
        helena_io::IoError::Io(e) => Error::Io(e),
        helena_io::IoError::Json(e) => Error::Json(e),
        other => Error::validation(other.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use helena::FrameSeq;

    fn norm() -> LatentNorm {
        LatentNorm::new(vec![0.5, -1.0], vec![2.0, 0.25], LatentNorm::DEFAULT_EPS).unwrap()
    }

    #[test]
    fn writes_artifact_that_reloads_to_an_equal_normalization() {
        let norm = norm();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("normalization.json");

        write_normalization(&norm, &path).unwrap();

        assert_eq!(read_normalization(&path).unwrap(), norm);

        // The staged temp file was renamed away, leaving only the destination.
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
    }

    #[test]
    fn read_normalization_rejects_a_degenerate_statistic() {
        // A non-positive std must not pass the construct-time invariant on
        // reload.
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("normalization.json");
        std::fs::write(&path, r#"{"mean":[0.0],"std":[0.0]}"#).unwrap();

        assert!(read_normalization(&path).is_err());
    }

    #[test]
    fn read_normalization_rejects_an_oversized_artifact() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("normalization.json");
        std::fs::File::create(&path)
            .unwrap()
            .set_len(MAX_NORMALIZATION_BYTES + 1)
            .unwrap();

        assert!(read_normalization(&path).is_err());
    }

    #[test]
    fn reloaded_artifact_standardizes_identically() {
        let norm =
            LatentNorm::new(vec![1.0, 2.0], vec![0.5, 4.0], LatentNorm::DEFAULT_EPS).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("normalization.json");
        write_normalization(&norm, &path).unwrap();

        let back = read_normalization(&path).unwrap();
        let seq = FrameSeq::new(2, 2, vec![1.0, 2.0, 3.0, 4.0]).unwrap();
        assert_eq!(
            back.standardize(&seq).unwrap(),
            norm.standardize(&seq).unwrap()
        );
    }
}
