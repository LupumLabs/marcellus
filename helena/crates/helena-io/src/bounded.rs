//! Bounded reads: never allocate a payload larger than a caller-supplied cap.
//!
//! Sidecar and artifact reloads are a trust boundary. A pathological or hostile
//! file must be rejected *before* its bytes are streamed into memory, not after.
//! [`read_bounded`] enforces a `max_bytes` ceiling, and [`read_json_bounded`]
//! layers deserialization on top; every caller supplies the cap that fits its own
//! format (a normalization statistic is tiny, a checkpoint sidecar larger).

use std::fs::File;
use std::io::Read;
use std::path::Path;

#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
use std::fs::Metadata;
#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
use std::os::unix::fs::MetadataExt as _;

use serde::de::DeserializeOwned;

use crate::IoError;

/// Read the whole file at `path`, refusing anything larger than `max_bytes`.
///
/// The metadata length is checked first, then the read is limited to
/// `max_bytes + 1` bytes. Symlinks and readable streams retain their historical
/// behavior. Use [`crate::AnchoredDir::read_bounded`] for descriptor-anchored,
/// no-follow traversal. Its before/after metadata comparison detects common
/// concurrent changes but is not an immutable filesystem snapshot.
///
/// # Errors
///
/// Returns [`IoError::TooLarge`] if the file exceeds `max_bytes`, or
/// [`IoError::Io`] if the file cannot be opened or read.
pub fn read_bounded(path: impl AsRef<Path>, max_bytes: u64) -> Result<Vec<u8>, IoError> {
    let file = File::open(path)?;
    if let Ok(metadata) = file.metadata()
        && metadata.len() > max_bytes
    {
        return Err(IoError::TooLarge {
            limit: max_bytes,
            actual: metadata.len(),
        });
    }
    read_stream_bounded(file, max_bytes)
}

#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
pub(crate) fn read_file_bounded(file: File, max_bytes: u64) -> Result<Vec<u8>, IoError> {
    read_file_bounded_after_metadata(file, max_bytes, || {})
}

#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
fn read_file_bounded_after_metadata(
    file: File,
    max_bytes: u64,
    after_metadata: impl FnOnce(),
) -> Result<Vec<u8>, IoError> {
    let before = file.metadata()?;
    if !before.is_file() {
        return Err(IoError::NotRegularFile);
    }
    if before.len() > max_bytes {
        return Err(IoError::TooLarge {
            limit: max_bytes,
            actual: before.len(),
        });
    }
    after_metadata();

    let (file, bytes, read) = read_bounded_bytes(file, max_bytes)?;
    let after = file.metadata()?;
    if !same_file_state(&before, &after) || u64::try_from(read).unwrap_or(u64::MAX) != before.len()
    {
        return Err(IoError::ChangedWhileReading);
    }
    Ok(bytes)
}

fn read_stream_bounded(file: File, max_bytes: u64) -> Result<Vec<u8>, IoError> {
    let (_, bytes, _) = read_bounded_bytes(file, max_bytes)?;
    Ok(bytes)
}

fn read_bounded_bytes(mut file: File, max_bytes: u64) -> Result<(File, Vec<u8>, usize), IoError> {
    let mut bytes = Vec::new();
    let read = file
        .by_ref()
        .take(max_bytes.saturating_add(1))
        .read_to_end(&mut bytes)?;
    if read as u64 > max_bytes {
        return Err(IoError::TooLarge {
            limit: max_bytes,
            actual: read as u64,
        });
    }
    Ok((file, bytes, read))
}

#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
fn same_file_state(before: &Metadata, after: &Metadata) -> bool {
    before.dev() == after.dev()
        && before.ino() == after.ino()
        && before.len() == after.len()
        && before.mtime() == after.mtime()
        && before.mtime_nsec() == after.mtime_nsec()
        && before.ctime() == after.ctime()
        && before.ctime_nsec() == after.ctime_nsec()
}

/// Read and JSON-deserialize the file at `path`, bounded to `max_bytes`.
///
/// The read is [`read_bounded`], so only an in-bounds payload is buffered.
/// Deserialization then runs on those bytes. Pair this with the deserialized
/// type's own validation (`#[serde(try_from)]` or a post-read `validate` call)
/// to complete the reload trust boundary.
///
/// # Errors
///
/// Returns the corresponding [`read_bounded`] error or [`IoError::Json`] if the
/// bytes are not valid JSON for `T`.
pub fn read_json_bounded<T: DeserializeOwned>(
    path: impl AsRef<Path>,
    max_bytes: u64,
) -> Result<T, IoError> {
    let bytes = read_bounded(path, max_bytes)?;
    Ok(serde_json::from_slice(&bytes)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A file at or under the cap reads back byte-for-byte.
    #[test]
    fn reads_file_within_limit() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("in.bin");
        std::fs::write(&path, b"hello world").unwrap();

        assert_eq!(read_bounded(&path, 1 << 20).unwrap(), b"hello world");
        // Exactly-at-limit is allowed (11 bytes, cap 11).
        assert_eq!(read_bounded(&path, 11).unwrap(), b"hello world");
    }

    /// A file one byte over the cap is refused as `TooLarge` and never allocated.
    #[test]
    fn rejects_file_over_limit() {
        // A sparse file just past the cap exercises the guard without writing the
        // bytes to disk.
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("big.bin");
        let cap: u64 = 64 << 10;
        std::fs::File::create(&path)
            .unwrap()
            .set_len(cap + 1)
            .unwrap();

        let err = read_bounded(&path, cap);
        assert!(matches!(
            err,
            Err(IoError::TooLarge {
                limit,
                actual
            }) if limit == cap && actual == cap + 1
        ));
    }

    #[cfg(unix)]
    #[test]
    fn public_read_preserves_symlink_compatibility() {
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("target");
        let link = dir.path().join("link");
        std::fs::write(&target, b"payload").unwrap();
        std::os::unix::fs::symlink(&target, &link).unwrap();

        assert_eq!(read_bounded(link, 7).unwrap(), b"payload");
    }

    #[test]
    #[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
    fn bounded_file_read_rejects_observed_mutation_after_metadata() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("input");
        std::fs::write(&path, b"old").unwrap();
        let file = File::open(&path).unwrap();

        let error = read_file_bounded_after_metadata(file, 16, || {
            std::fs::write(&path, b"changed").unwrap();
        });

        assert!(matches!(error, Err(IoError::ChangedWhileReading)));
    }

    /// `read_json_bounded` deserializes an in-bounds JSON payload.
    #[test]
    fn json_reads_within_limit() {
        #[derive(serde::Deserialize, Debug, PartialEq)]
        struct Doc {
            n: u32,
        }

        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("doc.json");
        std::fs::write(&path, br#"{"n": 7}"#).unwrap();

        let doc: Doc = read_json_bounded(&path, 1 << 20).unwrap();
        assert_eq!(doc, Doc { n: 7 });
    }

    /// Malformed JSON surfaces as an [`IoError::Json`], not a panic.
    #[test]
    fn json_rejects_malformed_payload() {
        #[derive(serde::Deserialize, Debug)]
        struct Doc {
            #[allow(dead_code)]
            n: u32,
        }

        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("doc.json");
        std::fs::write(&path, b"{ not valid json").unwrap();

        let err = read_json_bounded::<Doc>(&path, 1 << 20);
        assert!(matches!(err, Err(IoError::Json(_))));
    }

    /// An oversized JSON file is rejected by the byte cap before deserialization.
    #[test]
    fn json_rejects_file_over_limit() {
        #[derive(serde::Deserialize, Debug)]
        struct Doc {
            #[allow(dead_code)]
            n: u32,
        }

        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("doc.json");
        let cap: u64 = 16 << 10;
        std::fs::File::create(&path)
            .unwrap()
            .set_len(cap + 1)
            .unwrap();

        let err = read_json_bounded::<Doc>(&path, cap);
        assert!(matches!(err, Err(IoError::TooLarge { .. })));
    }
}
