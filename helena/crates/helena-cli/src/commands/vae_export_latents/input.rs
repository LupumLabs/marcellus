use std::fs::{File, Metadata, OpenOptions};
use std::io::Read;
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use helena::{Error, Fingerprint, Result};

pub(super) struct BoundedInput {
    bytes: Vec<u8>,
    fingerprint: Fingerprint,
    file_identity: Option<FileIdentity>,
}

impl BoundedInput {
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub(super) fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }

    pub(super) fn len_u64(&self) -> u64 {
        u64::try_from(self.bytes.len()).expect("bounded input length fits u64")
    }

    pub(super) const fn fingerprint(&self) -> Fingerprint {
        self.fingerprint
    }

    pub(super) const fn file_identity(&self) -> Option<FileIdentity> {
        self.file_identity
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct FileIdentity {
    device: u64,
    inode: u64,
}

/// Open one regular file without following its final symlink and read bounded bytes.
pub(super) fn read_bounded_input(path: &Path, maximum: u64, label: &str) -> Result<BoundedInput> {
    let mut options = OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    options.custom_flags(libc::O_CLOEXEC | libc::O_NOFOLLOW | libc::O_NONBLOCK);
    let file = options.open(path)?;
    read_bounded_file(file, path, maximum, label)
}

fn read_bounded_file(
    mut file: File,
    display_path: &Path,
    maximum: u64,
    label: &str,
) -> Result<BoundedInput> {
    let before = file.metadata()?;
    validate_metadata(display_path, &before, maximum, label)?;

    let capacity = usize::try_from(before.len().min(maximum)).map_err(|_| {
        Error::validation(format!(
            "{label} {} length does not fit this platform",
            display_path.display()
        ))
    })?;
    let mut bytes = Vec::with_capacity(capacity);
    file.by_ref()
        .take(maximum.saturating_add(1))
        .read_to_end(&mut bytes)?;
    let after = file.metadata()?;
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > maximum {
        return Err(Error::validation(format!(
            "{label} {} exceeds the {maximum} byte limit",
            display_path.display()
        )));
    }
    if !same_file_state(&before, &after)
        || u64::try_from(bytes.len()).unwrap_or(u64::MAX) != before.len()
    {
        return Err(Error::validation(format!(
            "{label} {} changed while being read",
            display_path.display()
        )));
    }
    let fingerprint = helena::provenance::sha256_hex(&bytes).parse()?;
    Ok(BoundedInput {
        bytes,
        fingerprint,
        file_identity: file_identity(&before),
    })
}

#[cfg(unix)]
fn file_identity(metadata: &Metadata) -> Option<FileIdentity> {
    Some(FileIdentity {
        device: metadata.dev(),
        inode: metadata.ino(),
    })
}

#[cfg(not(unix))]
fn file_identity(_metadata: &Metadata) -> Option<FileIdentity> {
    None
}

fn validate_metadata(path: &Path, metadata: &Metadata, maximum: u64, label: &str) -> Result<()> {
    if !metadata.is_file() {
        return Err(Error::validation(format!(
            "{label} must be a regular file: {}",
            path.display()
        )));
    }
    if metadata.len() > maximum {
        return Err(Error::validation(format!(
            "{label} {} exceeds the {maximum} byte limit",
            path.display()
        )));
    }
    Ok(())
}

#[cfg(unix)]
fn same_file_state(before: &Metadata, after: &Metadata) -> bool {
    before.dev() == after.dev()
        && before.ino() == after.ino()
        && before.len() == after.len()
        && before.mtime() == after.mtime()
        && before.mtime_nsec() == after.mtime_nsec()
        && before.ctime() == after.ctime()
        && before.ctime_nsec() == after.ctime_nsec()
}

#[cfg(not(unix))]
fn same_file_state(before: &Metadata, after: &Metadata) -> bool {
    before.len() == after.len() && before.modified().ok() == after.modified().ok()
}

pub(super) struct AudioRoot {
    path: PathBuf,
    directory: helena_io::AnchoredDir,
}

impl AudioRoot {
    pub(super) fn open(path: &Path) -> Result<Self> {
        let directory = helena_io::AnchoredDir::open(path).map_err(io_error)?;
        Ok(Self {
            path: path.to_owned(),
            directory,
        })
    }

    pub(super) fn read_bounded(
        &self,
        relative: &str,
        maximum: u64,
        label: &str,
    ) -> Result<BoundedInput> {
        let file = self.directory.open_file(relative).map_err(io_error)?;
        read_bounded_file(file, &self.path.join(relative), maximum, label)
    }
}

fn io_error(error: helena_io::IoError) -> Error {
    match error {
        helena_io::IoError::Io(error) => Error::Io(error),
        other => Error::validation(other.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use std::fs::File;

    use super::*;

    #[test]
    fn exact_input_fingerprint_covers_read_bytes() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("evidence.json");
        std::fs::write(&path, b"{\"accepted\":true}\n").unwrap();

        let input = read_bounded_input(&path, 1024, "codec evidence").unwrap();

        assert_eq!(input.bytes(), b"{\"accepted\":true}\n");
        assert_eq!(
            input.fingerprint().to_string(),
            helena::provenance::sha256_hex(input.bytes())
        );
    }

    #[test]
    fn bounded_input_rejects_oversized_files() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("oversized");
        File::create(&path).unwrap().set_len(9).unwrap();

        let Err(error) = read_bounded_input(&path, 8, "test input") else {
            panic!("oversized input must be rejected");
        };

        assert!(error.to_string().contains("exceeds the 8 byte limit"));
    }

    #[cfg(unix)]
    #[test]
    fn bounded_input_rejects_final_symlinks() {
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("target");
        std::fs::write(&target, b"bytes").unwrap();
        let link = dir.path().join("link");
        std::os::unix::fs::symlink(target, &link).unwrap();

        assert!(read_bounded_input(&link, 8, "test input").is_err());
    }

    #[cfg(unix)]
    #[test]
    fn bounded_input_exposes_shared_hard_link_identity() {
        let dir = tempfile::tempdir().unwrap();
        let first = dir.path().join("first");
        let second = dir.path().join("second");
        std::fs::write(&first, b"bytes").unwrap();
        std::fs::hard_link(&first, &second).unwrap();

        let first = read_bounded_input(&first, 8, "test input").unwrap();
        let second = read_bounded_input(&second, 8, "test input").unwrap();

        assert_eq!(first.file_identity(), second.file_identity());
    }

    #[cfg(unix)]
    #[test]
    fn audio_root_rejects_a_symlink_escape() {
        let root = tempfile::tempdir().unwrap();
        let outside = tempfile::tempdir().unwrap();
        let target = outside.path().join("clip.wav");
        std::fs::write(&target, b"audio").unwrap();
        std::os::unix::fs::symlink(&target, root.path().join("escape.wav")).unwrap();
        let root = AudioRoot::open(root.path()).unwrap();

        assert!(root.read_bounded("escape.wav", 8, "audio").is_err());
    }
}
