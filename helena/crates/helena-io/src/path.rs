//! Path-confinement guards for artifact-referenced filenames.
//!
//! A sidecar that names a sibling blob (a checkpoint's `weights_file`) is a trust
//! boundary: the referenced name must stay *inside* the artifact directory. These
//! guards reject the two ways it can escape — a name that is not a single bare
//! filename ([`lone_filename`]: separators, `..`, an absolute path), and a name
//! that resolves through a symlink out of the directory ([`resolve_no_symlink`]).

use std::path::{Component, Path, PathBuf};

use crate::IoError;

/// Confirm `name` is a single bare filename, returning it unchanged.
///
/// Rejects anything that could escape a directory: an absolute path, a path
/// containing a separator, a `..` (or `.`) component, or an empty string. The one
/// accepted shape is exactly one [`Component::Normal`] — the same guard the
/// checkpoint sidecar applies to its `weights_file` before joining it to the
/// checkpoint directory.
///
/// # Errors
///
/// Returns [`IoError::UnsafePath`] if `name` is anything other than a lone
/// relative filename.
pub fn lone_filename(name: &str) -> Result<&str, IoError> {
    let mut components = Path::new(name).components();
    match (components.next(), components.next()) {
        (Some(Component::Normal(comp)), None) if comp == name => Ok(name),
        _ => Err(IoError::unsafe_path(format!(
            "path must be a single relative filename, got {name:?}"
        ))),
    }
}

/// Join `name` onto `dir` and return the path, refusing a symlink at the result.
///
/// `name` is first passed through [`lone_filename`], so it cannot itself escape
/// `dir`; the joined path is then checked with [`std::fs::symlink_metadata`] (which
/// does *not* follow the final component) and refused if that component is a
/// symlink. This is the generic core of a checkpoint's "resolve the sibling
/// weights blob but never follow it outside the directory" guard.
///
/// # Errors
///
/// Returns [`IoError::UnsafePath`] if `name` is not a lone filename or the joined
/// path is a symlink, or [`IoError::Io`] if the path cannot be `lstat`'d (e.g. it
/// does not exist).
pub fn resolve_no_symlink(dir: impl AsRef<Path>, name: &str) -> Result<PathBuf, IoError> {
    lone_filename(name)?;
    let path = dir.as_ref().join(name);
    if std::fs::symlink_metadata(&path)?.file_type().is_symlink() {
        return Err(IoError::unsafe_display(
            &path,
            "is a symlink; refusing to follow it outside the directory",
        ));
    }
    Ok(path)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A bare filename passes and is returned unchanged.
    #[test]
    fn accepts_lone_filename() {
        assert_eq!(lone_filename("weights.helmlp").unwrap(), "weights.helmlp");
    }

    /// A name with a path separator is rejected.
    #[test]
    fn rejects_separator() {
        assert!(matches!(
            lone_filename("sub/weights.helmlp"),
            Err(IoError::UnsafePath(_))
        ));
    }

    /// A parent-traversing name is rejected.
    #[test]
    fn rejects_parent_traversal() {
        assert!(matches!(
            lone_filename("../escape.helmlp"),
            Err(IoError::UnsafePath(_))
        ));
        // A bare `..` component too.
        assert!(matches!(lone_filename(".."), Err(IoError::UnsafePath(_))));
    }

    /// An absolute path is rejected.
    #[test]
    fn rejects_absolute() {
        assert!(matches!(
            lone_filename("/etc/passwd"),
            Err(IoError::UnsafePath(_))
        ));
    }

    /// An empty name is rejected.
    #[test]
    fn rejects_empty() {
        assert!(matches!(lone_filename(""), Err(IoError::UnsafePath(_))));
    }

    /// A regular sibling file resolves to its joined path.
    #[test]
    fn resolves_regular_file() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("weights.bin");
        std::fs::write(&path, b"w").unwrap();

        assert_eq!(resolve_no_symlink(dir.path(), "weights.bin").unwrap(), path);
    }

    /// `resolve_no_symlink` inherits `lone_filename`'s confinement.
    #[test]
    fn resolve_rejects_escaping_name() {
        let dir = tempfile::tempdir().unwrap();
        assert!(matches!(
            resolve_no_symlink(dir.path(), "../escape.bin"),
            Err(IoError::UnsafePath(_))
        ));
    }

    /// A symlink at the resolved path is refused rather than followed.
    #[cfg(unix)]
    #[test]
    fn resolve_rejects_symlink() {
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("real.bin");
        std::fs::write(&target, b"secret").unwrap();
        let link = dir.path().join("link.bin");
        std::os::unix::fs::symlink(&target, &link).unwrap();

        assert!(matches!(
            resolve_no_symlink(dir.path(), "link.bin"),
            Err(IoError::UnsafePath(_))
        ));
    }
}
