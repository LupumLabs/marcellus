use std::{
    ffi::OsStr,
    fs::{self, File},
    io::{self, BufWriter, ErrorKind, IntoInnerError},
    path::{self, Path, PathBuf},
};

use super::BUFFER;

#[cfg(test)]
mod tests;

/// Puts what `write` produces at `path`, all of it or nothing.
///
/// The bytes go to a new file beside the target, which takes the target's name
/// once they are on disk. On an error or a panic the new file is removed and the
/// target is as it was. A link at `path` is replaced, not followed.
///
/// Refuses the names that the new files take. Otherwise the file of one writer
/// could be the target of another, and the first would publish the wrong bytes.
pub(super) fn replace(
    path: &Path,
    write: impl FnOnce(&mut BufWriter<File>) -> io::Result<()>,
) -> io::Result<()> {
    let path = &target(path)?;
    let (mut temporary, file) = Temporary::beside(path, 10_000)?;
    fill(file, write)?;
    temporary.rename(path)
}

/// Puts what `write` produces at `path` if nothing is there yet, so that of many
/// writers one succeeds.
///
/// On an error or a panic the file is removed. If that fails too, the error says so.
/// A process that is killed can leave part of the file.
pub(super) fn create(
    path: &Path,
    write: impl FnOnce(&mut BufWriter<File>) -> io::Result<()>,
) -> io::Result<()> {
    let name = target(path)?;
    let file = File::create_new(&name)?;
    let mut new = Temporary { name, kept: false };
    let filled = fill(file, write);
    // Removed here and not in `drop`, which could not tell of a failure.
    new.kept = true;
    filled.map_err(|error| match fs::remove_file(&new.name) {
        Ok(()) => error,
        Err(left) => {
            let both = format!("{error}, and part of the file is left: {left}");
            io::Error::new(error.kind(), both)
        }
    })
}

/// Writes a file to the disk. Closes it too: some systems do not rename an open one.
fn fill(file: File, write: impl FnOnce(&mut BufWriter<File>) -> io::Result<()>) -> io::Result<()> {
    let mut out = BufWriter::with_capacity(BUFFER, file);
    write(&mut out)?;
    let file = out.into_inner().map_err(IntoInnerError::into_error)?;
    file.sync_all()
}

/// The absolute path of a file that we may write.
fn target(path: &Path) -> io::Result<PathBuf> {
    let refused = |reason| Err(io::Error::new(ErrorKind::InvalidInput, reason));
    // `file/` and `file/.` name a directory, but have the file name `file`. The
    // absolute path would lose the difference, and so the file.
    let whole = path.as_os_str().as_encoded_bytes();
    let name = path.file_name().map(OsStr::as_encoded_bytes);
    let Some(name) = name.filter(|name| whole.ends_with(name)) else {
        return refused("the path does not end in the name of a file");
    };
    if reserved(name) {
        return refused("names that begin with `~nav` are kept for temporary files");
    }
    // Once, as another thread may change the current directory while we write.
    path::absolute(path)
}

/// Whether a file system may take `name` for that of a [`Temporary`]. Some ignore
/// case, and some what follows the last letter.
pub(super) fn reserved(name: &[u8]) -> bool {
    let start = name.get(..PREFIX.len());
    start.is_some_and(|start| start.eq_ignore_ascii_case(PREFIX.as_bytes()))
}

/// With four digits and `.tmp` this makes a name that DOS could hold. A longer one
/// would get a second, shorter name on some file systems, which we could not refuse.
const PREFIX: &str = "~nav";

/// A file of our own, removed when dropped unless it is kept.
struct Temporary {
    name: PathBuf,
    kept: bool,
}

impl Temporary {
    /// With one of so many names, at most 10,000.
    fn beside(path: &Path, names: u16) -> io::Result<(Self, File)> {
        for number in 0..names {
            let name = path.with_file_name(format!("{PREFIX}{number:04}.tmp"));
            match File::create_new(&name) {
                // Another writer holds it, or a process that was killed left it.
                Err(taken) if taken.kind() == ErrorKind::AlreadyExists => {}
                file => {
                    let kept = false;
                    return file.map(|file| (Self { name, kept }, file));
                }
            }
        }
        let reason = "every name for a temporary file is taken";
        Err(io::Error::new(ErrorKind::AlreadyExists, reason))
    }

    /// From here on the old name is free, and another writer may take it.
    fn rename(&mut self, path: &Path) -> io::Result<()> {
        fs::rename(&self.name, path)?;
        self.kept = true;
        Ok(())
    }
}

impl Drop for Temporary {
    fn drop(&mut self) {
        if !self.kept {
            let _ = fs::remove_file(&self.name);
        }
    }
}
