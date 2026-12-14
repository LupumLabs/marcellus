use super::rebound;
use std::{
    ffi::{CStr, CString},
    fs::{DirBuilder, File},
    io::{self, ErrorKind},
    mem::MaybeUninit,
    os::{
        fd::{AsRawFd, FromRawFd},
        unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
    },
    path::Path,
};

const OPEN_FLAGS: libc::c_int =
    libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK | libc::O_NOCTTY;
const DIRECTORY_FLAGS: libc::c_int = libc::O_RDONLY | libc::O_DIRECTORY | OPEN_FLAGS;

#[derive(PartialEq, Eq)]
pub(super) struct Identity(u64, u64);

pub(super) fn identity(file: &File) -> io::Result<Identity> {
    let metadata = file.metadata()?;
    Ok(Identity(metadata.dev(), metadata.ino()))
}

fn leaf(name: &str) -> io::Result<CString> {
    if name.is_empty() || matches!(name, "." | "..") || name.contains('/') {
        return Err(io::Error::new(
            ErrorKind::InvalidInput,
            "decay publication needs a single file name",
        ));
    }
    CString::new(name).map_err(|error| io::Error::new(ErrorKind::InvalidInput, error))
}

fn open_at(parent: &File, name: &CStr, flags: libc::c_int, mode: libc::mode_t) -> io::Result<File> {
    // SAFETY: The parent and C string stay live for openat. The variadic mode
    // is promoted to c_uint on platforms where mode_t is narrower than int.
    let fd = unsafe {
        libc::openat(
            parent.as_raw_fd(),
            name.as_ptr(),
            flags,
            libc::c_uint::from(mode),
        )
    };
    if fd < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: A successful openat returns an owned descriptor.
    Ok(unsafe { File::from_raw_fd(fd) })
}

pub(super) fn open_root(path: &Path) -> io::Result<File> {
    File::options()
        .read(true)
        .custom_flags(DIRECTORY_FLAGS)
        .open(path)
}

pub(super) fn create_root(path: &Path) -> io::Result<File> {
    // Explicitly exclude group and other writes even under a permissive umask.
    DirBuilder::new().recursive(true).mode(0o755).create(path)?;
    open_root(path)
}

fn make_directory(parent: &File, name: &CStr, mode: libc::mode_t) -> io::Result<()> {
    // SAFETY: mkdirat borrows the live descriptor and C string.
    if unsafe { libc::mkdirat(parent.as_raw_fd(), name.as_ptr(), mode) } < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

fn create_directory(parent: &File, name: &str, mode: libc::mode_t) -> io::Result<File> {
    let name = leaf(name)?;
    make_directory(parent, &name, mode)?;
    open_at(parent, &name, DIRECTORY_FLAGS, 0).inspect_err(|_| {
        // Successful mkdirat reserved this empty entry under the protected parent.
        let _ = unlink(parent, &name, libc::AT_REMOVEDIR);
    })
}

pub(super) fn ensure_generations(parent: &File, name: &str) -> io::Result<File> {
    let name = leaf(name)?;
    match make_directory(parent, &name, 0o755) {
        Ok(()) => {}
        Err(error) if error.kind() == ErrorKind::AlreadyExists => {}
        Err(error) => return Err(error),
    }
    open_at(parent, &name, DIRECTORY_FLAGS, 0)
}

pub(super) fn open_generation(parent: &File, name: &str) -> io::Result<File> {
    open_at(parent, &leaf(name)?, DIRECTORY_FLAGS, 0)
}

pub(super) fn create_stage(parent: &File, name: &str) -> io::Result<File> {
    create_directory(parent, name, 0o700)
}

pub(super) fn create_records(parent: &File, name: &str) -> io::Result<File> {
    create_directory(parent, name, 0o755)
}

fn entry_metadata(parent: &File, name: &CStr) -> io::Result<libc::stat> {
    let mut metadata = MaybeUninit::uninit();
    // SAFETY: The arguments stay live, and fstatat initializes the out
    // parameter on success. Do not follow symlinks when inspecting entries.
    if unsafe {
        libc::fstatat(
            parent.as_raw_fd(),
            name.as_ptr(),
            metadata.as_mut_ptr(),
            libc::AT_SYMLINK_NOFOLLOW,
        )
    } < 0
    {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: fstatat returned success.
    Ok(unsafe { metadata.assume_init() })
}

fn require_regular(is_regular: bool) -> io::Result<()> {
    if !is_regular {
        return Err(io::Error::new(
            ErrorKind::InvalidData,
            "decay publication needs an ordinary file",
        ));
    }
    Ok(())
}

pub(super) fn open_lock(parent: &File, name: &str) -> io::Result<File> {
    let name = leaf(name)?;
    match entry_metadata(parent, &name) {
        Ok(metadata) => require_regular(metadata.st_mode & libc::S_IFMT == libc::S_IFREG)?,
        Err(error) if error.kind() == ErrorKind::NotFound => {}
        Err(error) => return Err(error),
    }
    let file = open_at(
        parent,
        &name,
        libc::O_RDWR | libc::O_CREAT | OPEN_FLAGS,
        0o600,
    )?;
    require_regular(file.metadata()?.is_file())?;
    Ok(file)
}

pub(super) fn open_record(parent: &File, name: &str) -> io::Result<File> {
    let name = leaf(name)?;
    let metadata = entry_metadata(parent, &name)?;
    require_regular(metadata.st_mode & libc::S_IFMT == libc::S_IFREG)?;
    let file = open_at(parent, &name, libc::O_RDONLY | OPEN_FLAGS, 0)?;
    require_regular(file.metadata()?.is_file())?;
    Ok(file)
}

pub(super) fn create_record(parent: &File, name: &str) -> io::Result<File> {
    let flags = libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL | OPEN_FLAGS;
    open_at(parent, &leaf(name)?, flags, 0o644)
}

#[allow(clippy::unnecessary_cast)] // dev_t and ino_t differ between Unix targets.
fn check_identity(parent: &File, name: &CStr, expected: &Identity) -> io::Result<()> {
    let metadata = entry_metadata(parent, name).map_err(|error| {
        if error.kind() == ErrorKind::NotFound {
            rebound(&name.to_string_lossy())
        } else {
            error
        }
    })?;
    if Identity(metadata.st_dev as u64, metadata.st_ino as u64) != *expected {
        return Err(rebound(&name.to_string_lossy()));
    }
    Ok(())
}

pub(super) fn check_entry(parent: &File, name: &str, expected: &File) -> io::Result<()> {
    check_identity(parent, &leaf(name)?, &identity(expected)?)
}

pub(super) fn check_record(parent: &File, name: &str, expected: &Identity) -> io::Result<()> {
    check_identity(parent, &leaf(name)?, expected)
}

pub(super) fn install(
    source_parent: &File,
    name: &str,
    source: &File,
    destination_parent: &File,
    destination_name: &str,
    replace: bool,
) -> io::Result<()> {
    let name = leaf(name)?;
    let destination_name = leaf(destination_name)?;
    check_identity(source_parent, &name, &identity(source)?)?;
    if !replace {
        match entry_metadata(destination_parent, &destination_name) {
            Ok(_) => return Err(io::Error::from(ErrorKind::AlreadyExists)),
            Err(error) if error.kind() == ErrorKind::NotFound => {}
            Err(error) => return Err(error),
        }
    }
    // Both parents are protected and held by descriptor. The lock serializes
    // their publishers between the last identity checks and the rename.
    // SAFETY: renameat borrows both live descriptors and both C strings.
    if unsafe {
        libc::renameat(
            source_parent.as_raw_fd(),
            name.as_ptr(),
            destination_parent.as_raw_fd(),
            destination_name.as_ptr(),
        )
    } < 0
    {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

fn unlink(parent: &File, name: &CStr, flags: libc::c_int) -> io::Result<()> {
    // SAFETY: unlinkat borrows the live descriptor and C string.
    if unsafe { libc::unlinkat(parent.as_raw_fd(), name.as_ptr(), flags) } < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

pub(super) fn remove(parent: &File, name: &str, file: &File) -> io::Result<()> {
    let name = leaf(name)?;
    check_identity(parent, &name, &identity(file)?)?;
    let flags = if file.metadata()?.is_dir() {
        libc::AT_REMOVEDIR
    } else {
        0
    };
    unlink(parent, &name, flags)
}

pub(super) fn remove_record(parent: &File, name: &str, expected: &Identity) -> io::Result<()> {
    let name = leaf(name)?;
    check_identity(parent, &name, expected)?;
    unlink(parent, &name, 0)
}
