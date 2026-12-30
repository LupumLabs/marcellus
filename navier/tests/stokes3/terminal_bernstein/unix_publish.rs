//! Descriptor-relative publication from an owner-only transaction directory.

use super::{
    RECORD_STAGING_DIRECTORY, RecordInstall, ResolvedRecordParent, reserved_record_destination,
};
use crate::publication_directory::require_protected;
use std::{
    ffi::{CStr, CString, OsStr},
    fs::File,
    io,
    mem::MaybeUninit,
    os::{
        fd::{AsRawFd, FromRawFd, RawFd},
        unix::{
            ffi::OsStrExt,
            fs::{MetadataExt, OpenOptionsExt},
        },
    },
    path::{Component, Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};

// A searchable output parent need not allow directory listing.
#[cfg(any(target_os = "linux", target_os = "android"))]
const SEARCH: libc::c_int = libc::O_PATH;
#[cfg(target_vendor = "apple")]
const SEARCH: libc::c_int = libc::O_SEARCH;
#[cfg(not(any(target_os = "linux", target_os = "android", target_vendor = "apple")))]
const SEARCH: libc::c_int = libc::O_RDONLY;
const DIRECTORY_FLAGS: libc::c_int = SEARCH
    | libc::O_DIRECTORY
    | libc::O_NOFOLLOW
    | libc::O_CLOEXEC
    | libc::O_NONBLOCK
    | libc::O_NOCTTY;

pub(super) struct RecordDirectory {
    destination: File,
    install: RecordInstall,
    reservation: File,
    staging: File,
    staging_name: CString,
    staging_path: PathBuf,
}

fn c_name(name: &OsStr) -> io::Result<CString> {
    CString::new(name.as_bytes())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "record name contains a NUL"))
}

fn owned_file(fd: RawFd) -> io::Result<File> {
    if fd < 0 {
        Err(io::Error::last_os_error())
    } else {
        // SAFETY: A successful openat gives this caller a new owned descriptor.
        Ok(unsafe { File::from_raw_fd(fd) })
    }
}

fn open_directory(parent: &File, name: &CStr) -> io::Result<File> {
    // SAFETY: The live directory descriptor and terminated name are borrowed.
    owned_file(unsafe { libc::openat(parent.as_raw_fd(), name.as_ptr(), DIRECTORY_FLAGS) })
}

fn make_directory(parent: &File, name: &CStr, mode: libc::mode_t) -> io::Result<()> {
    // SAFETY: The live directory descriptor and terminated name are borrowed.
    if unsafe { libc::mkdirat(parent.as_raw_fd(), name.as_ptr(), mode) } < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

fn unlink(parent: &File, name: &CStr, flags: libc::c_int) {
    // SAFETY: The live directory descriptor and terminated name are borrowed.
    let _ = unsafe { libc::unlinkat(parent.as_raw_fd(), name.as_ptr(), flags) };
}

pub(super) fn snapshot_parent(path: &Path) -> io::Result<File> {
    // Resolve any caller-level aliases without creating or modifying entries.
    File::options()
        .read(true)
        .custom_flags(DIRECTORY_FLAGS & !libc::O_NOFOLLOW)
        .open(path)
}

fn directory_identity(directory: &File) -> io::Result<(libc::dev_t, libc::ino_t)> {
    let mut metadata = MaybeUninit::<libc::stat>::uninit();
    // SAFETY: fstat writes to the stat buffer on success and borrows our descriptor.
    if unsafe { libc::fstat(directory.as_raw_fd(), metadata.as_mut_ptr()) } < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: The successful call initialized the stat buffer.
    let metadata = unsafe { metadata.assume_init() };
    Ok((metadata.st_dev, metadata.st_ino))
}

fn entry_metadata(parent: &File, name: &CStr) -> io::Result<Option<libc::stat>> {
    let mut metadata = MaybeUninit::<libc::stat>::uninit();
    // SAFETY: The descriptor and terminated name are borrowed and fstatat
    // initializes the stat buffer on success.
    let result = unsafe {
        libc::fstatat(
            parent.as_raw_fd(),
            name.as_ptr(),
            metadata.as_mut_ptr(),
            libc::AT_SYMLINK_NOFOLLOW,
        )
    };
    if result < 0 {
        let error = io::Error::last_os_error();
        if error.kind() == io::ErrorKind::NotFound {
            return Ok(None);
        }
        return Err(error);
    }
    // SAFETY: The successful call initialized the stat buffer.
    Ok(Some(unsafe { metadata.assume_init() }))
}

fn require_outside_reservation(parent: &File, child: &File, reserved: &CStr) -> io::Result<()> {
    if let Some(metadata) = entry_metadata(parent, reserved)?
        && metadata.st_mode & libc::S_IFMT == libc::S_IFDIR
        && (metadata.st_dev, metadata.st_ino) == directory_identity(child)?
    {
        return Err(reserved_record_destination());
    }
    Ok(())
}

fn changed_record_parent() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        "record destination parent changed during preparation",
    )
}

fn bind_existing_parent(parent: &ResolvedRecordParent, reserved: &CStr) -> io::Result<File> {
    let mut parts = parent.canonical.components();
    if parts.next() != Some(Component::RootDir) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "resolved record parent needs an absolute directory path",
        ));
    }
    let mut directory = File::options()
        .read(true)
        .custom_flags(DIRECTORY_FLAGS)
        .open("/")?;
    for part in parts {
        let Component::Normal(name) = part else {
            return Err(changed_record_parent());
        };
        let name = c_name(name)?;
        if name.as_c_str() == reserved {
            return Err(reserved_record_destination());
        }
        let child = open_directory(&directory, &name)?;
        require_outside_reservation(&directory, &child, reserved)?;
        directory = child;
    }
    if directory_identity(&directory)? != directory_identity(&parent.original)? {
        return Err(changed_record_parent());
    }
    Ok(directory)
}

fn create_missing_parents(
    mut directory: File,
    parent: &ResolvedRecordParent,
    reserved: &CStr,
) -> io::Result<File> {
    for name in &parent.missing {
        let name = c_name(name)?;
        // Establish that the name is protected before mkdirat or binding a
        // directory that appeared after resolution.
        require_protected(&directory)?;
        // The next round refuses a directory that others may write to.
        match make_directory(&directory, &name, 0o755) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
        let observed = entry_metadata(&directory, &name)?.ok_or_else(changed_record_parent)?;
        let child = open_directory(&directory, &name)?;
        if (observed.st_dev, observed.st_ino) != directory_identity(&child)?
            || observed.st_uid != publishing_uid()
        {
            return Err(changed_record_parent());
        }
        require_outside_reservation(&directory, &child, reserved)?;
        directory = child;
    }
    Ok(directory)
}

fn publishable_entry_exists(directory: &File, name: &CStr) -> io::Result<bool> {
    let Some(metadata) = entry_metadata(directory, name)? else {
        return Ok(false);
    };
    match metadata.st_mode & libc::S_IFMT {
        libc::S_IFREG | libc::S_IFLNK => Ok(true),
        libc::S_IFDIR => Err(io::Error::new(
            io::ErrorKind::IsADirectory,
            "record destination is a directory",
        )),
        _ => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "record destination does not name a replaceable file entry",
        )),
    }
}

fn publishing_uid() -> libc::uid_t {
    // SAFETY: geteuid takes no pointers and returns the process's effective UID.
    unsafe { libc::geteuid() }
}

fn require_private(directory: &File) -> io::Result<()> {
    require_protected(directory)?;
    if directory.metadata()?.mode() & 0o077 != 0 {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            "record transaction directory must be accessible only to its owner",
        ));
    }
    Ok(())
}

impl RecordDirectory {
    pub(super) fn open(
        parent: &ResolvedRecordParent,
        destination_name: &OsStr,
    ) -> io::Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);

        let reserved = c_name(OsStr::new(RECORD_STAGING_DIRECTORY))?;
        let destination_name = c_name(destination_name)?;
        let directory = bind_existing_parent(parent, &reserved)?;
        let destination = create_missing_parents(directory, parent, &reserved)?;
        let exists = publishable_entry_exists(&destination, &destination_name)?;
        let install = RecordInstall::prepare(exists, require_protected(&destination))?;
        match make_directory(&destination, &reserved, 0o700) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
        let reservation = open_directory(&destination, &reserved)?;
        require_protected(&reservation)?;
        // A filesystem alias for a newly created reservation is now a directory.
        publishable_entry_exists(&destination, &destination_name)?;
        let staging_root = parent.destination_parent().join(RECORD_STAGING_DIRECTORY);

        for _ in 0..32 {
            let sequence = NEXT.fetch_add(1, Ordering::Relaxed);
            let stem = format!("{}-{sequence}", std::process::id());
            let staging_name = c_name(OsStr::new(&stem))?;
            match make_directory(&reservation, &staging_name, 0o700) {
                Ok(()) => {}
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(error),
            }
            let staging = open_directory(&reservation, &staging_name).and_then(|file| {
                require_private(&file)?;
                Ok(file)
            });
            match staging {
                Ok(staging) => {
                    return Ok(Self {
                        destination,
                        install,
                        reservation,
                        staging,
                        staging_name,
                        staging_path: staging_root.join(stem),
                    });
                }
                Err(error) => {
                    unlink(&reservation, &staging_name, libc::AT_REMOVEDIR);
                    return Err(error);
                }
            }
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "cannot reserve an owner-only record transaction directory",
        ))
    }

    pub(super) fn staging_path(&self) -> &Path {
        &self.staging_path
    }

    pub(super) fn create(&self, name: &OsStr) -> io::Result<File> {
        let name = c_name(name)?;
        let flags = libc::O_WRONLY
            | libc::O_CREAT
            | libc::O_EXCL
            | libc::O_NOFOLLOW
            | libc::O_CLOEXEC
            | libc::O_NOCTTY;
        // SAFETY: openat borrows the directory descriptor and terminated name.
        // The private directory protects the file, so the usual mode and umask
        // also determine access to the completed record after its installation.
        owned_file(unsafe { libc::openat(self.staging.as_raw_fd(), name.as_ptr(), flags, 0o666) })
    }

    pub(super) fn install(
        &self,
        _file: &File,
        temporary: &OsStr,
        destination: &OsStr,
    ) -> io::Result<()> {
        let temporary = c_name(temporary)?;
        let destination = c_name(destination)?;
        require_private(&self.staging)?;
        self.install.install(|replace| {
            if replace {
                require_protected(&self.destination)?;
                publishable_entry_exists(&self.destination, &destination)?;
            }
            // SAFETY: Both directory descriptors and terminated names are borrowed.
            let result = unsafe {
                if replace {
                    libc::renameat(
                        self.staging.as_raw_fd(),
                        temporary.as_ptr(),
                        self.destination.as_raw_fd(),
                        destination.as_ptr(),
                    )
                } else {
                    libc::linkat(
                        self.staging.as_raw_fd(),
                        temporary.as_ptr(),
                        self.destination.as_raw_fd(),
                        destination.as_ptr(),
                        0,
                    )
                }
            };
            if result < 0 {
                return Err(io::Error::last_os_error());
            }
            if !replace {
                // The atomic link has published the synced record. Remove the
                // second name in the private transaction directory.
                unlink(&self.staging, &temporary, 0);
            }
            Ok(())
        })
    }

    pub(super) fn remove(&self, _file: &File, name: &OsStr) {
        if let Ok(name) = c_name(name) {
            unlink(&self.staging, &name, 0);
        }
    }
}

impl Drop for RecordDirectory {
    fn drop(&mut self) {
        unlink(&self.reservation, &self.staging_name, libc::AT_REMOVEDIR);
    }
}
