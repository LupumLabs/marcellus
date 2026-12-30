//! Descriptor-relative filesystem capabilities.

use std::ffi::{OsStr, OsString};
use std::fs::File;
use std::io::{self, Write};
use std::marker::PhantomData;
use std::os::unix::ffi::OsStrExt as _;
use std::os::unix::fs::MetadataExt as _;
use std::path::{Component, Path};
use std::sync::atomic::{AtomicU64, Ordering};

use rustix::fs::{
    AtFlags, CWD, Dir, FileType, Mode, OFlags, RenameFlags, fsync, mkdirat, openat, renameat,
    renameat_with, statat, unlinkat,
};

use crate::bounded::read_file_bounded;
use crate::{AtomicWriteError, IoError, NamespaceMutationError};

static TEMPORARY_ID: AtomicU64 = AtomicU64::new(0);
const MAX_TEMPORARY_ATTEMPTS: usize = 128;
const MAX_TRAVERSAL_DEPTH: usize = 64;
const MAX_TRAVERSAL_ENTRIES: usize = 100_000;

/// An opened directory whose identity, rather than its pathname, anchors I/O.
///
/// Child traversal uses `openat` with `O_NOFOLLOW` for every component. Renaming
/// or replacing an ancestor after construction cannot redirect later reads or
/// writes through this capability.
#[derive(Debug)]
pub struct AnchoredDir {
    file: File,
}

/// A directory capability whose namespace is writable only by this effective user.
///
/// Construction verifies effective-user ownership, rejects group or other write
/// bits, and rejects macOS extended ACLs. Mutation assumes processes running as
/// the same user, and privileged processes, belong to the same trust domain.
#[derive(Debug)]
pub struct OwnerExclusiveDir {
    directory: AnchoredDir,
}

/// A private directory bound to its retained descriptor until publication.
///
/// The source pathname is not exposed. [`StagedDir::publish_new`] consumes the
/// capability, verifies that the pathname still names the created directory,
/// and publishes it with no-replace semantics.
#[derive(Debug)]
pub struct StagedDir {
    parent: OwnerExclusiveDir,
    name: OsString,
    directory: OwnerExclusiveDir,
    published: bool,
}

/// An exclusively borrowed mutation capability for a staged subdirectory.
///
/// Its lifetime prevents the owning [`StagedDir`] from being published while a
/// descendant can still be mutated.
///
/// ```compile_fail
/// let root = tempfile::tempdir().unwrap();
/// let parent = helena_io::OwnerExclusiveDir::open(root.path()).unwrap();
/// let mut stage = parent.create_staging_dir("bundle").unwrap();
/// let child = stage.create_dir("child").unwrap();
/// stage.publish_new("published").unwrap();
/// drop(child);
/// ```
#[derive(Debug)]
pub struct StagedSubdir<'stage> {
    directory: OwnerExclusiveDir,
    stage: PhantomData<&'stage mut StagedDir>,
}

/// A write-only view of an atomically staged file.
///
/// The underlying descriptor is private and cannot be cloned or returned by a
/// writer callback, so all writes finish before the file is synced and renamed.
///
/// ```compile_fail
/// let root = tempfile::tempdir().unwrap();
/// let directory = helena_io::OwnerExclusiveDir::open(root.path()).unwrap();
/// let escaped = directory.write_new_atomic("record", |writer| {
///     Ok::<_, std::io::Error>(writer)
/// });
/// drop(escaped);
/// ```
pub struct AtomicFileWriter<'file> {
    file: &'file mut File,
}

impl std::fmt::Debug for AtomicFileWriter<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_struct("AtomicFileWriter").finish()
    }
}

impl Write for AtomicFileWriter<'_> {
    fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
        self.file.write(buffer)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.file.flush()
    }
}

impl AnchoredDir {
    /// Open one directory without following its final component.
    pub fn open(path: impl AsRef<Path>) -> Result<Self, IoError> {
        validate_directory_open_path(path.as_ref())?;
        let fd = openat(
            CWD,
            path.as_ref(),
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .map_err(std::io::Error::from)?;
        Ok(Self {
            file: File::from(fd),
        })
    }

    /// Open a root-contained regular-file candidate without following symlinks.
    ///
    /// The returned handle is stable even if pathnames are concurrently renamed.
    /// Callers still own format-specific regular-file, size, and mutation checks.
    pub fn open_file(&self, relative: impl AsRef<Path>) -> Result<File, IoError> {
        let (parent, name) = self.parent_and_name(relative.as_ref())?;
        let fd = openat(
            &parent.file,
            &name,
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::NONBLOCK,
            Mode::empty(),
        )
        .map_err(std::io::Error::from)?;
        Ok(File::from(fd))
    }

    /// Read a root-contained regular file into a bounded buffer.
    ///
    /// The handle is descriptor-stable and common concurrent changes are
    /// detected by before/after metadata comparison. Filesystems need not expose
    /// every same-length concurrent write through metadata, so callers requiring
    /// an immutable snapshot must separately exclude writers.
    pub fn read_bounded(
        &self,
        relative: impl AsRef<Path>,
        maximum: u64,
    ) -> Result<Vec<u8>, IoError> {
        read_file_bounded(self.open_file(relative)?, maximum)
    }

    /// Verify this directory and convert it into a mutation capability.
    pub fn into_owner_exclusive(self) -> Result<OwnerExclusiveDir, IoError> {
        OwnerExclusiveDir::try_from(self)
    }

    /// Flush directory-entry changes made through a related mutation capability.
    pub fn sync(&self) -> Result<(), IoError> {
        fsync(&self.file).map_err(std::io::Error::from)?;
        Ok(())
    }

    fn try_clone(&self) -> Result<Self, IoError> {
        Ok(Self {
            file: self.file.try_clone()?,
        })
    }

    #[allow(clippy::unnecessary_cast)] // libc identity-field widths vary by target.
    fn entry_identity(&self, name: &OsStr) -> Result<Option<FileIdentity>, IoError> {
        match statat(&self.file, name, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(stat) => Ok(Some(FileIdentity {
                device: stat.st_dev as u64,
                inode: stat.st_ino as u64,
            })),
            Err(rustix::io::Errno::NOENT) => Ok(None),
            Err(error) => Err(IoError::Io(error.into())),
        }
    }

    fn entry_is(&self, name: &OsStr, identity: FileIdentity) -> Result<bool, IoError> {
        Ok(self.entry_identity(name)? == Some(identity))
    }

    fn is_group_or_other_writable(&self) -> Result<bool, IoError> {
        use std::os::unix::fs::PermissionsExt as _;

        Ok(self.file.metadata()?.permissions().mode() & 0o022 != 0)
    }

    fn is_owned_by_effective_user(&self) -> Result<bool, IoError> {
        Ok(self.file.metadata()?.uid() == rustix::process::geteuid().as_raw())
    }

    #[cfg(target_os = "macos")]
    fn has_extended_acl(&self) -> Result<bool, IoError> {
        darwin_has_extended_acl(&self.file).map_err(IoError::Io)
    }

    #[cfg(not(target_os = "macos"))]
    fn has_extended_acl(&self) -> Result<bool, IoError> {
        Ok(false)
    }

    fn create_temporary_file(&self) -> Result<(OsString, File), IoError> {
        let nonce = random_nonce()?;
        for _ in 0..MAX_TEMPORARY_ATTEMPTS {
            let id = TEMPORARY_ID.fetch_add(1, Ordering::Relaxed);
            let name = OsString::from(format!(".helena-write-{nonce:032x}-{id}"));
            match openat(
                &self.file,
                &name,
                OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW | OFlags::CLOEXEC,
                Mode::RUSR | Mode::WUSR,
            ) {
                Ok(fd) => return Ok((name, File::from(fd))),
                Err(rustix::io::Errno::EXIST) => {}
                Err(error) => return Err(IoError::Io(error.into())),
            }
        }
        Err(IoError::Io(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            "could not reserve a fresh atomic-write name",
        )))
    }

    fn parent_and_name(&self, relative: &Path) -> Result<(Self, OsString), IoError> {
        let components = relative_components(relative)?;
        let (name, parents) = components
            .split_last()
            .expect("relative_components rejects empty paths");
        let mut directory = Self {
            file: self.file.try_clone()?,
        };
        for component in parents {
            directory = directory.open_child_directory(component)?;
        }
        Ok((directory, name.clone()))
    }

    fn open_child_directory(&self, name: &OsStr) -> Result<Self, IoError> {
        let fd = openat(
            &self.file,
            name,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .map_err(std::io::Error::from)?;
        Ok(Self {
            file: File::from(fd),
        })
    }

    fn remove_contents_bounded<F>(
        &self,
        depth_remaining: usize,
        entries_remaining: &mut usize,
        after_remove: &mut F,
    ) -> Result<(), IoError>
    where
        F: FnMut() -> Result<(), IoError>,
    {
        if depth_remaining == 0 {
            return Err(traversal_limit("directory nesting exceeds the limit"));
        }
        let mut entries = Dir::read_from(&self.file).map_err(std::io::Error::from)?;
        while let Some(entry) = entries.read() {
            let entry = entry.map_err(std::io::Error::from)?;
            let name = OsStr::from_bytes(entry.file_name().to_bytes());
            if name == OsStr::new(".") || name == OsStr::new("..") {
                continue;
            }
            if *entries_remaining == 0 {
                return Err(traversal_limit("entry count exceeds the limit"));
            }
            *entries_remaining -= 1;
            let stat = match statat(&self.file, name, AtFlags::SYMLINK_NOFOLLOW) {
                Ok(stat) => stat,
                Err(rustix::io::Errno::NOENT) => continue,
                Err(error) => return Err(IoError::Io(error.into())),
            };
            if FileType::from_raw_mode(stat.st_mode) == FileType::Directory {
                let child = self.open_child_directory(name)?;
                child.remove_contents_bounded(
                    depth_remaining - 1,
                    entries_remaining,
                    after_remove,
                )?;
                unlinkat(&self.file, name, AtFlags::REMOVEDIR).map_err(std::io::Error::from)?;
            } else {
                unlinkat(&self.file, name, AtFlags::empty()).map_err(std::io::Error::from)?;
            }
            after_remove()?;
        }
        Ok(())
    }

    fn sync_tree_bounded(
        &self,
        depth_remaining: usize,
        entries_remaining: &mut usize,
    ) -> Result<(), IoError> {
        if depth_remaining == 0 {
            return Err(traversal_limit("directory nesting exceeds the limit"));
        }
        let mut entries = Dir::read_from(&self.file).map_err(std::io::Error::from)?;
        while let Some(entry) = entries.read() {
            let entry = entry.map_err(std::io::Error::from)?;
            let name = OsStr::from_bytes(entry.file_name().to_bytes());
            if name == OsStr::new(".") || name == OsStr::new("..") {
                continue;
            }
            if *entries_remaining == 0 {
                return Err(traversal_limit("entry count exceeds the limit"));
            }
            *entries_remaining -= 1;
            let stat = match statat(&self.file, name, AtFlags::SYMLINK_NOFOLLOW) {
                Ok(stat) => stat,
                Err(rustix::io::Errno::NOENT) => continue,
                Err(error) => return Err(IoError::Io(error.into())),
            };
            if FileType::from_raw_mode(stat.st_mode) == FileType::Directory {
                self.open_child_directory(name)?
                    .sync_tree_bounded(depth_remaining - 1, entries_remaining)?;
            }
        }
        self.sync()
    }
}

impl TryFrom<AnchoredDir> for OwnerExclusiveDir {
    type Error = IoError;

    fn try_from(directory: AnchoredDir) -> Result<Self, Self::Error> {
        if !directory.is_owned_by_effective_user()? {
            return Err(IoError::DirectoryNotOwned);
        }
        if directory.is_group_or_other_writable()? {
            return Err(IoError::DirectoryWritableByOthers);
        }
        if directory.has_extended_acl()? {
            return Err(IoError::DirectoryHasExtendedAcl);
        }
        Ok(Self { directory })
    }
}

impl OwnerExclusiveDir {
    /// Open and verify an owner-exclusive directory mutation capability.
    pub fn open(path: impl AsRef<Path>) -> Result<Self, IoError> {
        AnchoredDir::open(path)?.into_owner_exclusive()
    }

    /// Borrow this capability's read-only directory view.
    pub const fn as_anchored(&self) -> &AnchoredDir {
        &self.directory
    }

    /// Read a root-contained regular file into a bounded buffer.
    pub fn read_bounded(
        &self,
        relative: impl AsRef<Path>,
        maximum: u64,
    ) -> Result<Vec<u8>, IoError> {
        self.directory.read_bounded(relative, maximum)
    }

    /// Create and verify a private child directory.
    pub fn create_dir(&self, relative: impl AsRef<Path>) -> Result<Self, IoError> {
        let name = lone_component(relative.as_ref())?;
        mkdirat(
            &self.directory.file,
            &name,
            Mode::RUSR | Mode::WUSR | Mode::XUSR,
        )
        .map_err(std::io::Error::from)?;
        let result = self
            .directory
            .open_child_directory(&name)
            .and_then(OwnerExclusiveDir::try_from);
        if result.is_err() {
            let _ = unlinkat(&self.directory.file, &name, AtFlags::REMOVEDIR);
        }
        result
    }

    /// Create a private staged directory bound to this parent capability.
    pub fn create_staging_dir(&self, prefix: &str) -> Result<StagedDir, IoError> {
        let prefix = lone_component(Path::new(prefix))?;
        let prefix = prefix
            .to_str()
            .ok_or_else(|| unsafe_path(Path::new(&prefix)))?;
        let parent = self.try_clone()?;
        let nonce = random_nonce()?;
        for _ in 0..MAX_TEMPORARY_ATTEMPTS {
            let id = TEMPORARY_ID.fetch_add(1, Ordering::Relaxed);
            let name = OsString::from(format!(".{prefix}-{nonce:032x}-{id}"));
            match self.create_dir(&name) {
                Ok(directory) => {
                    return Ok(StagedDir {
                        parent,
                        name,
                        directory,
                        published: false,
                    });
                }
                Err(IoError::Io(error)) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(error) => return Err(error),
            }
        }
        Err(IoError::Io(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            "could not reserve a fresh staging directory name",
        )))
    }

    /// Atomically publish a new file below this owner-exclusive directory.
    ///
    /// The destination must not exist. Bytes are written to an owner-only sibling
    /// stage, fsynced, identity-checked, and renamed with no-replace semantics.
    pub fn write_new_atomic<T, E>(
        &self,
        relative: impl AsRef<Path>,
        write: impl FnOnce(&mut AtomicFileWriter<'_>) -> Result<T, E>,
    ) -> Result<T, AtomicWriteError<E>> {
        self.write_new_atomic_before_publish(relative, write, |_| {})
    }

    fn write_new_atomic_before_publish<T, E>(
        &self,
        relative: impl AsRef<Path>,
        write: impl FnOnce(&mut AtomicFileWriter<'_>) -> Result<T, E>,
        before_publish: impl FnOnce(&OsStr),
    ) -> Result<T, AtomicWriteError<E>> {
        let destination = lone_component(relative.as_ref())?;
        let parent = self.directory.try_clone()?;
        let (temporary, mut file) = parent.create_temporary_file()?;
        let identity = FileIdentity::of(&file).map_err(IoError::from)?;
        let mut cleanup = TemporaryEntry::new(&parent, temporary, identity);
        let value =
            write(&mut AtomicFileWriter { file: &mut file }).map_err(AtomicWriteError::Writer)?;
        file.sync_all().map_err(IoError::from)?;
        before_publish(cleanup.name());
        if !parent.entry_is(cleanup.name(), identity)? {
            return Err(IoError::ChangedBeforePublication.into());
        }
        renameat_with(
            &parent.file,
            cleanup.name(),
            &parent.file,
            &destination,
            RenameFlags::NOREPLACE,
        )
        .map_err(std::io::Error::from)
        .map_err(IoError::from)?;
        cleanup.commit();
        Ok(value)
    }

    /// Atomically publish or replace a regular file below this owner-exclusive directory.
    ///
    /// Bytes are written to an owner-only sibling stage, fsynced, identity-checked,
    /// and renamed relative to this held directory descriptor. Refuses to replace
    /// an existing non-regular entry (such as a symlink or directory), rechecking
    /// the destination with `SYMLINK_NOFOLLOW` immediately before `renameat`;
    /// callers must still exclude concurrent same-user mutations to `relative`.
    pub fn write_replace_atomic<T, E>(
        &self,
        relative: impl AsRef<Path>,
        write: impl FnOnce(&mut AtomicFileWriter<'_>) -> Result<T, E>,
    ) -> Result<T, AtomicWriteError<E>> {
        let destination = lone_component(relative.as_ref())?;
        let parent = self.directory.try_clone()?;
        let (temporary, mut file) = parent.create_temporary_file()?;
        let identity = FileIdentity::of(&file).map_err(IoError::from)?;
        let mut cleanup = TemporaryEntry::new(&parent, temporary, identity);
        let value =
            write(&mut AtomicFileWriter { file: &mut file }).map_err(AtomicWriteError::Writer)?;
        file.sync_all().map_err(IoError::from)?;
        if !parent.entry_is(cleanup.name(), identity)? {
            return Err(IoError::ChangedBeforePublication.into());
        }
        match statat(&parent.file, &destination, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(stat) if FileType::from_raw_mode(stat.st_mode) != FileType::RegularFile => {
                return Err(IoError::UnsafePath(format!(
                    "refusing to replace non-regular entry {}",
                    Path::new(&destination).display()
                ))
                .into());
            }
            Ok(_) => {}
            Err(err) if io::Error::from(err).kind() == io::ErrorKind::NotFound => {}
            Err(err) => return Err(IoError::from(io::Error::from(err)).into()),
        }
        renameat(&parent.file, cleanup.name(), &parent.file, &destination)
            .map_err(io::Error::from)
            .map_err(IoError::from)?;
        cleanup.commit();
        Ok(value)
    }

    /// Flush directory-entry changes made through this capability.
    pub fn sync(&self) -> Result<(), IoError> {
        self.directory.sync()
    }

    /// Remove one non-directory entry below this capability.
    pub fn remove_file(&self, relative: impl AsRef<Path>) -> Result<(), IoError> {
        let name = lone_component(relative.as_ref())?;
        unlinkat(&self.directory.file, &name, AtFlags::empty()).map_err(std::io::Error::from)?;
        Ok(())
    }

    /// Remove one empty directory below this capability.
    pub fn remove_dir(&self, relative: impl AsRef<Path>) -> Result<(), IoError> {
        let name = lone_component(relative.as_ref())?;
        unlinkat(&self.directory.file, &name, AtFlags::REMOVEDIR).map_err(std::io::Error::from)?;
        Ok(())
    }

    fn try_clone(&self) -> Result<Self, IoError> {
        Ok(Self {
            directory: self.directory.try_clone()?,
        })
    }
}

impl StagedDir {
    /// Atomically write one file directly below the staged root.
    pub fn write_new_atomic<T, E>(
        &mut self,
        relative: impl AsRef<Path>,
        write: impl FnOnce(&mut AtomicFileWriter<'_>) -> Result<T, E>,
    ) -> Result<T, AtomicWriteError<E>> {
        self.directory.write_new_atomic(relative, write)
    }

    /// Create an exclusively borrowed child mutation capability.
    pub fn create_dir(&mut self, relative: impl AsRef<Path>) -> Result<StagedSubdir<'_>, IoError> {
        Ok(StagedSubdir {
            directory: self.directory.create_dir(relative)?,
            stage: PhantomData,
        })
    }

    /// Durably publish this staged tree under a previously absent sibling name.
    ///
    /// Every descendant directory is synchronized bottom-up before publication.
    /// [`NamespaceMutationError::DurabilityUncertain`] means the rename completed
    /// but synchronizing the parent failed; the destination is already visible
    /// and must not be retried as a new publication.
    pub fn publish_new(self, destination: impl AsRef<Path>) -> Result<(), NamespaceMutationError> {
        self.publish_new_with_hooks(destination, || {}, OwnerExclusiveDir::sync)
    }

    fn publish_new_with_hooks(
        mut self,
        destination: impl AsRef<Path>,
        after_tree_sync: impl FnOnce(),
        sync_parent: impl FnOnce(&OwnerExclusiveDir) -> Result<(), IoError>,
    ) -> Result<(), NamespaceMutationError> {
        let destination = lone_component(destination.as_ref())?;
        let identity = self.bound_identity()?;
        let mut entries_remaining = MAX_TRAVERSAL_ENTRIES;
        self.directory
            .directory
            .sync_tree_bounded(MAX_TRAVERSAL_DEPTH, &mut entries_remaining)?;
        after_tree_sync();
        if !self.parent.directory.entry_is(&self.name, identity)? {
            return Err(IoError::ChangedBeforePublication.into());
        }
        renameat_with(
            &self.parent.directory.file,
            &self.name,
            &self.parent.directory.file,
            &destination,
            RenameFlags::NOREPLACE,
        )
        .map_err(std::io::Error::from)
        .map_err(IoError::from)?;
        self.published = true;
        sync_parent(&self.parent).map_err(NamespaceMutationError::DurabilityUncertain)
    }

    /// Remove this staged directory and its descriptor-contained contents.
    ///
    /// Cleanup refuses more than [`MAX_TRAVERSAL_ENTRIES`] entries or
    /// [`MAX_TRAVERSAL_DEPTH`] nested directory levels. Drop invokes the same
    /// bounded best-effort cleanup when publication or explicit cleanup is skipped.
    /// [`NamespaceMutationError::DurabilityUncertain`] means removal completed
    /// but synchronizing the parent failed, so cleanup must not be retried.
    pub fn discard(self) -> Result<(), NamespaceMutationError> {
        self.discard_with_sync(OwnerExclusiveDir::sync)
    }

    fn discard_with_sync(
        self,
        sync_parent: impl FnOnce(&OwnerExclusiveDir) -> Result<(), IoError>,
    ) -> Result<(), NamespaceMutationError> {
        self.discard_with_hooks(&mut || Ok(()), sync_parent)
    }

    fn discard_with_hooks<F>(
        mut self,
        after_remove: &mut F,
        sync_parent: impl FnOnce(&OwnerExclusiveDir) -> Result<(), IoError>,
    ) -> Result<(), NamespaceMutationError>
    where
        F: FnMut() -> Result<(), IoError>,
    {
        let identity = self.bound_identity()?;
        self.published = true;
        let mut mutated = false;
        let removal = {
            let mut track_removal = || {
                mutated = true;
                after_remove()
            };
            self.remove_bound_directory(identity, &mut track_removal)
        };
        if let Err(error) = removal {
            return Err(if mutated {
                NamespaceMutationError::PartiallyMutated(error)
            } else {
                NamespaceMutationError::BeforeMutation(error)
            });
        }
        sync_parent(&self.parent).map_err(NamespaceMutationError::DurabilityUncertain)
    }

    fn bound_identity(&self) -> Result<FileIdentity, IoError> {
        let identity = FileIdentity::of(&self.directory.directory.file)?;
        if !self.parent.directory.entry_is(&self.name, identity)? {
            return Err(IoError::ChangedBeforePublication);
        }
        Ok(identity)
    }

    fn remove_bound_directory<F>(
        &self,
        identity: FileIdentity,
        after_remove: &mut F,
    ) -> Result<(), IoError>
    where
        F: FnMut() -> Result<(), IoError>,
    {
        let mut entries_remaining = MAX_TRAVERSAL_ENTRIES;
        self.directory.directory.remove_contents_bounded(
            MAX_TRAVERSAL_DEPTH,
            &mut entries_remaining,
            after_remove,
        )?;
        if !self.parent.directory.entry_is(&self.name, identity)? {
            return Err(IoError::ChangedBeforePublication);
        }
        unlinkat(&self.parent.directory.file, &self.name, AtFlags::REMOVEDIR)
            .map_err(std::io::Error::from)?;
        after_remove()?;
        Ok(())
    }
}

impl StagedSubdir<'_> {
    /// Atomically write one file directly below this staged subdirectory.
    pub fn write_new_atomic<T, E>(
        &mut self,
        relative: impl AsRef<Path>,
        write: impl FnOnce(&mut AtomicFileWriter<'_>) -> Result<T, E>,
    ) -> Result<T, AtomicWriteError<E>> {
        self.directory.write_new_atomic(relative, write)
    }

    /// Create an exclusively borrowed descendant mutation capability.
    pub fn create_dir(&mut self, relative: impl AsRef<Path>) -> Result<StagedSubdir<'_>, IoError> {
        Ok(StagedSubdir {
            directory: self.directory.create_dir(relative)?,
            stage: PhantomData,
        })
    }
}

impl Drop for StagedDir {
    fn drop(&mut self) {
        if self.published {
            return;
        }
        let Ok(identity) = self.bound_identity() else {
            return;
        };
        let _ = self.remove_bound_directory(identity, &mut || Ok(()));
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct FileIdentity {
    device: u64,
    inode: u64,
}

impl FileIdentity {
    fn of(file: &File) -> std::io::Result<Self> {
        let metadata = file.metadata()?;
        Ok(Self {
            device: metadata.dev(),
            inode: metadata.ino(),
        })
    }
}

#[cfg(target_os = "macos")]
#[allow(unsafe_code)]
fn darwin_has_extended_acl(file: &File) -> std::io::Result<bool> {
    use std::ffi::{c_int, c_void};
    use std::os::fd::AsRawFd as _;

    type Acl = *mut c_void;
    const ACL_TYPE_EXTENDED: c_int = 0x0000_0100;
    const ACL_FIRST_ENTRY: c_int = 0;

    unsafe extern "C" {
        fn acl_get_fd_np(fd: c_int, acl_type: c_int) -> Acl;
        fn acl_get_entry(acl: Acl, entry_id: c_int, entry: *mut *mut c_void) -> c_int;
        fn acl_free(object: *mut c_void) -> c_int;
    }

    // SAFETY: `file` owns a live descriptor for the duration of this call. The
    // returned ACL is opaque and released exactly once with `acl_free`.
    let acl = unsafe { acl_get_fd_np(file.as_raw_fd(), ACL_TYPE_EXTENDED) };
    if acl.is_null() {
        let error = std::io::Error::last_os_error();
        return if error.kind() == std::io::ErrorKind::NotFound {
            Ok(false)
        } else {
            Err(error)
        };
    }
    let mut entry = std::ptr::null_mut();
    // SAFETY: `acl` is the live object returned above and `entry` is valid output
    // storage. `ACL_FIRST_ENTRY` only queries whether any ACE exists.
    let status = unsafe { acl_get_entry(acl, ACL_FIRST_ENTRY, &mut entry) };
    let query_error = (status != 0).then(std::io::Error::last_os_error);
    // SAFETY: ownership of `acl` has not escaped and this is its sole release.
    let free_status = unsafe { acl_free(acl) };
    if let Some(error) = query_error {
        return Err(error);
    }
    if free_status != 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(true)
}

fn relative_components(path: &Path) -> Result<Vec<OsString>, IoError> {
    let mut result = Vec::new();
    for component in path.components() {
        match component {
            Component::Normal(value) => result.push(value.to_owned()),
            Component::Prefix(_)
            | Component::RootDir
            | Component::CurDir
            | Component::ParentDir => return Err(unsafe_path(path)),
        }
    }
    if result.is_empty() {
        return Err(unsafe_path(path));
    }
    Ok(result)
}

fn validate_directory_open_path(path: &Path) -> Result<(), IoError> {
    let bytes = path.as_os_str().as_bytes();
    if path != Path::new("/") && (bytes.ends_with(b"/") || bytes.ends_with(b"/.")) {
        return Err(IoError::unsafe_display(
            path,
            "directory path must not end with a separator or dot component",
        ));
    }
    Ok(())
}

fn random_nonce() -> Result<u128, IoError> {
    let mut bytes = [0_u8; 16];
    getrandom::fill(&mut bytes).map_err(|error| {
        IoError::Io(std::io::Error::other(format!(
            "could not generate a temporary-name nonce: {error}"
        )))
    })?;
    Ok(u128::from_ne_bytes(bytes))
}

fn lone_component(path: &Path) -> Result<OsString, IoError> {
    let components = relative_components(path)?;
    if components.len() != 1 {
        return Err(unsafe_path(path));
    }
    let component = components.into_iter().next().expect("one component");
    if path.as_os_str() != component {
        return Err(unsafe_path(path));
    }
    Ok(component)
}

fn unsafe_path(path: &Path) -> IoError {
    IoError::UnsafePath(format!(
        "path must contain only relative normal components: {}",
        path.display()
    ))
}

const fn traversal_limit(reason: &'static str) -> IoError {
    IoError::TraversalLimitExceeded(reason)
}

struct TemporaryEntry<'a> {
    directory: &'a AnchoredDir,
    name: OsString,
    identity: FileIdentity,
    committed: bool,
}

impl<'a> TemporaryEntry<'a> {
    fn new(directory: &'a AnchoredDir, name: OsString, identity: FileIdentity) -> Self {
        Self {
            directory,
            name,
            identity,
            committed: false,
        }
    }

    fn name(&self) -> &OsStr {
        &self.name
    }

    fn commit(&mut self) {
        self.committed = true;
    }
}

impl Drop for TemporaryEntry<'_> {
    fn drop(&mut self) {
        if !self.committed && matches!(self.directory.entry_is(&self.name, self.identity), Ok(true))
        {
            let _ = unlinkat(&self.directory.file, &self.name, AtFlags::empty());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn anchored_reads_reject_symlinked_components() {
        let root = tempfile::tempdir().unwrap();
        let outside = tempfile::tempdir().unwrap();
        std::fs::write(outside.path().join("secret"), b"outside").unwrap();
        std::os::unix::fs::symlink(outside.path(), root.path().join("linked")).unwrap();
        let root = AnchoredDir::open(root.path()).unwrap();

        assert!(root.open_file("linked/secret").is_err());
        assert!(root.open_file("../secret").is_err());
    }

    #[test]
    fn directory_open_rejects_final_symlink_normalization() {
        let root = tempfile::tempdir().unwrap();
        let target = root.path().join("target");
        let link = root.path().join("link");
        std::fs::create_dir(&target).unwrap();
        std::os::unix::fs::symlink(&target, &link).unwrap();
        let mut trailing_separator = link.as_os_str().to_owned();
        trailing_separator.push("/");
        let mut trailing_dot = link.as_os_str().to_owned();
        trailing_dot.push("/.");

        assert!(AnchoredDir::open(&link).is_err());
        assert!(AnchoredDir::open(Path::new(&trailing_separator)).is_err());
        assert!(AnchoredDir::open(Path::new(&trailing_dot)).is_err());
    }

    #[test]
    fn atomic_new_write_and_directory_publish_are_descriptor_relative() {
        let parent = tempfile::tempdir().unwrap();
        let parent = OwnerExclusiveDir::open(parent.path()).unwrap();
        let mut staging = parent.create_staging_dir("bundle").unwrap();
        staging
            .write_new_atomic("record", |file| -> std::io::Result<()> {
                file.write_all(b"complete")
            })
            .unwrap();

        staging.publish_new("published").unwrap();

        let published = parent.read_bounded("published/record", 16).unwrap();
        assert_eq!(published, b"complete");
    }

    #[test]
    fn publication_never_replaces_an_existing_entry() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("destination"), b"original").unwrap();
        let root = OwnerExclusiveDir::open(root.path()).unwrap();

        let write = root.write_new_atomic("destination", |file| -> std::io::Result<()> {
            file.write_all(b"replacement")
        });
        assert!(write.is_err());
        assert_eq!(root.read_bounded("destination", 16).unwrap(), b"original");

        let staging = root.create_staging_dir("bundle").unwrap();
        assert!(staging.publish_new("destination").is_err());
        assert_eq!(root.read_bounded("destination", 16).unwrap(), b"original");
    }

    #[test]
    fn every_mutating_operation_rejects_escaping_paths() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("file"), b"payload").unwrap();
        std::fs::create_dir(root.path().join("directory")).unwrap();
        let root = OwnerExclusiveDir::open(root.path()).unwrap();

        assert!(root.create_dir("../escape").is_err());
        assert!(root.create_dir("/absolute").is_err());
        assert!(
            root.write_new_atomic("../escape", |_file| -> std::io::Result<()> { Ok(()) })
                .is_err()
        );
        assert!(root.remove_file("../file").is_err());
        assert!(root.remove_dir("../directory").is_err());
    }

    #[test]
    fn staging_prefix_must_be_one_normal_component() {
        let root = tempfile::tempdir().unwrap();
        let root = OwnerExclusiveDir::open(root.path()).unwrap();

        for prefix in [
            "",
            ".",
            "..",
            "cache/item",
            "cache/",
            "cache/.",
            "cache/./",
            "/absolute",
        ] {
            assert!(matches!(
                root.create_staging_dir(prefix),
                Err(IoError::UnsafePath(_))
            ));
        }
    }

    #[test]
    fn random_nonce_avoids_a_complete_legacy_collision_range() {
        let root_path = tempfile::tempdir().unwrap();
        for id in 0..MAX_TEMPORARY_ATTEMPTS {
            std::fs::write(
                root_path
                    .path()
                    .join(format!(".helena-write-{}-{id}", std::process::id())),
                b"abandoned",
            )
            .unwrap();
            std::fs::create_dir(
                root_path
                    .path()
                    .join(format!(".bundle-{}-{id}", std::process::id())),
            )
            .unwrap();
        }
        let root = OwnerExclusiveDir::open(root_path.path()).unwrap();

        root.write_new_atomic("published", |file| -> std::io::Result<()> {
            file.write_all(b"payload")
        })
        .unwrap();
        let staging = root.create_staging_dir("bundle").unwrap();

        assert_eq!(root.read_bounded("published", 16).unwrap(), b"payload");
        staging.discard().unwrap();
    }

    #[test]
    fn mutation_requires_an_owner_exclusive_directory() {
        use std::os::unix::fs::PermissionsExt as _;

        let root = tempfile::tempdir().unwrap();
        std::fs::set_permissions(root.path(), std::fs::Permissions::from_mode(0o770)).unwrap();

        assert!(matches!(
            OwnerExclusiveDir::open(root.path()),
            Err(IoError::DirectoryWritableByOthers)
        ));
        assert!(AnchoredDir::open(root.path()).is_ok());
    }

    #[test]
    fn mutation_does_not_traverse_an_unverified_child_directory() {
        use std::os::unix::fs::PermissionsExt as _;

        let root_path = tempfile::tempdir().unwrap();
        let nested = root_path.path().join("shared");
        std::fs::create_dir(&nested).unwrap();
        std::fs::set_permissions(&nested, std::fs::Permissions::from_mode(0o770)).unwrap();
        let root = OwnerExclusiveDir::open(root_path.path()).unwrap();

        assert!(matches!(
            root.write_new_atomic("shared/file", |_file| -> std::io::Result<()> { Ok(()) }),
            Err(AtomicWriteError::Storage(IoError::UnsafePath(_)))
        ));
        assert!(matches!(
            OwnerExclusiveDir::open(&nested),
            Err(IoError::DirectoryWritableByOthers)
        ));
    }

    #[test]
    fn atomic_write_rejects_a_substituted_staging_entry() {
        let root_path = tempfile::tempdir().unwrap();
        let root = OwnerExclusiveDir::open(root_path.path()).unwrap();
        let result = root.write_new_atomic_before_publish(
            "published",
            |file| -> std::io::Result<()> { file.write_all(b"intended") },
            |name| {
                std::fs::rename(
                    root_path.path().join(name),
                    root_path.path().join("displaced"),
                )
                .unwrap();
                std::fs::write(root_path.path().join(name), b"replacement").unwrap();
            },
        );

        assert!(matches!(
            result,
            Err(AtomicWriteError::Storage(IoError::ChangedBeforePublication))
        ));
        assert!(!root_path.path().join("published").exists());
        assert_eq!(
            std::fs::read(root_path.path().join("displaced")).unwrap(),
            b"intended"
        );
    }

    #[test]
    fn directory_publish_rejects_a_substituted_staging_entry() {
        let root_path = tempfile::tempdir().unwrap();
        let root = OwnerExclusiveDir::open(root_path.path()).unwrap();
        let staging = root.create_staging_dir("bundle").unwrap();
        let staging_name = staging.name.clone();
        std::fs::rename(
            root_path.path().join(&staging_name),
            root_path.path().join("displaced"),
        )
        .unwrap();
        std::fs::create_dir(root_path.path().join(&staging_name)).unwrap();

        assert!(matches!(
            staging.publish_new("published"),
            Err(NamespaceMutationError::BeforeMutation(
                IoError::ChangedBeforePublication
            ))
        ));
        assert!(root_path.path().join(&staging_name).is_dir());
        assert!(root_path.path().join("displaced").is_dir());
        assert!(!root_path.path().join("published").exists());
    }

    #[test]
    fn dropping_a_populated_stage_removes_its_tree() {
        let root_path = tempfile::tempdir().unwrap();
        let root = OwnerExclusiveDir::open(root_path.path()).unwrap();
        let mut staging = root.create_staging_dir("bundle").unwrap();
        let staging_name = staging.name.clone();
        staging
            .write_new_atomic("record", |file| -> std::io::Result<()> {
                file.write_all(b"payload")
            })
            .unwrap();
        {
            let mut nested = staging.create_dir("nested").unwrap();
            nested
                .write_new_atomic("record", |file| -> std::io::Result<()> {
                    file.write_all(b"nested")
                })
                .unwrap();
        }

        drop(staging);

        assert!(!root_path.path().join(staging_name).exists());
    }

    #[test]
    fn publication_reports_post_rename_sync_failure() {
        let root_path = tempfile::tempdir().unwrap();
        let root = OwnerExclusiveDir::open(root_path.path()).unwrap();
        let staging = root.create_staging_dir("bundle").unwrap();

        let result =
            staging.publish_new_with_hooks("published", || {}, |_| Err(injected_sync_error()));

        assert!(matches!(
            result,
            Err(NamespaceMutationError::DurabilityUncertain(_))
        ));
        assert!(root_path.path().join("published").is_dir());
    }

    #[test]
    fn publication_rechecks_binding_after_tree_sync() {
        let root_path = tempfile::tempdir().unwrap();
        let root = OwnerExclusiveDir::open(root_path.path()).unwrap();
        let staging = root.create_staging_dir("bundle").unwrap();
        let staging_name = staging.name.clone();

        let result = staging.publish_new_with_hooks(
            "published",
            || {
                std::fs::rename(
                    root_path.path().join(&staging_name),
                    root_path.path().join("displaced"),
                )
                .unwrap();
                std::fs::create_dir(root_path.path().join(&staging_name)).unwrap();
            },
            OwnerExclusiveDir::sync,
        );

        assert!(matches!(
            result,
            Err(NamespaceMutationError::BeforeMutation(
                IoError::ChangedBeforePublication
            ))
        ));
        assert!(root_path.path().join(&staging_name).is_dir());
        assert!(!root_path.path().join("published").exists());
    }

    #[test]
    fn discard_reports_post_removal_sync_failure() {
        let root_path = tempfile::tempdir().unwrap();
        let root = OwnerExclusiveDir::open(root_path.path()).unwrap();
        let staging = root.create_staging_dir("bundle").unwrap();
        let staging_name = staging.name.clone();

        let result = staging.discard_with_sync(|_| Err(injected_sync_error()));

        assert!(matches!(
            result,
            Err(NamespaceMutationError::DurabilityUncertain(_))
        ));
        assert!(!root_path.path().join(staging_name).exists());
    }

    #[test]
    fn discard_reports_partial_cleanup_without_drop_retry() {
        let root_path = tempfile::tempdir().unwrap();
        let root = OwnerExclusiveDir::open(root_path.path()).unwrap();
        let mut staging = root.create_staging_dir("bundle").unwrap();
        let staging_name = staging.name.clone();
        for name in ["first", "second"] {
            staging
                .write_new_atomic(name, |file| -> std::io::Result<()> {
                    file.write_all(b"payload")
                })
                .unwrap();
        }
        let mut removed = 0;

        let result = staging.discard_with_hooks(
            &mut || {
                removed += 1;
                Err(injected_sync_error())
            },
            OwnerExclusiveDir::sync,
        );

        assert!(matches!(
            result,
            Err(NamespaceMutationError::PartiallyMutated(_))
        ));
        assert_eq!(removed, 1);
        assert_eq!(
            std::fs::read_dir(root_path.path().join(staging_name))
                .unwrap()
                .count(),
            1
        );
    }

    #[test]
    fn discard_reports_failure_before_the_first_removal() {
        let root_path = tempfile::tempdir().unwrap();
        let root = OwnerExclusiveDir::open(root_path.path()).unwrap();
        let staging = root.create_staging_dir("bundle").unwrap();
        let staging_name = staging.name.clone();
        let mut nested = root_path.path().join(&staging_name);
        for index in 0..MAX_TRAVERSAL_DEPTH {
            nested.push(format!("d{index}"));
            std::fs::create_dir(&nested).unwrap();
        }

        let result = staging.discard();

        assert!(matches!(
            result,
            Err(NamespaceMutationError::BeforeMutation(
                IoError::TraversalLimitExceeded(_)
            ))
        ));
        assert!(root_path.path().join(staging_name).is_dir());
    }

    fn injected_sync_error() -> IoError {
        IoError::Io(std::io::Error::other("injected directory sync failure"))
    }

    #[test]
    fn stable_reads_reject_non_regular_entries() {
        let root = tempfile::tempdir().unwrap();
        std::fs::create_dir(root.path().join("directory")).unwrap();
        let root = AnchoredDir::open(root.path()).unwrap();

        assert!(matches!(
            root.read_bounded("directory", 16),
            Err(IoError::NotRegularFile)
        ));
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn detects_a_darwin_extended_acl() {
        let root = tempfile::tempdir().unwrap();
        let status = std::process::Command::new("chmod")
            .arg("+a")
            .arg("everyone allow list,search")
            .arg(root.path())
            .status()
            .unwrap();
        assert!(status.success());

        assert!(matches!(
            OwnerExclusiveDir::open(root.path()),
            Err(IoError::DirectoryHasExtendedAcl)
        ));
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn acl_free_darwin_directory_reports_false() {
        let root = tempfile::tempdir().unwrap();
        assert!(OwnerExclusiveDir::open(root.path()).is_ok());
    }

    #[test]
    fn write_replace_atomic_rejects_symlink_installed_during_writer_callback() {
        let root = tempfile::tempdir().unwrap();
        let target = root.path().join("outside.txt");
        std::fs::write(&target, b"outside").unwrap();
        let dest_path = root.path().join("sidecar.json");
        let dir = OwnerExclusiveDir::open(root.path()).unwrap();

        let result = dir.write_replace_atomic("sidecar.json", |writer| {
            std::os::unix::fs::symlink(&target, &dest_path).unwrap();
            writer.write_all(b"replacement")
        });

        assert!(matches!(
            result,
            Err(AtomicWriteError::Storage(IoError::UnsafePath(_)))
        ));
        assert!(
            std::fs::symlink_metadata(&dest_path)
                .unwrap()
                .file_type()
                .is_symlink()
        );
        assert_eq!(std::fs::read(&target).unwrap(), b"outside");
    }

    #[test]
    fn write_replace_atomic_preserves_existing_file_and_cleans_stage_on_writer_error() {
        let root = tempfile::tempdir().unwrap();
        let dest_path = root.path().join("sidecar.json");
        std::fs::write(&dest_path, b"original-sidecar").unwrap();
        let dir = OwnerExclusiveDir::open(root.path()).unwrap();

        let result: Result<(), AtomicWriteError<&'static str>> =
            dir.write_replace_atomic("sidecar.json", |writer| {
                writer.write_all(b"partial-bytes").unwrap();
                Err("simulated writer failure")
            });

        assert!(matches!(
            result,
            Err(AtomicWriteError::Writer("simulated writer failure"))
        ));
        assert_eq!(std::fs::read(&dest_path).unwrap(), b"original-sidecar");
        let entries: Vec<_> = std::fs::read_dir(root.path())
            .unwrap()
            .map(|entry| entry.unwrap().file_name())
            .collect();
        assert_eq!(entries, vec![OsString::from("sidecar.json")]);
    }

    #[test]
    fn write_replace_atomic_rejects_a_substituted_staging_entry() {
        let root = tempfile::tempdir().unwrap();
        let dest_path = root.path().join("sidecar.json");
        std::fs::write(&dest_path, b"original-sidecar").unwrap();
        let dir = OwnerExclusiveDir::open(root.path()).unwrap();
        let mut stage_name: Option<OsString> = None;

        let result = dir.write_replace_atomic("sidecar.json", |writer| {
            writer.write_all(b"intended")?;
            let temp = std::fs::read_dir(root.path())
                .unwrap()
                .map(|entry| entry.unwrap().file_name())
                .find(|name| name != "sidecar.json")
                .expect("staging entry must exist during callback");
            std::fs::rename(root.path().join(&temp), root.path().join("displaced")).unwrap();
            std::fs::write(root.path().join(&temp), b"replacement").unwrap();
            stage_name = Some(temp);
            Ok::<_, std::io::Error>(())
        });

        assert!(matches!(
            result,
            Err(AtomicWriteError::Storage(IoError::ChangedBeforePublication))
        ));
        assert_eq!(std::fs::read(&dest_path).unwrap(), b"original-sidecar");
        assert_eq!(
            std::fs::read(root.path().join("displaced")).unwrap(),
            b"intended"
        );
        let stage_name = stage_name.unwrap();
        assert_eq!(
            std::fs::read(root.path().join(&stage_name)).unwrap(),
            b"replacement"
        );
    }
}
