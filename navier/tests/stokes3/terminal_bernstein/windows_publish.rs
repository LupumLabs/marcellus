use std::{
    ffi::{OsStr, c_void},
    fs::File,
    io,
    os::windows::{
        ffi::OsStrExt,
        fs::{FileTypeExt, MetadataExt, OpenOptionsExt},
        io::{AsRawHandle, FromRawHandle, RawHandle},
    },
    path::{Component, Path, PathBuf},
    ptr, thread,
    time::{Duration, Instant},
};

use super::{
    RECORD_STAGING_DIRECTORY, RecordInstall, ResolvedRecordParent, reserved_record_destination,
};
use crate::publication_directory::require_protected;

const FILE_TRAVERSE: u32 = 0x0020;
const FILE_READ_ATTRIBUTES: u32 = 0x0080;
const DIRECTORY_ACCESS: u32 = FILE_TRAVERSE | FILE_READ_ATTRIBUTES;
const DELETE: u32 = 0x0001_0000;
const READ_CONTROL: u32 = 0x0002_0000;
const SYNCHRONIZE: u32 = 0x0010_0000;
const GENERIC_WRITE: u32 = 0x4000_0000;
const DIRECTORY_SHARING: u32 = 0x0003; // FILE_SHARE_READ | FILE_SHARE_WRITE
const FILE_SHARE_DELETE: u32 = 0x0004;
const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0400;
const FILE_FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
const INVALID_HANDLE_VALUE: RawHandle = -1_isize as RawHandle;

const OBJ_CASE_INSENSITIVE: u32 = 0x0040;
const OBJ_DONT_REPARSE: u32 = 0x1000;
const FILE_OPEN: u32 = 1;
const FILE_CREATE: u32 = 2;
const FILE_OPEN_IF: u32 = 3;
const FILE_DIRECTORY_FILE: u32 = 0x0001;
const FILE_SYNCHRONOUS_IO_NONALERT: u32 = 0x0020;
const FILE_NON_DIRECTORY_FILE: u32 = 0x0040;
const FILE_OPEN_REPARSE_POINT: u32 = 0x0020_0000;

const FILE_RENAME_INFORMATION: u32 = 10;
const FILE_DISPOSITION_INFORMATION: u32 = 13;
const FILE_ID_INFO_CLASS: i32 = 18;
const STATUS_ACCESS_DENIED: i32 = 0xc000_0022_u32 as i32;
const STATUS_SHARING_VIOLATION: i32 = 0xc000_0043_u32 as i32;
const STATUS_DELETE_PENDING: i32 = 0xc000_0056_u32 as i32;

#[repr(C)]
struct UnicodeString {
    length: u16,
    maximum_length: u16,
    buffer: *mut u16,
}

#[repr(C)]
struct ObjectAttributes {
    length: u32,
    root_directory: RawHandle,
    object_name: *mut UnicodeString,
    attributes: u32,
    security_descriptor: *mut c_void,
    security_quality_of_service: *mut c_void,
}

#[derive(Default)]
#[repr(C)]
struct IoStatusBlock {
    status_or_pointer: usize,
    information: usize,
}

#[repr(C)]
struct RenameInformation {
    replace_if_exists: u8,
    root_directory: RawHandle,
    file_name_length: u32,
    file_name: [u16; 1],
}

const _: () = assert!(std::mem::align_of::<RenameInformation>() == std::mem::align_of::<usize>());

#[derive(Default, PartialEq, Eq)]
#[repr(C)]
pub(crate) struct FileIdentity {
    volume_serial: u64,
    file_id: [u8; 16],
}

#[link(name = "kernel32")]
unsafe extern "system" {
    fn ReOpenFile(original: RawHandle, access: u32, sharing: u32, flags: u32) -> RawHandle;
    fn GetFileInformationByHandleEx(
        handle: RawHandle,
        class: i32,
        information: *mut c_void,
        length: u32,
    ) -> i32;
}

#[link(name = "ntdll")]
unsafe extern "system" {
    fn NtCreateFile(
        handle: *mut RawHandle,
        access: u32,
        attributes: *mut ObjectAttributes,
        status: *mut IoStatusBlock,
        allocation_size: *mut i64,
        file_attributes: u32,
        share: u32,
        disposition: u32,
        options: u32,
        ea_buffer: *mut c_void,
        ea_length: u32,
    ) -> i32;
    fn NtSetInformationFile(
        handle: RawHandle,
        status: *mut IoStatusBlock,
        information: *mut c_void,
        length: u32,
        class: u32,
    ) -> i32;
    fn RtlNtStatusToDosError(status: i32) -> u32;
}

fn nt_result(status: i32) -> io::Result<()> {
    if status >= 0 {
        Ok(())
    } else {
        // SAFETY: This conversion takes an NTSTATUS value and has no pointer arguments.
        Err(io::Error::from_raw_os_error(
            unsafe { RtlNtStatusToDosError(status) } as i32,
        ))
    }
}

fn encode_leaf(name: &OsStr) -> io::Result<Vec<u16>> {
    const MAX_UNITS: usize = u16::MAX as usize / size_of::<u16>();
    let wide: Vec<_> = name.encode_wide().take(MAX_UNITS + 1).collect();
    if wide.is_empty()
        || wide.len() > MAX_UNITS
        || name == "."
        || name == ".."
        || wide
            .iter()
            .any(|unit| matches!(unit, 0 | 0x2f | 0x5c | 0x3a))
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "record publication needs a single Windows file name",
        ));
    }
    Ok(wide)
}

pub(super) fn check_destination_name(name: &OsStr) -> io::Result<()> {
    encode_leaf(name).map(|_| ())
}

pub(crate) fn open_relative(
    directory: &File,
    name: &OsStr,
    access: u32,
    share: u32,
    disposition: u32,
    options: u32,
) -> io::Result<File> {
    let mut wide = encode_leaf(name)?;
    let length = u16::try_from(size_of_val(wide.as_slice())).expect("checked name length");
    let mut name = UnicodeString {
        length,
        maximum_length: length,
        buffer: wide.as_mut_ptr(),
    };
    let mut attributes = ObjectAttributes {
        length: size_of::<ObjectAttributes>() as u32,
        root_directory: directory.as_raw_handle(),
        object_name: &mut name,
        attributes: OBJ_CASE_INSENSITIVE | OBJ_DONT_REPARSE,
        security_descriptor: ptr::null_mut(),
        security_quality_of_service: ptr::null_mut(),
    };
    let mut status = IoStatusBlock::default();
    let mut handle = ptr::null_mut();
    // SAFETY: The live directory and counted UTF-16 name remain valid for
    // the synchronous call. All optional pointers are null.
    nt_result(unsafe {
        NtCreateFile(
            &mut handle,
            access | SYNCHRONIZE,
            &mut attributes,
            &mut status,
            ptr::null_mut(),
            0,
            share,
            disposition,
            options | FILE_SYNCHRONOUS_IO_NONALERT,
            ptr::null_mut(),
            0,
        )
    })?;
    if handle.is_null() {
        return Err(io::Error::other(
            "NtCreateFile returned no publication handle",
        ));
    }
    // SAFETY: A successful NtCreateFile transfers ownership of a new handle.
    Ok(unsafe { File::from_raw_handle(handle) })
}

pub(crate) fn require_directory(file: &File) -> io::Result<()> {
    let metadata = file.metadata()?;
    if metadata.is_dir() && metadata.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT == 0 {
        Ok(())
    } else {
        Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "record publication needs an ordinary directory",
        ))
    }
}

fn open_path_directory(path: &Path, flags: u32) -> io::Result<File> {
    let directory = File::options()
        .access_mode(DIRECTORY_ACCESS)
        .share_mode(DIRECTORY_SHARING)
        .custom_flags(FILE_FLAG_BACKUP_SEMANTICS | flags)
        .open(path)?;
    require_directory(&directory)?;
    Ok(directory)
}

pub(super) fn snapshot_parent(path: &Path) -> io::Result<File> {
    // Resolve the caller's ordinary symlinks before the physical path is bound.
    open_path_directory(path, 0)
}

pub(crate) fn directory_identity(directory: &File) -> io::Result<FileIdentity> {
    let mut identity = FileIdentity::default();
    // SAFETY: FileIdInfo writes one FILE_ID_INFO to the live, aligned buffer.
    let ok = unsafe {
        GetFileInformationByHandleEx(
            directory.as_raw_handle(),
            FILE_ID_INFO_CLASS,
            ptr::from_mut(&mut identity).cast(),
            size_of::<FileIdentity>() as u32,
        )
    };
    if ok == 0 {
        return Err(io::Error::last_os_error());
    }
    if identity.file_id == [0; 16] {
        return Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "record publication needs a stable Windows directory file ID",
        ));
    }
    Ok(identity)
}

fn open_relative_directory(directory: &File, name: &OsStr, disposition: u32) -> io::Result<File> {
    let child = open_relative(
        directory,
        name,
        DIRECTORY_ACCESS,
        DIRECTORY_SHARING,
        disposition,
        FILE_DIRECTORY_FILE,
    )?;
    require_directory(&child)?;
    Ok(child)
}

pub(crate) fn inspect_entry(directory: &File, name: &OsStr) -> io::Result<Option<File>> {
    match open_relative(
        directory,
        name,
        FILE_READ_ATTRIBUTES,
        DIRECTORY_SHARING | FILE_SHARE_DELETE,
        FILE_OPEN,
        FILE_OPEN_REPARSE_POINT,
    ) {
        Ok(entry) => Ok(Some(entry)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

fn outside_reservation(
    directory: &File,
    name: &OsStr,
    reserved: &OsStr,
    disposition: u32,
) -> io::Result<File> {
    if name.eq_ignore_ascii_case(reserved) {
        return Err(reserved_record_destination());
    }
    let child = open_relative_directory(directory, name, disposition)?;
    if let Some(reservation) = inspect_entry(directory, reserved)? {
        let metadata = reservation.metadata()?;
        if metadata.is_dir()
            && metadata.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT == 0
            && directory_identity(&child)? == directory_identity(&reservation)?
        {
            return Err(reserved_record_destination());
        }
    }
    Ok(child)
}

fn changed_record_parent() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        "record destination parent changed during preparation",
    )
}

fn bind_destination(parent: &ResolvedRecordParent, reserved: &OsStr) -> io::Result<File> {
    let mut parts = parent.canonical.components();
    let (Some(Component::Prefix(prefix)), Some(Component::RootDir)) = (parts.next(), parts.next())
    else {
        return Err(changed_record_parent());
    };
    let mut root = prefix.as_os_str().to_os_string();
    root.push("\\");
    let mut directory = open_path_directory(Path::new(&root), FILE_FLAG_OPEN_REPARSE_POINT)?;
    for part in parts {
        let Component::Normal(name) = part else {
            return Err(changed_record_parent());
        };
        directory = outside_reservation(&directory, name, reserved, FILE_OPEN)?;
    }
    if directory_identity(&directory)? != directory_identity(&parent.original)? {
        return Err(changed_record_parent());
    }
    for name in &parent.missing {
        directory = match outside_reservation(&directory, name, reserved, FILE_CREATE) {
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                return Err(io::Error::new(
                    io::ErrorKind::WouldBlock,
                    "record parent appeared during preparation, retry from the requested path",
                ));
            }
            result => result?,
        };
    }
    Ok(directory)
}

fn publishable_entry_exists(directory: &File, name: &OsStr) -> io::Result<bool> {
    let Some(entry) = inspect_entry(directory, name)? else {
        return Ok(false);
    };
    let kind = entry.metadata()?.file_type();
    if kind.is_file() || kind.is_symlink_file() {
        Ok(true)
    } else if kind.is_dir() {
        Err(io::Error::new(
            io::ErrorKind::IsADirectory,
            "record destination is a directory",
        ))
    } else {
        Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "record destination does not name a replaceable file entry",
        ))
    }
}

fn require_protected_directory(directory: &File) -> io::Result<()> {
    // SAFETY: The live directory handle is borrowed. ReOpenFile opens the same
    // directory by handle with the access needed to read its security descriptor.
    let security = unsafe {
        ReOpenFile(
            directory.as_raw_handle(),
            READ_CONTROL | FILE_READ_ATTRIBUTES,
            DIRECTORY_SHARING,
            FILE_FLAG_BACKUP_SEMANTICS,
        )
    };
    if security == INVALID_HANDLE_VALUE {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: ReOpenFile returned a fresh handle owned by this caller.
    let security = unsafe { File::from_raw_handle(security) };
    require_protected(&security)
}

pub(super) struct RecordDirectory {
    destination: File,
    install: RecordInstall,
    staging: File,
    staging_path: PathBuf,
}

impl RecordDirectory {
    pub(super) fn open(
        parent: &ResolvedRecordParent,
        destination_name: &OsStr,
    ) -> io::Result<Self> {
        let reserved = OsStr::new(RECORD_STAGING_DIRECTORY);
        let destination = bind_destination(parent, reserved)?;
        let exists = publishable_entry_exists(&destination, destination_name)?;
        let install = RecordInstall::prepare(exists, require_protected_directory(&destination))?;
        let staging = open_relative_directory(&destination, reserved, FILE_OPEN_IF)?;
        // An automatically generated short alias may now name the reservation.
        publishable_entry_exists(&destination, destination_name)?;
        if !matches!(install, RecordInstall::Create) {
            require_protected_directory(&staging)?;
        }
        Ok(Self {
            destination,
            install,
            staging,
            staging_path: parent.destination_parent().join(reserved),
        })
    }

    pub(super) fn staging_path(&self) -> &Path {
        &self.staging_path
    }

    pub(super) fn create(&self, name: &OsStr) -> io::Result<File> {
        // Exclusive creation and no sharing protect the staged handle during writes.
        // GENERIC_WRITE includes READ_CONTROL for inspecting the new file.
        let file = open_relative(
            &self.staging,
            name,
            GENERIC_WRITE | DELETE,
            0,
            FILE_CREATE,
            FILE_NON_DIRECTORY_FILE,
        )?;
        if !matches!(self.install, RecordInstall::Create)
            && let Err(error) = require_protected(&file)
        {
            let _ = remove_file(&file);
            return Err(error);
        }
        Ok(file)
    }

    pub(super) fn install(
        &self,
        file: &File,
        _temporary: &OsStr,
        destination: &OsStr,
    ) -> io::Result<()> {
        self.install.install(|replace| {
            if replace {
                require_protected_directory(&self.destination)?;
                publishable_entry_exists(&self.destination, destination)?;
            }
            if !matches!(self.install, RecordInstall::Create) {
                require_protected_directory(&self.staging)?;
                // The file keeps its own DACL across a same-volume rename.
                require_protected(file)?;
            } else if require_protected_directory(&self.destination).is_ok() {
                // Sharing restrictions on the staged file do not prevent an
                // open with WRITE_DAC when its ACL grants that access.
                return Err(io::Error::new(
                    io::ErrorKind::WouldBlock,
                    "record destination became protected, retry with a fresh staged file",
                ));
            }
            rename_file(file, &self.destination, destination, replace)
        })
    }

    pub(super) fn remove(&self, file: &File, _name: &OsStr) {
        let _ = remove_file(file);
    }
}

pub(crate) fn rename_file(
    file: &File,
    directory: &File,
    name: &OsStr,
    replace: bool,
) -> io::Result<()> {
    let wide = encode_leaf(name)?;
    let name_bytes = size_of_val(wide.as_slice());
    let length = size_of::<RenameInformation>() + name_bytes;
    let mut storage = vec![0_usize; length.div_ceil(size_of::<usize>())];

    let buffer = storage.as_mut_ptr().cast::<u8>();
    let info = buffer.cast::<RenameInformation>();
    // SAFETY: The word allocation aligns the C header and has room for
    // the UTF-16 name at its trailing field's offset. The checked name
    // size fits both native byte counts.
    unsafe {
        ptr::addr_of_mut!((*info).replace_if_exists).write(u8::from(replace));
        ptr::addr_of_mut!((*info).root_directory).write(directory.as_raw_handle());
        ptr::addr_of_mut!((*info).file_name_length).write(name_bytes as u32);
        let target = buffer.add(std::mem::offset_of!(RenameInformation, file_name));
        ptr::copy_nonoverlapping(wide.as_ptr(), target.cast::<u16>(), wide.len());
    }
    let start = Instant::now();
    loop {
        let mut status = IoStatusBlock::default();
        // SAFETY: Set-information calls are synchronous. Both handles and
        // the initialized, word-aligned buffer remain live until return.
        let result = unsafe {
            NtSetInformationFile(
                file.as_raw_handle(),
                &mut status,
                buffer.cast(),
                length as u32,
                FILE_RENAME_INFORMATION,
            )
        };
        // A concurrent publisher may just have installed the target and
        // still be closing its exclusive handle.
        if !matches!(
            result,
            STATUS_ACCESS_DENIED | STATUS_SHARING_VIOLATION | STATUS_DELETE_PENDING
        ) || start.elapsed() >= Duration::from_millis(100)
        {
            return nt_result(result);
        }
        thread::sleep(Duration::from_millis(2));
    }
}

pub(crate) fn remove_file(file: &File) -> io::Result<()> {
    let mut status = IoStatusBlock::default();
    let mut delete = 1_u8;
    // SAFETY: A synchronous set-information call borrows the live file
    // handle and a one-byte FILE_DISPOSITION_INFORMATION. Closing the
    // caller's handle completes deletion of that exact file.
    let result = unsafe {
        NtSetInformationFile(
            file.as_raw_handle(),
            &mut status,
            ptr::from_mut(&mut delete).cast(),
            size_of::<u8>() as u32,
            FILE_DISPOSITION_INFORMATION,
        )
    };
    nt_result(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::terminal_bernstein::{PendingRecord, record_test_directory};
    use std::{fs, process::Command};

    fn icacls(path: &Path, args: &[&str]) {
        let result = Command::new("icacls.exe")
            .arg(path)
            .args(args)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "icacls failed: {} {}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        );
    }

    #[test]
    fn protected_replacement_rejects_inheritable_staging_write_access() {
        let directory = record_test_directory("windows-stage-inheritable-dacl");
        require_protected_directory(&snapshot_parent(&directory).unwrap()).unwrap();
        let destination = directory.join("record.bin");
        fs::write(&destination, b"existing record").unwrap();
        let staging = directory.join(RECORD_STAGING_DIRECTORY);
        fs::create_dir(&staging).unwrap();
        // BUILTIN\Guests receives write access to child files only.
        icacls(&staging, &["/grant", "*S-1-5-32-546:(OI)(IO)(WD,AD)"]);
        let probe = staging.join("probe.bin");
        fs::write(&probe, b"normal child inheritance").unwrap();
        let error = require_protected(&File::open(&probe).unwrap()).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
        fs::remove_file(&probe).unwrap();

        let Err(error) = PendingRecord::create(&destination) else {
            panic!("prepared a replacement with inheritable staging write access");
        };
        assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
        assert_eq!(fs::read(&destination).unwrap(), b"existing record");
        assert_eq!(fs::read_dir(&staging).unwrap().count(), 0);
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn shared_initial_creation_keeps_inherited_access_and_preserves_the_first_record() {
        let directory = record_test_directory("windows-shared-initial-create");
        icacls(&directory, &["/grant", "*S-1-5-32-546:(OI)(CI)(WD,AD)"]);
        let destination = directory.join("record.bin");
        let first = PendingRecord::create(&destination).unwrap();
        let second = PendingRecord::create(&destination).unwrap();

        first.publish(b"first record").unwrap();
        let error = second.publish(b"second record").unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::AlreadyExists);
        assert_eq!(fs::read(&destination).unwrap(), b"first record");
        let error = require_protected(&File::open(&destination).unwrap()).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
        assert_eq!(
            fs::read_dir(directory.join(RECORD_STAGING_DIRECTORY))
                .unwrap()
                .count(),
            0
        );
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn a_shared_preparation_retries_when_the_destination_becomes_protected() {
        let directory = record_test_directory("windows-parent-became-protected");
        icacls(&directory, &["/grant", "*S-1-5-32-546:(WD,AD)"]);
        let destination = directory.join("record.bin");
        let pending = PendingRecord::create(&destination).unwrap();
        let temporary = pending.temporary.clone();
        icacls(&directory, &["/remove:g", "*S-1-5-32-546"]);
        require_protected_directory(&snapshot_parent(&directory).unwrap()).unwrap();

        let error = pending.publish(b"first attempt").unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::WouldBlock);
        assert!(!destination.exists());
        assert!(!temporary.exists());
        PendingRecord::create(&destination)
            .unwrap()
            .publish(b"published from protected staging")
            .unwrap();
        assert_eq!(
            fs::read(&destination).unwrap(),
            b"published from protected staging"
        );
        fs::remove_dir_all(directory).unwrap();
    }
}
