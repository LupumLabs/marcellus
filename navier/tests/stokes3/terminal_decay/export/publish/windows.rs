use super::rebound;
use crate::terminal_bernstein::publication::{
    FileIdentity, directory_identity, inspect_entry, open_relative, remove_file, rename_file,
    require_directory,
};
use std::{
    ffi::OsStr,
    fs::File,
    io::{self, ErrorKind},
    os::windows::fs::{MetadataExt, OpenOptionsExt},
    path::Path,
};

const FILE_TRAVERSE: u32 = 0x0020;
const FILE_READ_ATTRIBUTES: u32 = 0x0080;
const DELETE: u32 = 0x0001_0000;
const READ_CONTROL: u32 = 0x0002_0000;
const GENERIC_READ: u32 = 0x8000_0000;
const GENERIC_WRITE: u32 = 0x4000_0000;
const DIRECTORY_ACCESS: u32 = FILE_TRAVERSE | FILE_READ_ATTRIBUTES | READ_CONTROL;
const DIRECTORY_SHARING: u32 = 0x0003; // FILE_SHARE_READ | FILE_SHARE_WRITE
const FILE_SHARING: u32 = DIRECTORY_SHARING | 0x0004; // Also FILE_SHARE_DELETE.
const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0400;
const FILE_FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;

const FILE_OPEN: u32 = 1;
const FILE_CREATE: u32 = 2;
const FILE_OPEN_IF: u32 = 3;
const FILE_DIRECTORY_FILE: u32 = 0x0001;
const FILE_NON_DIRECTORY_FILE: u32 = 0x0040;

pub(super) type Identity = FileIdentity;

pub(super) fn identity(file: &File) -> io::Result<Identity> {
    directory_identity(file)
}

pub(super) fn open_root(path: &Path) -> io::Result<File> {
    let directory = File::options()
        .access_mode(DIRECTORY_ACCESS)
        .share_mode(DIRECTORY_SHARING)
        .custom_flags(FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT)
        .open(path)?;
    require_directory(&directory)?;
    Ok(directory)
}

pub(super) fn create_root(path: &Path) -> io::Result<File> {
    std::fs::create_dir_all(path)?;
    open_root(path)
}

fn relative_directory(
    parent: &File,
    name: &str,
    access: u32,
    disposition: u32,
) -> io::Result<File> {
    let directory = open_relative(
        parent,
        OsStr::new(name),
        access,
        DIRECTORY_SHARING,
        disposition,
        FILE_DIRECTORY_FILE,
    )?;
    require_directory(&directory)?;
    Ok(directory)
}

pub(super) fn ensure_generations(parent: &File, name: &str) -> io::Result<File> {
    relative_directory(parent, name, DIRECTORY_ACCESS, FILE_OPEN_IF)
}

pub(super) fn open_generation(parent: &File, name: &str) -> io::Result<File> {
    relative_directory(parent, name, DIRECTORY_ACCESS, FILE_OPEN)
}

pub(super) fn create_stage(parent: &File, name: &str) -> io::Result<File> {
    relative_directory(parent, name, DIRECTORY_ACCESS | DELETE, FILE_CREATE)
}

pub(super) fn create_records(parent: &File, name: &str) -> io::Result<File> {
    relative_directory(parent, name, DIRECTORY_ACCESS | DELETE, FILE_CREATE)
}

fn relative_file(
    parent: &File,
    name: &str,
    access: u32,
    share: u32,
    disposition: u32,
) -> io::Result<File> {
    let file = open_relative(
        parent,
        OsStr::new(name),
        access,
        share,
        disposition,
        FILE_NON_DIRECTORY_FILE,
    )?;
    let metadata = file.metadata()?;
    if !metadata.is_file() || metadata.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
        return Err(io::Error::new(
            ErrorKind::InvalidData,
            "decay publication needs an ordinary file",
        ));
    }
    Ok(file)
}

pub(super) fn open_lock(parent: &File, name: &str) -> io::Result<File> {
    relative_file(
        parent,
        name,
        GENERIC_READ | GENERIC_WRITE,
        DIRECTORY_SHARING,
        FILE_OPEN_IF,
    )
}

pub(super) fn open_record(parent: &File, name: &str) -> io::Result<File> {
    relative_file(parent, name, GENERIC_READ, FILE_SHARING, FILE_OPEN)
}

pub(super) fn create_record(parent: &File, name: &str) -> io::Result<File> {
    relative_file(
        parent,
        name,
        GENERIC_WRITE | DELETE,
        FILE_SHARING,
        FILE_CREATE,
    )
}

fn check_identity(parent: &File, name: &str, expected: &Identity) -> io::Result<()> {
    if let Some(entry) = inspect_entry(parent, OsStr::new(name))?
        && identity(&entry)? == *expected
    {
        return Ok(());
    }
    Err(rebound(name))
}

pub(super) fn check_entry(parent: &File, name: &str, expected: &File) -> io::Result<()> {
    check_identity(parent, name, &identity(expected)?)
}

pub(super) fn check_record(parent: &File, name: &str, expected: &Identity) -> io::Result<()> {
    check_identity(parent, name, expected)
}

pub(super) fn install(
    source_parent: &File,
    name: &str,
    source: &File,
    destination_parent: &File,
    destination_name: &str,
    replace: bool,
) -> io::Result<()> {
    check_entry(source_parent, name, source)?;
    rename_file(
        source,
        destination_parent,
        OsStr::new(destination_name),
        replace,
    )
}

pub(super) fn remove(parent: &File, name: &str, file: &File) -> io::Result<()> {
    check_entry(parent, name, file)?;
    remove_file(file)
}

pub(super) fn remove_record(parent: &File, name: &str, expected: &Identity) -> io::Result<()> {
    let file = relative_file(
        parent,
        name,
        DELETE | FILE_READ_ATTRIBUTES,
        FILE_SHARING,
        FILE_OPEN,
    )?;
    if identity(&file)? != *expected {
        return Err(rebound(name));
    }
    remove_file(&file)
}
