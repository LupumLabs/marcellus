//! Protection checks on the same handles used for publication.

use std::{
    fs::{DirBuilder, File},
    io,
    path::{Path, PathBuf},
};

#[cfg(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
fn denied(reason: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::PermissionDenied, reason)
}

pub(crate) fn fixture_temp_dir() -> PathBuf {
    #[cfg(target_vendor = "apple")]
    {
        // An overridden TMPDIR may be on a volume that ignores ownership.
        apple::user_temp_dir().expect("cannot locate the macOS user temporary directory")
    }
    #[cfg(not(target_vendor = "apple"))]
    {
        std::env::temp_dir()
    }
}

/// Makes a directory that no other account may write to, whatever the umask.
pub(crate) fn create_fixture_dir(path: &Path) {
    let mut builder = DirBuilder::new();
    builder.recursive(false);
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    builder.create(path).unwrap();
}

/// Many accounts let their group write by default.
#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn publication_works_under_a_group_writable_umask() {
    // The umask belongs to the process, so other tests must not share this one.
    let child = std::process::Command::new("sh")
        .args(["-c", r#"umask 0002 && exec "$0" --exact "$@""#])
        .arg(std::env::current_exe().unwrap())
        .args([
            "terminal_bernstein::concurrent_publishers_can_bind_a_missing_parent_in_a_protected_directory",
            "terminal_bernstein::missing_record_parents_preserve_dot_and_symlink_resolution",
            "terminal_bernstein::staging_directory_aliases_are_refused_and_ordinary_symlinks_are_replaceable",
            "terminal_decay::export::publish::tests::a_conflicting_existing_generation_is_preserved_and_refused",
        ])
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&child.stdout);
    let errors = String::from_utf8_lossy(&child.stderr);
    assert!(child.status.success(), "{report}{errors}");
    assert!(report.contains("4 passed"), "{report}{errors}");
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
pub(crate) fn require_protected(file: &File) -> io::Result<()> {
    use std::os::unix::fs::MetadataExt;

    let metadata = file.metadata()?;
    // SAFETY: geteuid takes no pointers and returns the effective UID.
    if metadata.uid() != unsafe { libc::geteuid() } {
        return Err(denied(
            "publication entry must be owned by the publishing account",
        ));
    }
    if metadata.mode() & 0o022 != 0 {
        return Err(denied(
            "publication entry must have no group or other write permission",
        ));
    }
    #[cfg(target_vendor = "apple")]
    apple::require_enforced_ownership_and_no_acl(file)?;
    #[cfg(target_os = "freebsd")]
    freebsd::require_mode_acl(file)?;
    Ok(())
}

#[cfg(all(
    unix,
    not(any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "freebsd"
    ))
))]
pub(crate) fn require_protected(_file: &File) -> io::Result<()> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "cannot verify publication directory protection on this Unix target",
    ))
}

#[cfg(target_vendor = "apple")]
mod apple {
    use super::{File, denied, io};
    use std::{
        ffi::{CStr, OsStr},
        mem::MaybeUninit,
        os::{fd::AsRawFd, unix::ffi::OsStrExt},
        path::PathBuf,
    };

    const ACL_TYPE_EXTENDED: libc::c_uint = 0x100;

    unsafe extern "C" {
        fn acl_get_fd_np(fd: libc::c_int, kind: libc::c_uint) -> *mut libc::c_void;
        fn acl_free(acl: *mut libc::c_void) -> libc::c_int;
    }

    pub(super) fn user_temp_dir() -> io::Result<PathBuf> {
        let mut bytes = [0_u8; libc::PATH_MAX as usize];
        // SAFETY: The buffer is writable for the supplied capacity.
        let length = unsafe {
            libc::confstr(
                libc::_CS_DARWIN_USER_TEMP_DIR,
                bytes.as_mut_ptr().cast(),
                bytes.len(),
            )
        };
        if length == 0 {
            return Err(io::Error::last_os_error());
        }
        let path = bytes
            .get(..length)
            .and_then(|bytes| CStr::from_bytes_with_nul(bytes).ok())
            .ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid user temporary directory",
                )
            })?;
        Ok(PathBuf::from(OsStr::from_bytes(path.to_bytes())))
    }

    pub(super) fn require_enforced_ownership_and_no_acl(file: &File) -> io::Result<()> {
        let fd = file.as_raw_fd();
        let mut filesystem = MaybeUninit::<libc::statfs>::uninit();
        // SAFETY: fstatfs borrows the descriptor and initializes the buffer on success.
        if unsafe { libc::fstatfs(fd, filesystem.as_mut_ptr()) } != 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: fstatfs reported success.
        if unsafe { filesystem.assume_init() }.f_flags & libc::MNT_IGNORE_OWNERSHIP as u32 != 0 {
            return Err(denied(
                "publication requires a volume that enforces ownership",
            ));
        }

        // Darwin extended ACLs can grant rights independently of the mode bits.
        // SAFETY: acl_get_fd_np borrows the live descriptor.
        let acl = unsafe { acl_get_fd_np(fd, ACL_TYPE_EXTENDED) };
        if acl.is_null() {
            let error = io::Error::last_os_error();
            if error.raw_os_error() == Some(libc::ENOENT) {
                return Ok(());
            }
            return Err(io::Error::new(
                error.kind(),
                format!("cannot inspect publication extended ACL: {error}"),
            ));
        }
        // SAFETY: acl_get_fd_np allocated this ACL for the caller.
        unsafe { acl_free(acl) };
        Err(denied("publication entry must have no extended ACL"))
    }
}

#[cfg(target_os = "freebsd")]
mod freebsd {
    use super::{File, denied, io};
    use std::os::fd::AsRawFd;

    const ACL_TYPE_NFS4: libc::c_int = 4;

    unsafe extern "C" {
        fn acl_get_fd_np(fd: libc::c_int, kind: libc::c_int) -> *mut libc::c_void;
        fn acl_is_trivial_np(acl: *mut libc::c_void, trivial: *mut libc::c_int) -> libc::c_int;
        fn acl_free(acl: *mut libc::c_void) -> libc::c_int;
    }

    pub(super) fn require_mode_acl(file: &File) -> io::Result<()> {
        let fd = file.as_raw_fd();
        // SAFETY: Both calls borrow the live descriptor. A positive pathconf
        // result means NFSv4 ACLs, whose permissions need not match the mode.
        match unsafe { libc::fpathconf(fd, libc::_PC_ACL_NFS4) } {
            0 => return Ok(()),
            n if n > 0 => {}
            _ => return Err(io::Error::last_os_error()),
        }
        let acl = unsafe { acl_get_fd_np(fd, ACL_TYPE_NFS4) };
        if acl.is_null() {
            return Err(io::Error::last_os_error());
        }
        let mut trivial = 0;
        // SAFETY: The allocated ACL and out parameter are live for both calls.
        let result = unsafe { acl_is_trivial_np(acl, &mut trivial) };
        let error = (result != 0).then(io::Error::last_os_error);
        unsafe { acl_free(acl) };
        if let Some(error) = error {
            return Err(error);
        }
        if trivial == 0 {
            return Err(denied(
                "publication entry must have no nontrivial NFSv4 ACL",
            ));
        }
        Ok(())
    }
}

#[cfg(windows)]
pub(crate) use windows::require_protected;

#[cfg(windows)]
mod windows {
    use super::{File, denied, io};
    use std::{
        ffi::c_void,
        os::windows::io::{AsRawHandle, RawHandle},
        ptr,
    };

    const FILE_PERSISTENT_ACLS: u32 = 0x0008;
    const SE_FILE_OBJECT: i32 = 1;
    const OWNER_SECURITY_INFORMATION: u32 = 1;
    const DACL_SECURITY_INFORMATION: u32 = 4;
    const TOKEN_USER: i32 = 1;
    const ERROR_INSUFFICIENT_BUFFER: i32 = 122;
    const ACCESS_ALLOWED_ACE: u8 = 0;
    const ACCESS_DENIED_ACE: u8 = 1;
    const INHERIT_ONLY_ACE: u8 = 0x08;
    const WIN_CREATOR_OWNER_SID: i32 = 3;
    const WIN_LOCAL_SYSTEM_SID: i32 = 22;
    const WIN_BUILTIN_ADMINISTRATORS_SID: i32 = 26;
    // List/read, traverse, read control, synchronize, generic read/execute.
    const READ_ONLY_ACCESS: u32 = 0xA012_00A9;

    type Sid = *mut c_void;

    #[repr(C)]
    struct Acl {
        revision: u8,
        reserved1: u8,
        size: u16,
        ace_count: u16,
        reserved2: u16,
    }

    #[repr(C)]
    struct AceHeader {
        typ: u8,
        flags: u8,
        size: u16,
    }

    #[repr(C)]
    struct TokenUser {
        sid: Sid,
        attributes: u32,
    }

    #[link(name = "advapi32")]
    unsafe extern "system" {
        fn GetSecurityInfo(
            handle: RawHandle,
            object_type: i32,
            security_info: u32,
            owner: *mut Sid,
            group: *mut Sid,
            dacl: *mut *mut Acl,
            sacl: *mut *mut Acl,
            descriptor: *mut *mut c_void,
        ) -> u32;
        fn GetTokenInformation(
            token: RawHandle,
            info_class: i32,
            out: *mut c_void,
            capacity: u32,
            size: *mut u32,
        ) -> i32;
        fn CreateWellKnownSid(typ: i32, domain: Sid, sid: Sid, size: *mut u32) -> i32;
        fn EqualSid(lhs: Sid, rhs: Sid) -> i32;
        fn IsValidSid(sid: Sid) -> i32;
        fn IsValidAcl(acl: *mut Acl) -> i32;
        fn GetAce(acl: *mut Acl, index: u32, ace: *mut *mut c_void) -> i32;
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn LocalFree(allocation: *mut c_void) -> *mut c_void;
        fn GetVolumeInformationByHandleW(
            file: RawHandle,
            volume: *mut u16,
            volume_size: u32,
            serial: *mut u32,
            max_component: *mut u32,
            flags: *mut u32,
            filesystem: *mut u16,
            filesystem_size: u32,
        ) -> i32;
    }

    #[derive(Default)]
    struct SecurityDescriptor(*mut c_void);

    impl Drop for SecurityDescriptor {
        fn drop(&mut self) {
            // SAFETY: This pointer is null or the allocation from GetSecurityInfo.
            unsafe { LocalFree(self.0) };
        }
    }

    fn effective_user() -> io::Result<Vec<usize>> {
        // The GetCurrentThreadEffectiveToken pseudo-handle needs no CloseHandle.
        let token = -6_isize as RawHandle;
        let mut length = 0;
        // SAFETY: The first call asks only for the required buffer size.
        unsafe { GetTokenInformation(token, TOKEN_USER, ptr::null_mut(), 0, &mut length) };
        let error = io::Error::last_os_error();
        if error.raw_os_error() != Some(ERROR_INSUFFICIENT_BUFFER)
            || (length as usize) < size_of::<TokenUser>()
        {
            return Err(error);
        }
        let mut storage = vec![0_usize; (length as usize).div_ceil(size_of::<usize>())];
        // SAFETY: The aligned storage has capacity for the requested token information.
        if unsafe {
            GetTokenInformation(
                token,
                TOKEN_USER,
                storage.as_mut_ptr().cast(),
                length,
                &mut length,
            )
        } == 0
        {
            return Err(io::Error::last_os_error());
        }
        Ok(storage)
    }

    fn well_known_sid(kind: i32) -> io::Result<[u32; 17]> {
        // SECURITY_MAX_SID_SIZE is 68 bytes, aligned for the sub-authorities.
        let mut sid = [0_u32; 17];
        let mut size = size_of_val(&sid) as u32;
        // SAFETY: The output is a live, aligned buffer of the supplied size.
        if unsafe { CreateWellKnownSid(kind, ptr::null_mut(), sid.as_mut_ptr().cast(), &mut size) }
            == 0
        {
            return Err(io::Error::last_os_error());
        }
        Ok(sid)
    }

    pub(crate) fn require_protected(file: &File) -> io::Result<()> {
        let handle = file.as_raw_handle();
        let mut flags = 0;
        // SAFETY: The volume query borrows the handle and writes only the requested flags.
        if unsafe {
            GetVolumeInformationByHandleW(
                handle,
                ptr::null_mut(),
                0,
                ptr::null_mut(),
                ptr::null_mut(),
                &mut flags,
                ptr::null_mut(),
                0,
            )
        } == 0
        {
            return Err(io::Error::last_os_error());
        }
        if flags & FILE_PERSISTENT_ACLS == 0 {
            return Err(denied(
                "publication requires a volume with persistent Windows ACLs",
            ));
        }

        let (mut owner, mut dacl) = (ptr::null_mut(), ptr::null_mut());
        let mut descriptor = SecurityDescriptor::default();
        // SAFETY: The out parameters are initialized on success, and the descriptor
        // owns the memory referenced by the owner SID and DACL until the end of this call.
        let result = unsafe {
            GetSecurityInfo(
                handle,
                SE_FILE_OBJECT,
                OWNER_SECURITY_INFORMATION | DACL_SECURITY_INFORMATION,
                &mut owner,
                ptr::null_mut(),
                &mut dacl,
                ptr::null_mut(),
                &mut descriptor.0,
            )
        };
        if result != 0 {
            return Err(io::Error::from_raw_os_error(result as i32));
        }
        let user = effective_user()?;
        // SAFETY: GetTokenInformation initialized a TokenUser at the start of this allocation.
        let user_sid = unsafe { (*user.as_ptr().cast::<TokenUser>()).sid };
        // SAFETY: Both SIDs are in live OS-populated buffers. A missing owner is rejected.
        if owner.is_null() || unsafe { EqualSid(user_sid, owner) } == 0 {
            return Err(denied(
                "publication entry must be owned by the publishing account",
            ));
        }
        // SAFETY: A non-null DACL points into the live security descriptor.
        if dacl.is_null() || unsafe { IsValidAcl(dacl) } == 0 {
            return Err(denied(
                "publication entry must have a valid, non-null Windows DACL",
            ));
        }

        let mut system = well_known_sid(WIN_LOCAL_SYSTEM_SID)?;
        let mut administrators = well_known_sid(WIN_BUILTIN_ADMINISTRATORS_SID)?;
        let mut creator = well_known_sid(WIN_CREATOR_OWNER_SID)?;
        let trusted = [
            user_sid,
            system.as_mut_ptr().cast(),
            administrators.as_mut_ptr().cast(),
        ];
        // SAFETY: The validated DACL remains live for every ACE lookup.
        for index in 0..u32::from(unsafe { (*dacl).ace_count }) {
            let mut entry = ptr::null_mut();
            if unsafe { GetAce(dacl, index, &mut entry) } == 0 {
                return Err(io::Error::last_os_error());
            }
            // SAFETY: GetAce returned a live ACE inside the validated DACL.
            let header = unsafe { &*entry.cast::<AceHeader>() };
            if header.typ == ACCESS_DENIED_ACE {
                continue;
            }
            if header.typ != ACCESS_ALLOWED_ACE || header.size < 16 {
                return Err(denied(
                    "publication entry has an unsupported Windows DACL entry",
                ));
            }
            // An ACCESS_ALLOWED_ACE has a four-byte mask followed by a variable SID.
            let bytes = entry.cast::<u8>();
            let mask = unsafe { bytes.add(4).cast::<u32>().read_unaligned() };
            let authorities = unsafe { usize::from(*bytes.add(9)) };
            let sid = unsafe { bytes.add(8).cast() };
            if usize::from(header.size) < 16 + authorities * 4 || unsafe { IsValidSid(sid) } == 0 {
                return Err(denied(
                    "publication entry has an invalid Windows DACL principal",
                ));
            }
            // An inherit-only CREATOR OWNER grant follows the owner of a child.
            // Only trusted principals may create children, and any reused child is
            // checked separately. Check all other grants, including inherited ones.
            let creator_only = header.flags & INHERIT_ONLY_ACE != 0
                && unsafe { EqualSid(sid, creator.as_mut_ptr().cast()) } != 0;
            if mask & !READ_ONLY_ACCESS != 0
                && !creator_only
                && !trusted
                    .iter()
                    .any(|&principal| unsafe { EqualSid(sid, principal) } != 0)
            {
                return Err(denied(
                    "publication Windows DACL grants write access to another account",
                ));
            }
        }
        Ok(())
    }
}
