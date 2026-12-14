//! Descriptor-based admission for native terminal replay inputs.

use navier::cartesian::BERNSTEIN_RECORD_BYTES;
use std::{io, path::Path};

#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
#[cfg(any(unix, windows))]
use std::{fs::File, io::Read};

#[cfg(any(unix, windows))]
struct RecordInput {
    file: File,
    size: usize,
}

#[cfg(any(unix, windows))]
impl RecordInput {
    fn open(path: &Path, byte_limit: usize) -> io::Result<Self> {
        // Open nonblocking before inspecting the type, including when the
        // pathname resolves to a writerless FIFO.
        #[cfg(unix)]
        let file = File::options()
            .read(true)
            .custom_flags(libc::O_NONBLOCK | libc::O_NOCTTY)
            .open(path)?;
        #[cfg(windows)]
        let file = windows_file::open_disk_file(path)?;
        let metadata = file.metadata()?;
        if !metadata.is_file() {
            return Err(expected_regular_file());
        }
        let size = usize::try_from(metadata.len())
            .ok()
            .filter(|&size| size <= byte_limit)
            .ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::FileTooLarge,
                    format!(
                        "replay input has {} bytes, above the {byte_limit}-byte limit",
                        metadata.len()
                    ),
                )
            })?;
        Ok(Self { file, size })
    }

    fn read_bytes(mut self) -> io::Result<Vec<u8>> {
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(self.size)
            .map_err(io::Error::other)?;
        bytes.resize(self.size, 0);
        self.file.read_exact(&mut bytes).map_err(|error| {
            if error.kind() == io::ErrorKind::UnexpectedEof {
                io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "replay input ended before its admitted length",
                )
            } else {
                error
            }
        })?;
        match self.file.read_exact(&mut [0]) {
            Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => Ok(bytes),
            Err(error) => Err(error),
            Ok(()) => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "replay input grew beyond its admitted length",
            )),
        }
    }
}

#[cfg(any(unix, windows))]
fn expected_regular_file() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        "expected a regular replay input file",
    )
}

#[cfg(windows)]
mod windows_file {
    use std::{
        fs::File,
        io,
        os::windows::{
            fs::OpenOptionsExt,
            io::{AsRawHandle, RawHandle},
        },
        path::Path,
    };

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetFileType(file: RawHandle) -> u32;
    }

    pub(super) fn open_disk_file(path: &Path) -> io::Result<File> {
        const SECURITY_IDENTIFICATION: u32 = 0x0001_0000;
        const FILE_TYPE_DISK: u32 = 0x0001;
        // CreateFile opens an available pipe instance or returns an error.
        // Limit a local pipe server to identification.
        let file = File::options()
            .read(true)
            .security_qos_flags(SECURITY_IDENTIFICATION)
            .open(path)?;
        // SAFETY: GetFileType borrows a live file handle and does not retain it.
        if unsafe { GetFileType(file.as_raw_handle()) } != FILE_TYPE_DISK {
            return Err(super::expected_regular_file());
        }
        Ok(file)
    }
}

pub(super) fn read_record(path: &Path) -> io::Result<Vec<u8>> {
    read_bounded(path, BERNSTEIN_RECORD_BYTES)
}

#[cfg(any(unix, windows))]
pub(super) fn read_bounded(path: &Path, byte_limit: usize) -> io::Result<Vec<u8>> {
    RecordInput::open(path, byte_limit)?.read_bytes()
}

#[cfg(not(any(unix, windows)))]
pub(super) fn read_bounded(_path: &Path, _byte_limit: usize) -> io::Result<Vec<u8>> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "bounded replay input requires a Unix or Windows target",
    ))
}

#[cfg(all(test, any(unix, windows)))]
mod tests {
    use super::*;
    use navier::cartesian::BernsteinReferenceData;
    #[cfg(unix)]
    use std::os::unix::fs::symlink;
    use std::{
        env, fs,
        path::PathBuf,
        process::{Command, Stdio},
        thread,
        time::{Duration, Instant},
    };

    struct Scratch(PathBuf);

    impl Scratch {
        fn new(case: &str) -> Self {
            let path = env::temp_dir().join(format!(
                "navier-bernstein-record-input-{}-{case}",
                std::process::id()
            ));
            fs::create_dir(&path).unwrap();
            Self(path)
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[cfg(unix)]
    #[test]
    fn sparse_records_over_the_codec_cap_are_refused_at_admission() {
        let directory = Scratch::new("oversize");
        let path = directory.0.join("record.bin");
        let record = File::create(&path).unwrap();
        record.set_len(BERNSTEIN_RECORD_BYTES as u64).unwrap();
        assert!(RecordInput::open(&path, BERNSTEIN_RECORD_BYTES).is_ok());
        record.set_len(BERNSTEIN_RECORD_BYTES as u64 + 1).unwrap();
        let Err(error) = RecordInput::open(&path, BERNSTEIN_RECORD_BYTES) else {
            panic!("a sparse record above the codec cap was admitted");
        };
        assert_eq!(error.kind(), io::ErrorKind::FileTooLarge);
    }

    #[test]
    fn the_admitted_descriptor_preserves_the_record_and_digest_after_path_replacement() {
        let directory = Scratch::new("replaced");
        let path = directory.0.join("record.bin");
        let fixture = include_bytes!("fixtures/bernstein_support12_C20.bin");
        fs::write(&path, fixture).unwrap();
        assert_eq!(read_record(&path).unwrap(), fixture);
        assert_eq!(read_bounded(&path, fixture.len()).unwrap(), fixture);
        assert_eq!(
            read_bounded(&path, fixture.len() - 1).unwrap_err().kind(),
            io::ErrorKind::FileTooLarge,
        );
        #[cfg(unix)]
        {
            let link = directory.0.join("link.bin");
            symlink(&path, &link).unwrap();
            assert_eq!(read_record(&link).unwrap(), fixture);
        }

        let admitted = RecordInput::open(&path, BERNSTEIN_RECORD_BYTES).unwrap();
        fs::rename(&path, directory.0.join("admitted.bin")).unwrap();
        fs::write(&path, b"replacement").unwrap();
        let bytes = admitted.read_bytes().unwrap();
        assert_eq!(bytes, fixture);
        let decoded = BernsteinReferenceData::decode(&bytes).unwrap();
        assert_eq!(decoded.digest, fixture[fixture.len() - 32..]);
    }

    #[test]
    fn shrinking_and_growing_records_are_refused_after_admission() {
        let directory = Scratch::new("length");
        let path = directory.0.join("record.bin");
        for (new_length, kind) in [
            (3, io::ErrorKind::UnexpectedEof),
            (5, io::ErrorKind::InvalidData),
        ] {
            fs::write(&path, b"data").unwrap();
            let admitted = RecordInput::open(&path, BERNSTEIN_RECORD_BYTES).unwrap();
            File::options()
                .write(true)
                .open(&path)
                .unwrap()
                .set_len(new_length)
                .unwrap();
            assert_eq!(admitted.read_bytes().unwrap_err().kind(), kind);
        }
    }

    const PRODUCTION_READERS: &[&str] = &[
        "terminal_bernstein::certify_the_support_32_record",
        "terminal_chain::production_support32_chain",
        "terminal_decay::the_production_reference_is_coercive_at_one_quarter",
        #[cfg(any(
            windows,
            target_os = "linux",
            target_os = "android",
            target_vendor = "apple",
            target_os = "freebsd"
        ))]
        "terminal_decay::export_the_production_decay_anchors",
    ];

    fn assert_pipe_refused(path: &Path, test: &str) {
        let mut child = Command::new(env::current_exe().unwrap())
            .args([test, "--exact", "--ignored", "--nocapture"])
            .env("NAVIER_BERNSTEIN_RECORD", path)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let start = Instant::now();
        while child.try_wait().unwrap().is_none() {
            if start.elapsed() >= Duration::from_secs(5) {
                let _ = child.kill();
                child.wait().unwrap();
                panic!("{test} blocked on a pipe without input");
            }
            thread::sleep(Duration::from_millis(10));
        }
        let output = child.wait_with_output().unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{test} accepted a pipe");
        assert!(
            stderr.contains("expected a regular replay input file"),
            "{test} reported {stderr}"
        );
    }

    #[cfg(unix)]
    #[test]
    fn all_production_record_commands_refuse_a_writerless_fifo() {
        let directory = Scratch::new("fifo");
        let path = directory.0.join("record.bin");
        assert!(
            Command::new("mkfifo")
                .arg(&path)
                .status()
                .unwrap()
                .success()
        );

        for &test in PRODUCTION_READERS {
            assert_pipe_refused(&path, test);
        }
    }

    #[cfg(windows)]
    #[test]
    fn all_production_record_commands_refuse_a_windows_named_pipe() {
        use std::{
            ffi::c_void,
            os::windows::{
                ffi::OsStrExt,
                io::{FromRawHandle, RawHandle},
            },
            ptr,
        };

        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn CreateNamedPipeW(
                name: *const u16,
                open_mode: u32,
                pipe_mode: u32,
                max_instances: u32,
                output_capacity: u32,
                input_capacity: u32,
                timeout: u32,
                security_attributes: *const c_void,
            ) -> RawHandle;
        }

        const PIPE_ACCESS_OUTBOUND: u32 = 0x0000_0002;
        const PIPE_REJECT_REMOTE_CLIENTS: u32 = 0x0000_0008;
        const INVALID_HANDLE_VALUE: RawHandle = -1_isize as RawHandle;
        for (index, &test) in PRODUCTION_READERS.iter().enumerate() {
            let path = PathBuf::from(format!(
                r"\\.\pipe\navier-record-input-{}-{index}",
                std::process::id()
            ));
            let name: Vec<_> = path.as_os_str().encode_wide().chain([0]).collect();
            // SAFETY: the pipe name is NUL-terminated, and null supplies the
            // default security attributes with a non-inheritable handle.
            let handle = unsafe {
                CreateNamedPipeW(
                    name.as_ptr(),
                    PIPE_ACCESS_OUTBOUND,
                    PIPE_REJECT_REMOTE_CLIENTS,
                    1,
                    1024,
                    1024,
                    0,
                    ptr::null(),
                )
            };
            assert!(
                !handle.is_null() && handle != INVALID_HANDLE_VALUE,
                "{}",
                io::Error::last_os_error()
            );
            // SAFETY: the successful call returned ownership of this handle.
            let _server = unsafe { File::from_raw_handle(handle) };
            assert_pipe_refused(&path, test);
        }
    }
}
