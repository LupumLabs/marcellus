use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
};

use super::{IoError, reserve_stage, write_atomic};

pub(super) struct TestDir(PathBuf);

impl std::ops::Deref for TestDir {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.0
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(super) fn temp_test_dir(tag: &str) -> TestDir {
    reserve_test_dir(&std::env::temp_dir(), tag)
}

fn reserve_test_dir(parent: &Path, tag: &str) -> TestDir {
    let builder = &mut fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(builder, 0o700);
    for seq in 0..64 {
        let dir = parent.join(format!("mhd-io-test-{tag}-{}-{seq}", std::process::id()));
        match builder.create(&dir) {
            Ok(()) => return TestDir(dir),
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(err) => panic!("cannot reserve test directory: {err}"),
        }
    }
    panic!("exhausted test directory attempts")
}

#[test]
fn scratch_collision_preserves_the_first_owners_files() {
    let root = temp_test_dir("ownership");
    let first = reserve_test_dir(&root, "same");
    let sentinel = first.join("keep");
    fs::write(&sentinel, b"first").unwrap();
    let second = reserve_test_dir(&root, "same");
    assert_ne!(*first, *second);
    drop(second);
    assert_eq!(fs::read(sentinel).unwrap(), b"first");
}

#[test]
fn concurrent_export_cannot_replace_an_active_stage() {
    let dir = temp_test_dir("overlap");
    let (stage, mut file) = reserve_stage(&dir).unwrap();
    file.write_all(b"first").unwrap();
    std::thread::scope(|scope| {
        let other = scope.spawn(|| write_atomic(&stage, b"second"));
        assert!(matches!(
            other.join().unwrap(),
            Err(IoError::InvalidTargetPath)
        ));
    });
    assert!(matches!(
        write_atomic(&dir.join(".MHD.TMP.1.0"), b"other"),
        Err(IoError::InvalidTargetPath)
    ));
    drop(file);
    let target = dir.join("output.vti");
    fs::rename(stage, &target).unwrap();
    assert_eq!(fs::read(target).unwrap(), b"first");
}

#[test]
#[cfg(unix)]
fn unix_staging_is_private_and_replacement_keeps_permissions() {
    use std::os::unix::fs::PermissionsExt;
    let dir = temp_test_dir("private");
    let (_, file) = reserve_stage(&dir).unwrap();
    assert_eq!(file.metadata().unwrap().permissions().mode() & 0o077, 0);
    drop(file);
    let target = dir.join("private.vti");
    write_atomic(&target, b"old").unwrap();
    assert_eq!(
        fs::metadata(&target).unwrap().permissions().mode() & 0o077,
        0
    );
    for mode in [0o600, 0o640, 0o400] {
        fs::set_permissions(&target, fs::Permissions::from_mode(mode)).unwrap();
        write_atomic(&target, b"new").unwrap();
        assert_eq!(
            fs::metadata(&target).unwrap().permissions().mode() & 0o777,
            mode
        );
    }
}

#[test]
#[cfg(unix)]
fn atomic_replacement_supports_long_destination_names() {
    let dir = temp_test_dir("long-name");
    let path = dir.join("x".repeat(250));
    fs::write(&path, b"old").unwrap();
    write_atomic(&path, b"new").unwrap();
    assert_eq!(fs::read(&path).unwrap(), b"new");
    assert_eq!(fs::read_dir(&*dir).unwrap().count(), 1);
}

#[test]
fn invalid_and_directory_destinations_are_untouched() {
    let dir = temp_test_dir("invalid");
    assert!(matches!(
        write_atomic(Path::new(""), b"x"),
        Err(IoError::InvalidTargetPath)
    ));
    assert!(matches!(
        write_atomic(Path::new(".."), b"x"),
        Err(IoError::InvalidTargetPath)
    ));

    let occupied_dir = dir.join("occupied_target");
    fs::create_dir(&occupied_dir).unwrap();
    let sentinel = occupied_dir.join("keep.txt");
    fs::write(&sentinel, b"keep").unwrap();
    assert!(matches!(
        write_atomic(&occupied_dir, b"new-payload"),
        Err(IoError::InvalidTargetPath)
    ));
    assert_eq!(fs::read(&sentinel).unwrap(), b"keep");

    assert_eq!(fs::read_dir(&*dir).unwrap().count(), 1);
}

#[cfg(unix)]
#[test]
fn refuses_live_sockets_and_symbolic_links_without_replacing_them() {
    use std::os::unix::{
        fs::symlink,
        net::{UnixListener, UnixStream},
    };
    let dir = temp_test_dir("socket");
    let socket = dir.join("s");
    let listener = UnixListener::bind(&socket).unwrap();
    let link = dir.join("link");
    symlink(&socket, &link).unwrap();
    for target in [&socket, &link] {
        assert!(matches!(
            write_atomic(target, b"new"),
            Err(IoError::InvalidTargetPath)
        ));
    }
    assert_eq!(fs::read_link(&link).unwrap(), socket);
    let _client = UnixStream::connect(&socket).unwrap();
    assert!(listener.accept().is_ok());
    assert_eq!(fs::read_dir(&*dir).unwrap().count(), 2);
}

#[test]
fn refused_rename_cleans_up_synced_stage_and_preserves_destination() {
    use std::io::ErrorKind;
    let dir = temp_test_dir("rename");
    let target = dir.join("snapshot");
    fs::write(&target, b"original").unwrap();
    let result = super::publish(
        &target,
        |f| f.write_all(b"replacement"),
        |stage, destination| {
            assert_eq!(destination, target);
            assert_eq!(fs::read(stage).unwrap(), b"replacement");
            assert_eq!(fs::read(destination).unwrap(), b"original");
            Err(ErrorKind::PermissionDenied.into())
        },
    );
    assert!(matches!(result, Err(IoError::Rename(e)) if e.kind() == ErrorKind::PermissionDenied));
    assert_eq!(fs::read(&target).unwrap(), b"original");
    #[cfg(unix)]
    assert_eq!(fs::read_dir(&*dir).unwrap().count(), 1);
    #[cfg(not(unix))]
    assert_eq!(fs::read_dir(&*dir).unwrap().count(), 2);
}

#[cfg(unix)]
#[test]
fn replacing_one_name_preserves_old_handles_and_other_hard_links() {
    use std::io::Read;
    let dir = temp_test_dir("hard-link");
    let target = dir.join("latest");
    let saved = dir.join("saved");
    fs::write(&target, b"old").unwrap();
    fs::hard_link(&target, &saved).unwrap();
    let mut reader = fs::File::open(&target).unwrap();
    write_atomic(&target, b"new").unwrap();
    let mut previous = Vec::new();
    reader.read_to_end(&mut previous).unwrap();
    assert_eq!(previous, b"old");
    assert_eq!(fs::read(saved).unwrap(), b"old");
    assert_eq!(fs::read(target).unwrap(), b"new");
}

#[test]
fn lost_rename_response_keeps_published_bytes_and_reports_uncertainty() {
    use std::io::ErrorKind;
    let dir = temp_test_dir("ack");
    let target = dir.join("latest");
    fs::write(&target, b"old").unwrap();
    let result = super::publish(
        &target,
        |f| f.write_all(b"new"),
        |stage, destination| {
            fs::rename(stage, destination)?;
            Err(ErrorKind::TimedOut.into())
        },
    );
    assert!(matches!(result, Err(IoError::Rename(e)) if e.kind() == ErrorKind::TimedOut));
    assert_eq!(fs::read(&target).unwrap(), b"new");
    assert_eq!(fs::read_dir(&*dir).unwrap().count(), 1);
}

#[cfg(unix)]
#[test]
fn regular_and_dangling_symlinks_are_never_followed_or_replaced() {
    let dir = temp_test_dir("links");
    let existing = dir.join("file");
    let missing = dir.join("absent");
    fs::write(&existing, b"keep").unwrap();
    for (name, target) in [("regular", &existing), ("dangling", &missing)] {
        let link = dir.join(name);
        std::os::unix::fs::symlink(target, &link).unwrap();
        assert!(matches!(
            write_atomic(&link, b"other"),
            Err(IoError::InvalidTargetPath)
        ));
        assert_eq!(&fs::read_link(link).unwrap(), target);
    }
    assert_eq!(fs::read(&existing).unwrap(), b"keep");
    assert!(!missing.try_exists().unwrap());
}

#[test]
fn lost_rename_response_never_unlinks_a_reused_stage_name() {
    let dir = temp_test_dir("reuse");
    let target = dir.join("latest");
    let mut reused = PathBuf::new();
    let result = super::publish(
        &target,
        |f| f.write_all(b"first"),
        |stage, destination| {
            fs::rename(stage, destination)?;
            fs::File::create_new(stage)?.write_all(b"second")?;
            reused = stage.to_owned();
            Err(std::io::ErrorKind::TimedOut.into())
        },
    );
    assert!(matches!(result, Err(IoError::Rename(e)) if e.kind() == std::io::ErrorKind::TimedOut));
    assert_eq!(fs::read(target).unwrap(), b"first");
    assert_eq!(fs::read(reused).unwrap(), b"second");
}

#[test]
fn partial_write_failure_cleans_up_without_publishing() {
    let dir = temp_test_dir("partial");
    let target = dir.join("latest");
    fs::write(&target, b"old").unwrap();
    let result = super::publish(
        &target,
        |f| {
            f.write_all(b"partial")?;
            Err(std::io::ErrorKind::WriteZero.into())
        },
        |_, _| panic!("rename after failed write"),
    );
    assert!(
        matches!(result, Err(IoError::Filesystem(e)) if e.kind() == std::io::ErrorKind::WriteZero)
    );
    assert_eq!(fs::read(&target).unwrap(), b"old");
    assert_eq!(fs::read_dir(&*dir).unwrap().count(), 1);
}

#[test]
fn directory_only_spellings_fail_before_staging() {
    let dir = temp_test_dir("terminal");
    let reject = |suffix: &str| {
        let path = dir.join(suffix);
        let result = super::publish(
            &path,
            |_| panic!("write to directory-only path"),
            |_, _| panic!("rename to directory-only path"),
        );
        assert!(
            matches!(result, Err(IoError::InvalidTargetPath)),
            "{path:?}"
        );
    };
    for suffix in ["missing/", "missing/.", "missing/./", "missing//./."] {
        reject(suffix);
    }
    #[cfg(windows)]
    for suffix in [r"missing\", r"missing\.", r"missing\.\"] {
        reject(suffix);
    }
    assert_eq!(fs::read_dir(&*dir).unwrap().count(), 0);
}

#[test]
fn create_and_replace_publishes_exact_bytes_without_leftovers() {
    let dir = temp_test_dir("bytes");
    let path = dir.join("snapshot");
    for bytes in [b"longer payload".as_slice(), b"\xff\0", b""] {
        write_atomic(&path, bytes).unwrap();
        assert_eq!(fs::read(&path).unwrap(), bytes);
        assert_eq!(fs::read_dir(&*dir).unwrap().count(), 1);
    }
}
