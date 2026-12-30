use std::{env, io::Write, panic, process};

use super::*;
use crate::field::io::buffer::SIZE;

/// A new directory, removed when dropped.
struct Directory(PathBuf);

impl Directory {
    /// Not one that exists, which another process may be using.
    fn new(name: &str) -> Self {
        let mut number = 0;
        loop {
            let name = format!("max-{name}-{}-{number}", process::id());
            let path = env::temp_dir().join(name);
            match fs::create_dir(&path) {
                Err(e) if e.kind() == ErrorKind::AlreadyExists => number += 1,
                made => return made.map(|()| Self(path)).unwrap(),
            }
        }
    }

    /// With the bytes `old` in the file `target`.
    fn with_target(name: &str) -> (Self, PathBuf) {
        let directory = Self::new(name);
        let target = directory.0.join("target");
        replace(&target, |out| out.write_all(b"old")).unwrap();
        assert_eq!(directory.names(), ["target"]);
        (directory, target)
    }

    fn names(&self) -> Vec<String> {
        names(&self.0)
    }
}

/// Of the files in a directory, in order.
fn names(directory: &Path) -> Vec<String> {
    let entries = fs::read_dir(directory).unwrap();
    let name = |entry: io::Result<fs::DirEntry>| entry.unwrap().file_name();
    let mut names: Vec<_> = entries.map(|e| name(e).into_string().unwrap()).collect();
    names.sort();
    names
}

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Writes more than the buffer holds, so that some of it reaches the file.
fn half(out: &mut Buffered<File>) -> io::Result<()> {
    out.write_all(&[b'x'; 3 * SIZE])
}

#[test]
fn a_write_that_does_not_finish_leaves_the_old_file_and_nothing_else() {
    let (directory, target) = Directory::with_target("unfinished");
    let failed = replace(&target, |out| {
        half(out)?;
        assert_eq!(directory.names().len(), 2);
        Err(ErrorKind::StorageFull.into())
    });
    assert_eq!(failed.unwrap_err().kind(), ErrorKind::StorageFull);
    let panicked = panic::catch_unwind(|| {
        replace(&target, |out| {
            half(out)?;
            panic!("in the middle")
        })
    });
    assert!(panicked.is_err());
    // This file takes no bytes, which shows only when the buffer is emptied
    // after `write` has returned.
    let unflushed = replace(&target, |out| {
        *out = Buffered::new(File::open(&target)?);
        out.write_all(b"new")
    });
    unflushed.unwrap_err();
    assert_eq!(directory.names(), ["target"]);
    assert_eq!(fs::read(&target).unwrap(), b"old");

    // A directory takes no file's place, and none is made for a missing one.
    let taken = directory.0.join("taken");
    fs::create_dir(&taken).unwrap();
    replace(&taken, half).unwrap_err();
    let missing = replace(
        &directory.0.join("missing").join("file"),
        |_| unreachable!(),
    );
    assert_eq!(missing.unwrap_err().kind(), ErrorKind::NotFound);
    assert_eq!(directory.names(), ["taken", "target"]);
}

#[test]
fn a_new_file_takes_the_place_of_the_old_one_and_leaves_its_bytes_alone() {
    let (directory, target) = Directory::with_target("replaced");
    let kept = directory.0.join("kept");
    fs::hard_link(&target, &kept).unwrap();
    replace(&target, |out| out.write_all(b"new")).unwrap();
    assert_eq!(directory.names(), ["kept", "target"]);
    assert_eq!(fs::read(&target).unwrap(), b"new");
    assert_eq!(fs::read(&kept).unwrap(), b"old");
}

#[test]
fn a_path_that_ends_in_no_file_name_is_refused_and_replaces_nothing() {
    let (directory, target) = Directory::with_target("unnamed");
    let ending = |end: &str| {
        let mut path = target.clone().into_os_string();
        path.push(end);
        PathBuf::from(path)
    };
    let mut paths = ["/", "/.", "/./", "/.."].map(ending).to_vec();
    paths.extend(["", ".", "..", "/"].map(PathBuf::from));
    for path in paths {
        let refused = replace(&path, |_| unreachable!()).unwrap_err();
        assert_eq!(refused.kind(), ErrorKind::InvalidInput, "{path:?}");
    }
    assert_eq!(directory.names(), ["target"]);
    assert_eq!(fs::read(&target).unwrap(), b"old");
}

/// The directory takes no change after the file was made in it.
#[cfg(unix)]
#[test]
fn a_part_that_cannot_be_removed_is_reported() {
    use std::os::unix::fs::PermissionsExt;

    let (directory, target) = Directory::with_target("stuck");
    let allow = |mode| fs::set_permissions(&directory.0, fs::Permissions::from_mode(mode));
    let new = directory.0.join("new");
    let failed = create(&new, |out| {
        half(out)?;
        allow(0o500)?;
        Err(ErrorKind::StorageFull.into())
    })
    .unwrap_err();
    // Nothing is denied to root.
    let denied = fs::remove_file(&target).is_err();
    allow(0o700).unwrap();
    assert_eq!(failed.kind(), ErrorKind::StorageFull);
    assert_eq!(
        failed.to_string().contains("part of the file is left"),
        denied
    );
    assert_eq!(new.exists(), denied);
}

/// Eight letters, a dot and three: file systems with short names add no other.
#[test]
fn a_temporary_name_is_its_own_short_name() {
    let (_directory, target) = Directory::with_target("short");
    let (first, _) = Temporary::beside(&target, 1).unwrap();
    let name = first.name.file_name().unwrap().to_str().unwrap();
    let (stem, extension) = name.split_once('.').unwrap();
    assert_eq!((stem.len(), extension.len()), (8, 3));
    assert!(reserved(name.as_bytes()));
}

#[test]
fn writers_share_the_names_until_none_is_left() {
    let (directory, target) = Directory::with_target("names");
    let taken = [3; 3].map(|names| Temporary::beside(&target, names).unwrap().0);
    let error = Temporary::beside(&target, 3).err().unwrap();
    assert_eq!(error.kind(), ErrorKind::AlreadyExists);
    let expected = ["target", "~max0000.tmp", "~max0001.tmp", "~max0002.tmp"];
    assert_eq!(directory.names(), expected);
    let [first, second, _third] = taken;
    drop(second);
    let (again, _) = Temporary::beside(&target, 3).unwrap();
    assert_eq!(directory.names(), expected);
    drop((first, again));
    assert_eq!(directory.names(), ["target", "~max0002.tmp"]);
}

#[test]
fn a_file_is_created_once_and_whole() {
    let (directory, target) = Directory::with_target("created");
    let taken = create(&target, |_| unreachable!()).unwrap_err();
    assert_eq!(taken.kind(), ErrorKind::AlreadyExists);
    assert_eq!(fs::read(&target).unwrap(), b"old");
    let new = directory.0.join("new");
    let failed = create(&new, |out| {
        half(out)?;
        Err(ErrorKind::StorageFull.into())
    });
    assert_eq!(failed.unwrap_err().kind(), ErrorKind::StorageFull);
    assert_eq!(directory.names(), ["target"]);
    create(&new, |out| out.write_all(b"new")).unwrap();
    assert_eq!(fs::read(&new).unwrap(), b"new");
    for name in ["~max0000.tmp", "new/."] {
        let refused = create(&directory.0.join(name), |_| unreachable!());
        assert_eq!(refused.unwrap_err().kind(), ErrorKind::InvalidInput);
    }
    assert_eq!(directory.names(), ["new", "target"]);
}

/// Two writers that swap names would each end with the bytes of the other.
#[test]
fn no_writer_may_target_the_temporary_file_of_another() {
    let (directory, target) = Directory::with_target("reserved");
    replace(&target, |out| {
        let held = "~max0000.tmp";
        assert_eq!(directory.names(), ["target", held]);
        for name in [held, "~MAX0000.TMP", "~max0000.tmp.", "~max0007.tmp"] {
            let refused = replace(&directory.0.join(name), |_| unreachable!());
            assert_eq!(refused.unwrap_err().kind(), ErrorKind::InvalidInput);
        }
        assert_eq!(directory.names(), ["target", held]);
        out.write_all(b"new")
    })
    .unwrap();
    assert_eq!(fs::read(&target).unwrap(), b"new");
    for name in ["max0000.tmp", "~na"] {
        replace(&directory.0.join(name), |out| out.write_all(b"free")).unwrap();
    }
    assert_eq!(directory.names(), ["max0000.tmp", "target", "~na"]);
}

#[test]
#[ignore = "changes the current directory, which belongs to the whole process"]
fn a_change_of_directory_while_writing_moves_nothing() {
    let old = env::current_dir().unwrap();
    let directory = Directory::new("moved");
    let [here, there] = ["here", "there"].map(|name| directory.0.join(name));
    fs::create_dir(&here).unwrap();
    fs::create_dir(&there).unwrap();
    // Another writer is at work there, under the same name.
    fs::write(there.join("~max0000.tmp"), b"theirs").unwrap();
    for fails in [false, true] {
        env::set_current_dir(&here).unwrap();
        let done = replace(Path::new("target"), |out| {
            env::set_current_dir(&there)?;
            out.write_all(b"new")?;
            if fails {
                Err(ErrorKind::Other.into())
            } else {
                Ok(())
            }
        });
        assert_eq!(done.is_err(), fails);
    }
    // Some systems do not remove a directory that is the current one.
    env::set_current_dir(old).unwrap();
    assert_eq!(names(&here), ["target"]);
    assert_eq!(fs::read(here.join("target")).unwrap(), b"new");
    assert_eq!(names(&there), ["~max0000.tmp"]);
    assert_eq!(fs::read(there.join("~max0000.tmp")).unwrap(), b"theirs");
}

#[test]
fn a_change_of_directory_moves_nothing_in_a_process_of_its_own() {
    let other = "field::io::atomic::tests::a_change_of_directory_while_writing_moves_nothing";
    let mut test = process::Command::new(env::current_exe().unwrap());
    let run = test.args([other, "--exact", "--ignored"]).output().unwrap();
    let told = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success() && told.contains(" 1 passed"),
        "{run:?}"
    );
}

#[test]
fn the_temporary_file_of_another_writer_is_neither_written_nor_removed() {
    let (directory, target) = Directory::with_target("shared");
    // Theirs has the name that ours would have.
    let theirs = Temporary::beside(&target, 9).unwrap().0.name.clone();
    fs::write(&theirs, b"theirs").unwrap();
    replace(&target, |out| {
        assert_eq!(directory.names().len(), 3);
        out.write_all(b"new")
    })
    .unwrap();
    assert_eq!(fs::read(&theirs).unwrap(), b"theirs");
    fs::remove_file(&theirs).unwrap();

    // They take the name as soon as ours is renamed.
    let (mut ours, _) = Temporary::beside(&target, 9).unwrap();
    ours.rename(&target).unwrap();
    File::create_new(&ours.name).unwrap();
    drop(ours);
    assert_eq!(directory.names(), ["target", "~max0000.tmp"]);
}
