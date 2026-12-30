use super::super::{Json, SCHEMA, n, s};
use super::*;
use std::fs::{self, OpenOptions};
use std::process::{Command, Stdio};
use std::sync::Barrier;
use std::thread;
use std::time::{Duration, Instant};

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let name = format!(
            "navier-decay-publish-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        );
        let path = crate::publication_directory::fixture_temp_dir().join(name);
        crate::publication_directory::create_fixture_dir(&path);
        Self(path)
    }
}

/// Makes a file that no other account may write to, whatever the umask.
fn create_file(path: &Path, contents: &str) {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let mut file = options.open(path).unwrap();
    file.write_all(contents.as_bytes()).unwrap();
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fixture(records: &[(&str, &str)]) -> Export {
    let anchors = records
        .iter()
        .map(|&(file, data)| {
            Json::Obj(vec![(
                "record",
                Json::Obj(vec![
                    ("file", Json::RecordFile(file.to_owned())),
                    ("bytes", n(data.len())),
                    ("sha256", s(hex(&sha256(data.as_bytes())))),
                ]),
            )])
        })
        .collect();
    Export {
        manifest: Json::Obj(vec![("schema", s(SCHEMA)), ("anchors", Json::Arr(anchors))]),
        records: records
            .iter()
            .map(|&(file, data)| (file.to_owned(), data.to_owned()))
            .collect(),
    }
}

fn target(root: &Path, export: &Export) -> PathBuf {
    root.join(GENERATIONS)
        .join(hex(&sha256(export.manifest().as_bytes())))
}

fn expected_manifest(export: &Export) -> String {
    let identity = hex(&sha256(export.manifest().as_bytes()));
    export.render_manifest(&format!("{GENERATIONS}/{identity}/"))
}

fn check_manifest_records(root: &Path, manifest: &str, export: &Export) {
    assert_eq!(manifest, expected_manifest(export));
    let generation = target(root, export);
    for (name, region) in export.records() {
        let identity = generation.file_name().unwrap().to_str().unwrap();
        assert!(manifest.contains(&format!("\"file\": \"{GENERATIONS}/{identity}/{name}\"")));
        assert_eq!(fs::read(generation.join(name)).unwrap(), region.as_bytes());
    }
}

fn generations(root: &Path) -> Vec<PathBuf> {
    let mut entries: Vec<_> = fs::read_dir(root.join(GENERATIONS))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    entries.sort();
    entries
}

fn generation_identity(generation: &Path) -> filesystem::Identity {
    filesystem::identity(&filesystem::open_root(generation).unwrap()).unwrap()
}

#[test]
fn changed_exports_preserve_legacy_records_and_retained_manifests() {
    let scratch = Scratch::new();
    let root = &scratch.0;
    let legacy = fixture(&[("anchor-0.lean", "legacy record")]);
    let legacy_manifest = legacy.manifest();
    fs::write(root.join(MANIFEST), &legacy_manifest).unwrap();
    fs::write(root.join("anchor-0.lean"), "legacy record").unwrap();
    fs::create_dir(root.join("support12")).unwrap();
    fs::write(root.join("support12").join(MANIFEST), "other export").unwrap();
    fs::write(root.join("unrelated"), "existing data").unwrap();

    let first = fixture(&[("anchor-0.lean", "first")]);
    let first_path = publish(root, &first).unwrap();
    let first_identity = generation_identity(&first_path);
    let first_manifest = fs::read_to_string(root.join(MANIFEST)).unwrap();
    assert_eq!(publish(root, &first).unwrap(), first_path);
    assert_eq!(
        fs::read_to_string(root.join(MANIFEST)).unwrap(),
        first_manifest
    );

    let next = fixture(&[("anchor-0.lean", "changed"), ("anchor-3.lean", "extra")]);
    let next_path = publish(root, &next).unwrap();
    assert_ne!(next_path, first_path);
    check_manifest_records(root, &first_manifest, &first);
    check_manifest_records(
        root,
        &fs::read_to_string(root.join(MANIFEST)).unwrap(),
        &next,
    );
    assert!(legacy_manifest.contains("\"file\": \"anchor-0.lean\""));
    assert_eq!(
        fs::read(root.join("anchor-0.lean")).unwrap(),
        b"legacy record"
    );
    assert_eq!(
        fs::read(root.join("support12").join(MANIFEST)).unwrap(),
        b"other export"
    );
    assert_eq!(fs::read(root.join("unrelated")).unwrap(), b"existing data");
    assert_eq!(generations(root).len(), 3);

    assert_eq!(publish(root, &first).unwrap(), first_path);
    assert!(generation_identity(&first_path) == first_identity);
    check_manifest_records(
        root,
        &fs::read_to_string(root.join(MANIFEST)).unwrap(),
        &first,
    );
    check_manifest_records(root, &expected_manifest(&next), &next);
    assert_eq!(generations(root).len(), 3);
}

#[test]
fn a_partial_write_keeps_the_old_manifest_and_leaves_no_generation() {
    let scratch = Scratch::new();
    let root = &scratch.0;
    let old = fixture(&[("anchor-0.lean", "old bytes")]);
    publish(root, &old).unwrap();
    let before = generations(root);

    // The second create_new fails on an already written staging file.
    let broken = fixture(&[
        ("anchor-0.lean", "first write"),
        ("anchor-0.lean", "collision"),
    ]);
    assert_eq!(
        publish(root, &broken).unwrap_err().kind(),
        ErrorKind::AlreadyExists
    );
    assert_eq!(generations(root), before);
    check_manifest_records(
        root,
        &fs::read_to_string(root.join(MANIFEST)).unwrap(),
        &old,
    );
}

#[cfg(unix)]
#[test]
fn failed_directory_open_rolls_back_staging() {
    const CHILD_ROOT: &str = "NAVIER_DECAY_PUBLISH_OPEN_TEST_ROOT";
    if let Some(root) = std::env::var_os(CHILD_ROOT) {
        let parent = filesystem::open_root(Path::new(&root)).unwrap();
        let mut stage = Stage::new(parent.try_clone().unwrap()).unwrap();
        let export = fixture(&[]);

        // Only this isolated test process changes its descriptor limit.
        let mut limit = libc::rlimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        // SAFETY: getrlimit writes to a live rlimit value.
        assert_eq!(
            unsafe { libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit) },
            0
        );
        let exhausted = libc::rlimit {
            rlim_cur: 0,
            ..limit
        };
        // SAFETY: setrlimit reads from a live rlimit value.
        assert_eq!(
            unsafe { libc::setrlimit(libc::RLIMIT_NOFILE, &exhausted) },
            0
        );
        let stage_open = filesystem::create_stage(&parent, "unopened-stage");
        let records_open = stage.populate(&export, "");
        drop(stage);
        // SAFETY: setrlimit reads the same live limit saved above.
        assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_NOFILE, &limit) }, 0);

        assert_eq!(stage_open.unwrap_err().raw_os_error(), Some(libc::EMFILE));
        assert_eq!(records_open.unwrap_err().raw_os_error(), Some(libc::EMFILE));
        return;
    }

    let scratch = Scratch::new();
    let test_module = module_path!().split_once("::").unwrap().1;
    let child = Command::new(std::env::current_exe().unwrap())
        .arg("--exact")
        .arg(format!(
            "{test_module}::failed_directory_open_rolls_back_staging"
        ))
        .env(CHILD_ROOT, &scratch.0)
        .output()
        .unwrap();
    assert!(
        child.status.success(),
        "directory rollback child failed\n{}\n{}",
        String::from_utf8_lossy(&child.stdout),
        String::from_utf8_lossy(&child.stderr),
    );
    let remaining: Vec<_> = fs::read_dir(&scratch.0)
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect();
    assert!(
        remaining.is_empty(),
        "staging entries remain: {remaining:?}"
    );
}

#[test]
fn a_sealed_decay_with_a_repeated_boundary_publishes_every_anchor() {
    use crate::terminal_decay::rewitness;
    use crate::terminal_energy::r;
    use crate::terminal_verdict::problem;
    use navier::cartesian::{
        AnchorNorm, BernsteinReference, BernsteinReferenceData, EnergyCutoff, ReferenceDecay,
    };
    use std::collections::HashSet;

    let bytes = include_bytes!("../../../fixtures/bernstein_support12_C20.bin");
    let problem = problem();
    let reference =
        BernsteinReference::new(&problem, BernsteinReferenceData::decode(bytes).unwrap()).unwrap();
    let cutoff = EnergyCutoff::new(&problem, &r(12, 1)).unwrap();
    let decay =
        ReferenceDecay::new(&problem, &reference, cutoff, r(1, 4), AnchorNorm::Centre).unwrap();
    let anchors = rewitness(&decay, &[(0, 345, 0..7), (13, 341, 7..8), (13, 340, 8..20)]).unwrap();
    let certificate = decay.certify(&anchors).unwrap();
    let export = super::super::export(bytes, &problem, &decay, &anchors, &certificate);
    let scratch = Scratch::new();
    let root = &scratch.0;
    let generation = publish(root, &export).unwrap();
    let manifest = fs::read_to_string(root.join(MANIFEST)).unwrap();
    check_manifest_records(root, &manifest, &export);

    let expected = [
        (0, 0..7, "anchor-0.lean", "anchor0"),
        (13, 7..8, "anchor-13-7-8.lean", "anchor13_7_8"),
        (13, 8..20, "anchor-13-8-20.lean", "anchor13_8_20"),
    ];
    assert_eq!(export.records().len(), expected.len());
    assert_eq!(fs::read_dir(&generation).unwrap().count(), expected.len());
    let generation_name = generation.file_name().unwrap().to_str().unwrap();
    let mut entries = manifest.split("      \"boundary\": ").skip(1);
    let mut definitions = HashSet::new();
    for ((boundary, cells, name, prefix), (file, region)) in
        expected.into_iter().zip(export.records())
    {
        assert_eq!(file, name);
        let entry = entries.next().unwrap();
        assert!(entry.starts_with(&format!(
            "{boundary},\n      \"prefix\": \"{prefix}\",\n      \"cells\": [{}, {}],\n",
            cells.start, cells.end
        )));
        assert!(entry.contains(&format!(
            "\"file\": \"{GENERATIONS}/{generation_name}/{name}\""
        )));
        assert!(region.contains(&format!("def {prefix}Data : SparseData where\n")));
        assert!(region.lines().all(|line| line.chars().count() <= 90));
        for line in region.lines().filter_map(|line| line.strip_prefix("def ")) {
            let definition = line.split_whitespace().next().unwrap();
            assert!(definition.starts_with(prefix));
            assert!(
                definitions.insert(definition),
                "duplicate Lean definition {definition}"
            );
        }
    }
    assert!(entries.next().is_none());
}

#[test]
fn a_failed_manifest_rename_rolls_back_its_own_generation() {
    let scratch = Scratch::new();
    let root = &scratch.0;
    let blocked = root.join(MANIFEST);
    fs::create_dir(&blocked).unwrap();
    let sentinel = blocked.join("keep");
    fs::write(&sentinel, "occupied").unwrap();
    let export = fixture(&[("anchor-0.lean", "new bytes")]);

    assert!(publish(root, &export).is_err());
    assert_eq!(fs::read(&sentinel).unwrap(), b"occupied");
    assert_eq!(
        generations(root),
        [root.join(GENERATIONS).join(".publish-lock")]
    );

    fs::remove_file(sentinel).unwrap();
    fs::remove_dir(blocked).unwrap();
    assert_eq!(publish(root, &export).unwrap(), target(root, &export));
    check_manifest_records(
        root,
        &fs::read_to_string(root.join(MANIFEST)).unwrap(),
        &export,
    );
}

#[test]
fn a_conflicting_existing_generation_is_preserved_and_refused() {
    let scratch = Scratch::new();
    let root = &scratch.0;
    let old = fixture(&[("anchor-0.lean", "prior")]);
    publish(root, &old).unwrap();

    let candidate = fixture(&[("anchor-1.lean", "expected")]);
    let unknown = target(root, &candidate);
    crate::publication_directory::create_fixture_dir(&unknown);
    let conflict = unknown.join("anchor-1.lean");
    create_file(&conflict, "conflict");
    let before = generations(root);

    assert_eq!(
        publish(root, &candidate).unwrap_err().kind(),
        ErrorKind::InvalidData
    );
    assert_eq!(
        fs::read(unknown.join("anchor-1.lean")).unwrap(),
        b"conflict"
    );
    assert_eq!(generations(root), before);
    check_manifest_records(
        root,
        &fs::read_to_string(root.join(MANIFEST)).unwrap(),
        &old,
    );
}

#[test]
fn concurrent_writers_leave_only_complete_generations() {
    let scratch = Scratch::new();
    let root = &scratch.0;
    let old = fixture(&[("anchor-0.lean", "old version")]);
    let first = fixture(&[
        ("anchor-0.lean", "first new version"),
        ("anchor-5.lean", "extra"),
    ]);
    let second = fixture(&[("anchor-0.lean", "second new version")]);
    let known = [&old, &first, &second];
    let manifests = known.map(expected_manifest);
    publish(root, &old).unwrap();
    let start = Barrier::new(5);

    thread::scope(|scope| {
        let writers: Vec<_> = [&first, &second, &first, &second]
            .into_iter()
            .map(|export| {
                let start = &start;
                scope.spawn(move || {
                    start.wait();
                    assert_eq!(publish(root, export).unwrap(), target(root, export));
                })
            })
            .collect();

        start.wait();
        for _ in 0..64 {
            let manifest = fs::read_to_string(root.join(MANIFEST)).unwrap();
            let index = manifests
                .iter()
                .position(|known| *known == manifest)
                .unwrap();
            check_manifest_records(root, &manifest, known[index]);
            thread::yield_now();
        }
        for writer in writers {
            writer.join().unwrap();
        }
    });
    assert_eq!(generations(root).len(), 4);
    for (&export, manifest) in known.iter().zip(&manifests) {
        check_manifest_records(root, manifest, export);
    }
}

#[test]
fn a_terminated_writer_does_not_wedge_retries() {
    const CHILD_ROOT: &str = "NAVIER_DECAY_PUBLISH_LOCK_TEST_ROOT";
    const READY: &str = "child-ready";
    if let Some(root) = std::env::var_os(CHILD_ROOT) {
        let root = PathBuf::from(root);
        let export = fixture(&[("anchor-0.lean", "interrupted retry")]);
        let partial = Prepared::new(&root, &export).unwrap();
        let lock = filesystem::open_lock(&partial.stage.generations, LOCK).unwrap();
        lock.lock().unwrap();
        fs::write(root.join(READY), &partial.stage.name).unwrap();
        loop {
            thread::park();
        }
    }

    let scratch = Scratch::new();
    let root = &scratch.0;
    let original = fixture(&[("anchor-0.lean", "prior")]);
    publish(root, &original).unwrap();
    let ready_file = root.join(READY);
    let test_module = module_path!().split_once("::").unwrap().1;
    let mut child = Command::new(std::env::current_exe().unwrap())
        .arg("--exact")
        .arg(format!(
            "{test_module}::a_terminated_writer_does_not_wedge_retries"
        ))
        .env(CHILD_ROOT, root)
        .stdout(Stdio::null())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    while !ready_file.exists() && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(10));
    }
    let killed = child.kill();
    let status = child.wait().unwrap();
    assert!(
        ready_file.exists(),
        "child failed to acquire its lock: {status}"
    );
    killed.unwrap();
    assert!(!status.success());
    let stale = fs::read_to_string(ready_file).unwrap();

    // Check without blocking so an unreleased lock is an ordinary test failure.
    let lock = OpenOptions::new()
        .read(true)
        .write(true)
        .open(root.join(GENERATIONS).join(".publish-lock"))
        .unwrap();
    lock.try_lock().unwrap();
    drop(lock);
    let export = fixture(&[("anchor-0.lean", "complete retry")]);
    publish(root, &export).unwrap();
    check_manifest_records(
        root,
        &fs::read_to_string(root.join(MANIFEST)).unwrap(),
        &export,
    );
    check_manifest_records(root, &expected_manifest(&original), &original);
    assert!(root.join(GENERATIONS).join(stale).is_dir());
}

#[test]
fn a_stage_path_cannot_publish_a_replacement() {
    let scratch = Scratch::new();
    let root = &scratch.0;
    let previous = fixture(&[("anchor-0.lean", "prior")]);
    publish(root, &previous).unwrap();
    let export = fixture(&[("anchor-0.lean", "expected bytes")]);
    let prepared = Prepared::new(root, &export).unwrap();
    let staged = root.join(GENERATIONS).join(&prepared.stage.name);
    let detached = root.join(GENERATIONS).join("detached-stage");
    let moved = fs::rename(&staged, &detached);

    #[cfg(windows)]
    {
        assert!(moved.is_err(), "an open stage was renamed");
        assert_eq!(prepared.install().unwrap(), target(root, &export));
        check_manifest_records(root, &expected_manifest(&export), &export);
        assert!(!detached.exists());
    }
    #[cfg(unix)]
    {
        moved.unwrap();
        fs::create_dir_all(staged.join(RECORDS)).unwrap();
        let replacement = staged.join(RECORDS).join("anchor-0.lean");
        fs::write(&replacement, "replacement bytes").unwrap();
        fs::write(staged.join(MANIFEST), "replacement manifest").unwrap();

        assert_eq!(
            prepared.install().unwrap_err().kind(),
            ErrorKind::InvalidInput
        );
        assert!(!target(root, &export).exists());
        assert_eq!(fs::read(replacement).unwrap(), b"replacement bytes");
        assert_eq!(
            fs::read(detached.join(RECORDS).join("anchor-0.lean")).unwrap(),
            b"expected bytes"
        );
        check_manifest_records(
            root,
            &fs::read_to_string(root.join(MANIFEST)).unwrap(),
            &previous,
        );
    }
}

#[cfg(unix)]
#[test]
fn a_rebound_generation_directory_leaves_the_replacement_alone() {
    let scratch = Scratch::new();
    let root = &scratch.0;
    let original = fixture(&[("anchor-0.lean", "prior")]);
    publish(root, &original).unwrap();
    let prior_manifest = fs::read_to_string(root.join(MANIFEST)).unwrap();
    let candidate = fixture(&[("anchor-0.lean", "candidate")]);
    let prepared = Prepared::new(root, &candidate).unwrap();
    let generations = root.join(GENERATIONS);
    let detached = root.join("detached-generations");
    fs::rename(&generations, &detached).unwrap();
    fs::create_dir(&generations).unwrap();
    fs::write(generations.join("keep"), "replacement").unwrap();

    assert_eq!(
        prepared.install().unwrap_err().kind(),
        ErrorKind::InvalidInput
    );
    assert_eq!(
        fs::read_to_string(root.join(MANIFEST)).unwrap(),
        prior_manifest
    );
    assert_eq!(fs::read(generations.join("keep")).unwrap(), b"replacement");
    assert_eq!(generations.read_dir().unwrap().count(), 1);
    assert_eq!(
        fs::read(
            detached
                .join(target(root, &original).file_name().unwrap())
                .join("anchor-0.lean")
        )
        .unwrap(),
        b"prior"
    );
}

#[cfg(unix)]
#[test]
fn a_rebound_export_directory_keeps_both_manifests() {
    let scratch = Scratch::new();
    let root = scratch.0.join("export");
    let previous = fixture(&[("anchor-0.lean", "prior")]);
    publish(&root, &previous).unwrap();
    let candidate = fixture(&[("anchor-0.lean", "candidate")]);
    let prepared = Prepared::new(&root, &candidate).unwrap();
    let detached = scratch.0.join("detached-export");
    fs::rename(&root, &detached).unwrap();
    fs::create_dir(&root).unwrap();
    fs::write(root.join(MANIFEST), "replacement").unwrap();

    assert_eq!(
        prepared.install().unwrap_err().kind(),
        ErrorKind::InvalidInput
    );
    assert_eq!(fs::read(root.join(MANIFEST)).unwrap(), b"replacement");
    assert!(!root.join(GENERATIONS).exists());
    check_manifest_records(
        &detached,
        &fs::read_to_string(detached.join(MANIFEST)).unwrap(),
        &previous,
    );
    assert!(!target(&detached, &candidate).exists());
}

#[cfg(unix)]
#[test]
fn writable_export_and_generation_directories_are_refused() {
    use std::os::unix::fs::PermissionsExt;

    let scratch = Scratch::new();
    let root = &scratch.0;
    let first = fixture(&[("anchor-0.lean", "prior")]);
    fs::set_permissions(root, fs::Permissions::from_mode(0o770)).unwrap();
    assert_eq!(
        publish(root, &first).unwrap_err().kind(),
        ErrorKind::PermissionDenied
    );
    assert!(!root.join(GENERATIONS).exists());

    fs::set_permissions(root, fs::Permissions::from_mode(0o700)).unwrap();
    publish(root, &first).unwrap();
    let before = generations(root);
    fs::set_permissions(root.join(GENERATIONS), fs::Permissions::from_mode(0o707)).unwrap();
    let candidate = fixture(&[("anchor-0.lean", "candidate")]);
    assert_eq!(
        publish(root, &candidate).unwrap_err().kind(),
        ErrorKind::PermissionDenied
    );
    assert_eq!(generations(root), before);
    check_manifest_records(
        root,
        &fs::read_to_string(root.join(MANIFEST)).unwrap(),
        &first,
    );
}

#[cfg(target_vendor = "apple")]
#[test]
fn directory_write_acl_is_refused_even_with_protected_mode_bits() {
    use std::os::unix::fs::PermissionsExt;

    let scratch = Scratch::new();
    let root = &scratch.0;
    assert!(
        Command::new("chmod")
            .args([
                "+a",
                "everyone allow add_file,add_subdirectory,delete_child"
            ])
            .arg(root)
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(fs::metadata(root).unwrap().permissions().mode() & 0o022, 0);
    let error = publish(root, &fixture(&[("anchor-0.lean", "candidate")])).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::PermissionDenied);
    assert!(error.to_string().contains("extended ACL"));
    assert!(!root.join(GENERATIONS).exists());
}

#[cfg(windows)]
#[test]
fn an_inherit_only_write_grant_is_refused() {
    let scratch = Scratch::new();
    let root = &scratch.0;
    let grant = Command::new("icacls.exe")
        .arg(root)
        .args(["/grant", "*S-1-1-0:(OI)(CI)(IO)(WD)"])
        .output()
        .unwrap();
    assert!(
        grant.status.success(),
        "icacls failed: {} {}",
        String::from_utf8_lossy(&grant.stdout),
        String::from_utf8_lossy(&grant.stderr)
    );
    let error = publish(root, &fixture(&[("anchor-0.lean", "candidate")])).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::PermissionDenied);
    assert!(error.to_string().contains("DACL grants write access"));
    assert!(!root.join(GENERATIONS).exists());
}
