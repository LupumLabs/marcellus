//! Integration tests for `marci` layout, inventory, coherence, and hygiene.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use marci::{
    Component, MarcellusRoot, check_coherence, check_ecosystem_hygiene, inspect_ecosystem,
};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("{prefix}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn sample_capture_toml(charon_version: &str, charon_sha: &str) -> String {
    let hex_a = "a".repeat(64);
    let hex_b = "b".repeat(64);
    let hex_c = "c".repeat(64);
    let hex_d = "d".repeat(64);
    let hex_e = "e".repeat(64);
    let hex_f = "f".repeat(64);
    let hex_1 = "1".repeat(64);
    let hex_2 = "2".repeat(64);
    format!(
        r#"[toolchain]
charon_version = "{charon_version}"
rust_toolchain = "nightly-2026-06-01"
aeneas_version = "aeneas daa85d7e"
charon_sha256 = "{charon_sha}"
charon_driver_sha256 = "{hex_a}"
aeneas_sha256 = "{hex_b}"
aeneas_zstd_sha256 = "{hex_c}"
aeneas_gmp_sha256 = "{hex_d}"
rustc_sha256 = "{hex_e}"
rustc_driver_file = "librustc_driver-test.dylib"
rustc_driver_sha256 = "{hex_f}"
rust_sysroot_rlibs_sha256 = "{hex_1}"

[capture.demo]
source = "src/lib.rs"
crate_name = "demo"
edition = "2024"
start_from = ["crate::id"]
namespace = "Demo.Generated"
subdir = "Demo/Generated"
lean_file = "Demo.lean"
check_only = true

[toolchain.rust_llvm_sha256]
"libLLVM-test.dylib" = "{hex_2}"
"#
    )
}

fn write_component(
    dir: &Path,
    name: &str,
    license: &str,
    lib_rs: &str,
    capture_toml: Option<&str>,
) {
    fs::create_dir_all(dir.join("src")).expect("create src");
    fs::write(
        dir.join("Cargo.toml"),
        format!(
            r#"[package]
name = "{name}"
version = "0.1.0"
edition = "2024"
license = "{license}"
build = false

[lints.rust]
unsafe_code = "forbid"
"#
        ),
    )
    .expect("write Cargo.toml");
    fs::write(
        dir.join("Cargo.lock"),
        format!(
            r#"version = 4

[[package]]
name = "{name}"
version = "0.1.0"
"#
        ),
    )
    .expect("write Cargo.lock");
    fs::write(dir.join("src/lib.rs"), lib_rs).expect("write src/lib.rs");
    if let Some(capture) = capture_toml {
        fs::create_dir_all(dir.join("proofs")).expect("create proofs");
        fs::write(dir.join("proofs/capture.toml"), capture).expect("write capture.toml");
    }
}

#[test]
fn component_policies_match_marcellus_rules() {
    assert!(Component::Max.hygiene_policy().require_zero_external_deps);
    assert!(
        !Component::Navier
            .hygiene_policy()
            .require_zero_external_deps
    );
    assert!(!Component::Mhd.hygiene_policy().require_zero_external_deps);
    assert_eq!("max".parse::<Component>().unwrap(), Component::Max);
    assert_eq!("navier".parse::<Component>().unwrap(), Component::Navier);
    assert_eq!("mhd".parse::<Component>().unwrap(), Component::Mhd);
    assert!("unknown".parse::<Component>().is_err());
}

#[test]
fn clean_ecosystem_passes_inventory_coherence_and_hygiene() {
    let tmp = TempDir::new("marci-clean");
    let sha = "0".repeat(64);
    let capture = sample_capture_toml("0.1.232", &sha);
    let safe_lib = "#![forbid(unsafe_code)]\npub fn id(x: u32) -> u32 { x }\n";

    write_component(
        &tmp.path().join("max"),
        "max",
        "AGPL-3.0-only",
        safe_lib,
        Some(&capture),
    );
    write_component(
        &tmp.path().join("navier"),
        "navier",
        "AGPL-3.0-only",
        safe_lib,
        Some(&capture),
    );

    let root = MarcellusRoot::open(tmp.path()).expect("open root");
    assert_eq!(root.present(), &[Component::Max, Component::Navier]);
    assert!(!root.is_monorepo());

    let inv = inspect_ecosystem(&root, &[]).expect("inspect");
    assert_eq!(inv.components.len(), 2);
    assert!(inv.components.iter().all(|c| c.manifest_errors.is_empty()));
    assert_eq!(inv.components[0].capture_targets, vec!["demo"]);

    let coherence = check_coherence(&root, &[]).expect("coherence");
    assert!(coherence.is_clean(), "findings: {:?}", coherence.findings);
    assert_eq!(
        coherence.capture_manifests_checked,
        vec![Component::Max, Component::Navier]
    );

    let hygiene = check_ecosystem_hygiene(&root, &[]).expect("hygiene");
    assert!(hygiene.is_clean(), "hygiene: {:?}", hygiene.components);

    // Ensure every report serializes cleanly to JSON.
    let _ = serde_json::to_string(&inv).expect("serialize inventory");
    let _ = serde_json::to_string(&coherence).expect("serialize coherence");
    let _ = serde_json::to_string(&hygiene).expect("serialize hygiene");
}

#[test]
fn coherence_detects_license_mismatch_and_toolchain_pin_drift() {
    let tmp = TempDir::new("marci-drift");
    let sha_a = "0".repeat(64);
    let sha_b = "9".repeat(64);
    let safe_lib = "#![forbid(unsafe_code)]\npub fn id(x: u32) -> u32 { x }\n";

    write_component(
        &tmp.path().join("max"),
        "max",
        "AGPL-3.0-only",
        safe_lib,
        Some(&sample_capture_toml("0.1.232", &sha_a)),
    );
    write_component(
        &tmp.path().join("mhd"),
        "mhd",
        "MIT",
        safe_lib,
        Some(&sample_capture_toml("0.1.233", &sha_b)),
    );

    let root = MarcellusRoot::open(tmp.path()).expect("open root");
    let report = check_coherence(&root, &[]).expect("coherence");
    assert!(!report.is_clean());
    assert!(report.findings.iter().any(|f| f.rule == "license.mismatch"));
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.rule == "toolchain.pin_drift" && f.message.contains("charon_version"))
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.rule == "toolchain.pin_drift" && f.message.contains("charon_sha256"))
    );
}

#[test]
fn hygiene_detects_unsafe_code_in_component() {
    let tmp = TempDir::new("marci-unsafe");
    let bad_lib = "pub fn bad() { unsafe {} }\n";
    write_component(
        &tmp.path().join("mhd"),
        "mhd",
        "AGPL-3.0-only",
        bad_lib,
        None,
    );

    let root = MarcellusRoot::open(tmp.path()).expect("open root");
    let hygiene = check_ecosystem_hygiene(&root, &[Component::Mhd]).expect("hygiene");
    assert!(!hygiene.is_clean());
    assert!(!hygiene.components[0].findings.is_empty());
}

#[test]
fn monorepo_hoisted_lockfile_enforces_max_zero_external_deps() {
    let tmp = TempDir::new("marci-monorepo");
    fs::write(
        tmp.path().join("Cargo.toml"),
        "[workspace]\nresolver = \"3\"\nmembers = [\"max\"]\n",
    )
    .expect("write root Cargo.toml");
    let safe_lib = "#![forbid(unsafe_code)]\npub fn id(x: u32) -> u32 { x }\n";
    write_component(
        &tmp.path().join("max"),
        "max",
        "AGPL-3.0-only",
        safe_lib,
        None,
    );
    // Remove per-component Cargo.lock to mimic unified monorepo layout.
    fs::remove_file(tmp.path().join("max/Cargo.lock")).expect("remove sub-lockfile");

    let root = MarcellusRoot::open(tmp.path()).expect("open monorepo");
    assert!(root.is_monorepo());
    let clean = check_ecosystem_hygiene(&root, &[Component::Max]).expect("hygiene");
    assert!(
        clean.is_clean(),
        "unexpected findings: {:?}",
        clean.components
    );

    // Adding an external dependency must be caught even without max/Cargo.lock.
    let mut manifest = fs::read_to_string(tmp.path().join("max/Cargo.toml")).unwrap();
    manifest.push_str("\n[dependencies]\nserde = \"1\"\n");
    fs::write(tmp.path().join("max/Cargo.toml"), manifest).unwrap();
    let dirty = check_ecosystem_hygiene(&root, &[Component::Max]).expect("hygiene");
    assert!(!dirty.is_clean());
    assert!(
        dirty.components[0]
            .findings
            .iter()
            .any(|f| f.rule == "deps.external_forbidden")
    );
}

#[test]
fn marci_cli_version_and_json_commands() {
    let bin = env!("CARGO_BIN_EXE_marci");
    let ver = std::process::Command::new(bin)
        .arg("--version")
        .output()
        .expect("run marci --version");
    assert!(ver.status.success());
    assert_eq!(
        String::from_utf8_lossy(&ver.stdout).trim(),
        format!("marci {}", env!("CARGO_PKG_VERSION"))
    );

    let tmp = TempDir::new("marci-cli");
    let sha = "0".repeat(64);
    let capture = sample_capture_toml("0.1.232", &sha);
    let safe_lib = "#![forbid(unsafe_code)]\npub fn id(x: u32) -> u32 { x }\n";
    write_component(
        &tmp.path().join("max"),
        "max",
        "AGPL-3.0-only",
        safe_lib,
        Some(&capture),
    );

    for sub in ["status", "coherence", "hygiene"] {
        let out = std::process::Command::new(bin)
            .args(["--root", tmp.path().to_str().unwrap(), "--json", sub])
            .output()
            .expect("run marci subcommand");
        assert!(
            out.status.success(),
            "{sub} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let parsed: serde_json::Value =
            serde_json::from_slice(&out.stdout).expect("valid JSON output");
        assert!(parsed.is_object(), "{sub} should return a JSON object");
    }
}
