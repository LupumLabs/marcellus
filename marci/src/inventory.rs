//! Component inventory across Marcellus manifests and proof directories.

use std::fs;
use std::path::Path;

use merci::capture::manifest::CaptureManifest;
use merci::verify::VerifyManifest;
use serde::Serialize;

use crate::layout::{Component, MarcellusRoot};

/// Summarized metadata and proof surface for one Marcellus component.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ComponentInventory {
    /// Component identifier.
    pub component: Component,
    /// Path to the component root directory.
    pub path: String,
    /// Package version from `Cargo.toml`, if declared directly.
    pub version: Option<String>,
    /// SPDX license from `Cargo.toml` (or `"workspace"` when inherited).
    pub license: Option<String>,
    /// Whether `proofs/lakefile.toml` is present.
    pub has_lean_workspace: bool,
    /// Whether a detached `proofs/native/Cargo.toml` exists.
    pub has_native_proof_tool: bool,
    /// Capture targets declared in `proofs/capture.toml`.
    pub capture_targets: Vec<String>,
    /// Pinned Charon version from `proofs/capture.toml`, if present.
    pub charon_version: Option<String>,
    /// Pinned Aeneas version from `proofs/capture.toml`, if present.
    pub aeneas_version: Option<String>,
    /// Pinned nightly `rustc` toolchain from `proofs/capture.toml`, if present.
    pub rust_toolchain: Option<String>,
    /// Named verification suites declared in `proofs/verify.toml`.
    pub verify_suites: Vec<String>,
    /// Parse or load errors encountered while reading proof manifests.
    pub manifest_errors: Vec<String>,
}

/// Ecosystem-wide inventory report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EcosystemInventory {
    /// Canonical root directory inspected.
    pub root: String,
    /// Whether a unified root `Cargo.toml` is present.
    pub is_monorepo: bool,
    /// Per-component inventories in selection order.
    pub components: Vec<ComponentInventory>,
}

/// Inspects the selected Marcellus components and collects their manifest,
/// capture, verify, and Lean workspace metadata.
///
/// # Errors
/// Returns an error if any requested component is missing under `root`.
pub fn inspect_ecosystem(
    root: &MarcellusRoot,
    requested: &[Component],
) -> Result<EcosystemInventory, String> {
    let selected = root.select(requested)?;
    let mut components = Vec::with_capacity(selected.len());
    for component in selected {
        let dir = root.component_dir(component)?;
        components.push(inspect_component(component, &dir));
    }
    Ok(EcosystemInventory {
        root: root.path().display().to_string(),
        is_monorepo: root.is_monorepo(),
        components,
    })
}

fn inspect_component(component: Component, dir: &Path) -> ComponentInventory {
    let mut manifest_errors = Vec::new();
    let (version, license) = read_cargo_summary(&dir.join("Cargo.toml"), &mut manifest_errors);

    let proofs_dir = dir.join("proofs");
    let has_lean_workspace = proofs_dir.join("lakefile.toml").is_file();
    let has_native_proof_tool = proofs_dir.join("native").join("Cargo.toml").is_file();

    let mut capture_targets = Vec::new();
    let mut charon_version = None;
    let mut aeneas_version = None;
    let mut rust_toolchain = None;
    let capture_path = proofs_dir.join("capture.toml");
    if capture_path.is_file() {
        match CaptureManifest::load(&capture_path) {
            Ok(manifest) => {
                charon_version = Some(manifest.toolchain.charon_version);
                aeneas_version = Some(manifest.toolchain.aeneas_version);
                rust_toolchain = Some(manifest.toolchain.rust_toolchain);
                capture_targets = manifest.captures.into_keys().collect();
            }
            Err(error) => manifest_errors.push(format!("proofs/capture.toml: {error}")),
        }
    }

    let mut verify_suites = Vec::new();
    let verify_path = proofs_dir.join("verify.toml");
    if verify_path.is_file() {
        match VerifyManifest::load(&verify_path) {
            Ok(manifest) => {
                verify_suites = manifest.suites.into_keys().collect();
            }
            Err(error) => manifest_errors.push(format!("proofs/verify.toml: {error}")),
        }
    }

    ComponentInventory {
        component,
        path: dir.display().to_string(),
        version,
        license,
        has_lean_workspace,
        has_native_proof_tool,
        capture_targets,
        charon_version,
        aeneas_version,
        rust_toolchain,
        verify_suites,
        manifest_errors,
    }
}

pub(crate) fn read_cargo_summary(
    manifest_path: &Path,
    errors: &mut Vec<String>,
) -> (Option<String>, Option<String>) {
    let text = match fs::read_to_string(manifest_path) {
        Ok(text) => text,
        Err(error) => {
            errors.push(format!("Cargo.toml: {error}"));
            return (None, None);
        }
    };
    let parsed: toml::Table = match text.parse() {
        Ok(table) => table,
        Err(error) => {
            errors.push(format!("Cargo.toml: {error}"));
            return (None, None);
        }
    };
    let Some(package) = parsed.get("package").and_then(toml::Value::as_table) else {
        return (None, None);
    };
    let version = package
        .get("version")
        .and_then(toml::Value::as_str)
        .map(str::to_owned);
    let license = match package.get("license") {
        Some(toml::Value::String(value)) => Some(value.clone()),
        Some(toml::Value::Table(table))
            if table.get("workspace") == Some(&toml::Value::Boolean(true)) =>
        {
            Some("workspace".to_owned())
        }
        _ => None,
    };
    (version, license)
}
