//! Thin orchestration wrappers over [`merci::verify`] and [`merci::capture`].

use std::path::Path;

use merci::capture::extract::{CaptureAction, CaptureOutcome, run_captures};
use merci::capture::manifest::{CaptureManifest, CaptureSpec};
use merci::capture::toolchain::{resolve_aeneas_root, verify_and_stage};
use merci::verify::{SuiteOutcome, VerifyManifest, VerifyOptions, run_suites_traced};
use serde::Serialize;

use crate::layout::{Component, MarcellusRoot};

/// Summary returned by [`run_component_verify`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VerifyRunReport {
    /// Verified component.
    pub component: Component,
    /// Completed suite outcomes.
    pub outcomes: Vec<SuiteOutcome>,
    /// Number of trace steps recorded by `merci::verify`.
    pub trace_steps: usize,
}

/// Summary returned by [`run_component_captures`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CaptureRunReport {
    /// Component whose captures ran.
    pub component: Component,
    /// Whether captures were checked or written.
    pub action: CaptureAction,
    /// Per-target capture outcomes.
    pub outcomes: Vec<CaptureOutcome>,
}

/// Runs named suites (or all suites when `suites` is empty) declared in
/// `<component>/proofs/verify.toml` via [`merci::verify::run_suites_traced`].
///
/// # Errors
/// Returns an error if the component has no `proofs/verify.toml`, a suite is
/// unknown, or verification fails.
pub fn run_component_verify(
    root: &MarcellusRoot,
    component: Component,
    suites: &[String],
    options: &VerifyOptions,
) -> Result<VerifyRunReport, String> {
    let dir = root.component_dir(component)?;
    let manifest_path = dir.join("proofs").join("verify.toml");
    if !manifest_path.is_file() {
        return Err(format!(
            "component '{component}' has no proofs/verify.toml at {}",
            manifest_path.display()
        ));
    }
    let manifest = VerifyManifest::load(&manifest_path)
        .map_err(|e| format!("{component}: cannot load proofs/verify.toml: {e}"))?;
    let selected: Vec<String> = if suites.is_empty() {
        manifest.suites.keys().cloned().collect()
    } else {
        suites.to_vec()
    };
    let (trace, result) = run_suites_traced(&manifest, &selected, &dir, options);
    let outcomes = result.map_err(|e| format!("{component}: verify failed: {e}"))?;
    Ok(VerifyRunReport {
        component,
        outcomes,
        trace_steps: trace.steps.len(),
    })
}

/// Runs named capture targets (or all targets when `targets` is empty) declared
/// in `<component>/proofs/capture.toml` via [`merci::capture::extract::run_captures`].
///
/// # Errors
/// Returns an error if `proofs/capture.toml` is missing/invalid, a target is
/// unknown, toolchain staging fails, or any capture check/write fails.
pub fn run_component_captures(
    root: &MarcellusRoot,
    component: Component,
    targets: &[String],
    action: CaptureAction,
    verify_profiles: bool,
    aeneas_root: Option<&Path>,
    keep_scratch: bool,
) -> Result<CaptureRunReport, String> {
    let dir = root.component_dir(component)?;
    let manifest_path = dir.join("proofs").join("capture.toml");
    if !manifest_path.is_file() {
        return Err(format!(
            "component '{component}' has no proofs/capture.toml at {}",
            manifest_path.display()
        ));
    }
    let manifest = CaptureManifest::load(&manifest_path)
        .map_err(|e| format!("{component}: cannot load proofs/capture.toml: {e}"))?;
    let mut specs: Vec<CaptureSpec> = if targets.is_empty() {
        manifest.captures.values().cloned().collect()
    } else {
        let mut chosen = Vec::with_capacity(targets.len());
        for name in targets {
            let spec = manifest.captures.get(name).ok_or_else(|| {
                format!("{component}: unknown capture target '{name}' in proofs/capture.toml")
            })?;
            chosen.push(spec.clone());
        }
        chosen
    };
    if verify_profiles {
        for spec in &mut specs {
            spec.verify_profiles = true;
        }
    }
    let resolved_aeneas = resolve_aeneas_root(aeneas_root)
        .map_err(|e| format!("{component}: cannot resolve Aeneas root: {e}"))?;
    let toolchain = verify_and_stage(&manifest.toolchain, &resolved_aeneas, None)
        .map_err(|e| format!("{component}: toolchain verification failed: {e}"))?;
    let outcomes = run_captures(&manifest, &specs, &toolchain, &dir, action, keep_scratch)
        .map_err(|e| format!("{component}: capture failed: {e}"))?;
    Ok(CaptureRunReport {
        component,
        action,
        outcomes,
    })
}
