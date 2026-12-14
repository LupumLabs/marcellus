//! Cross-component coherence checks across the Marcellus ecosystem.
//!
//! Verifies invariants that span multiple Marcellus crates and therefore sit
//! above any single repository's `merci` invocation:
//! - uniform `AGPL-3.0-only` licensing across components,
//! - aligned Charon, Aeneas, and nightly `rustc` pins across every component's
//!   `proofs/capture.toml`.

use std::fmt;

use merci::capture::manifest::{CaptureManifest, ToolchainPins};
use serde::Serialize;

use crate::inventory::read_cargo_summary;
use crate::layout::{Component, MarcellusRoot};

/// One ecosystem coherence violation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoherenceFinding {
    /// Component where the discrepancy was detected (or baseline comparison pair).
    pub component: Component,
    /// Stable rule identifier (e.g. `license.mismatch`, `toolchain.pin_drift`).
    pub rule: &'static str,
    /// Human-readable description of the discrepancy.
    pub message: String,
}

impl fmt::Display for CoherenceFinding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}: {}", self.rule, self.component, self.message)
    }
}

/// Complete report of a Marcellus coherence check.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoherenceReport {
    /// Components checked.
    pub components_checked: Vec<Component>,
    /// Components whose `proofs/capture.toml` pins were compared.
    pub capture_manifests_checked: Vec<Component>,
    /// Coherence violations in deterministic order.
    pub findings: Vec<CoherenceFinding>,
}

impl CoherenceReport {
    /// Returns `true` when zero coherence violations were detected.
    #[must_use]
    pub fn is_clean(&self) -> bool {
        self.findings.is_empty()
    }
}

/// Checks AGPL-3.0-only licensing and Charon/Aeneas/rustc toolchain pin
/// alignment across the selected Marcellus components.
///
/// # Errors
/// Returns an error if any requested component is missing under `root`.
pub fn check_coherence(
    root: &MarcellusRoot,
    requested: &[Component],
) -> Result<CoherenceReport, String> {
    let selected = root.select(requested)?;
    let mut findings = Vec::new();
    let mut capture_manifests_checked = Vec::new();
    let mut baseline: Option<(Component, ToolchainPins)> = None;

    for &component in &selected {
        let dir = root.component_dir(component)?;
        let mut cargo_errors = Vec::new();
        let (_, license) = read_cargo_summary(&dir.join("Cargo.toml"), &mut cargo_errors);
        for error in cargo_errors {
            findings.push(CoherenceFinding {
                component,
                rule: "manifest.unreadable",
                message: error,
            });
        }
        let expected = component.expected_license();
        match license.as_deref() {
            Some(actual) if actual == expected => {}
            Some(actual) => findings.push(CoherenceFinding {
                component,
                rule: "license.mismatch",
                message: format!("expected license '{expected}', found '{actual}'"),
            }),
            None => findings.push(CoherenceFinding {
                component,
                rule: "license.missing",
                message: format!("Cargo.toml does not declare license '{expected}'"),
            }),
        }

        let capture_path = dir.join("proofs").join("capture.toml");
        if !capture_path.is_file() {
            continue;
        }
        match CaptureManifest::load(&capture_path) {
            Ok(manifest) => {
                capture_manifests_checked.push(component);
                if let Some((base_component, base_pins)) = &baseline {
                    compare_toolchain_pins(
                        *base_component,
                        base_pins,
                        component,
                        &manifest.toolchain,
                        &mut findings,
                    );
                } else {
                    baseline = Some((component, manifest.toolchain));
                }
            }
            Err(error) => findings.push(CoherenceFinding {
                component,
                rule: "capture.invalid_manifest",
                message: format!("proofs/capture.toml failed to load: {error}"),
            }),
        }
    }

    Ok(CoherenceReport {
        components_checked: selected,
        capture_manifests_checked,
        findings,
    })
}

fn compare_toolchain_pins(
    base_component: Component,
    base: &ToolchainPins,
    component: Component,
    other: &ToolchainPins,
    findings: &mut Vec<CoherenceFinding>,
) {
    for field in base.diff(other) {
        findings.push(CoherenceFinding {
            component,
            rule: "toolchain.pin_drift",
            message: format!(
                "proofs/capture.toml [toolchain].{field} differs from {base_component}"
            ),
        });
    }
}
