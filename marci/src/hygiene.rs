//! Multi-component `merci::hygiene` runner with Marcellus policies.

use std::fs;
use std::path::Path;

use merci::hygiene::{HygieneFinding, HygieneReport, check_workspace};
use serde::Serialize;

use crate::layout::{Component, MarcellusRoot};

/// Hygiene audit outcome for one Marcellus component.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ComponentHygiene {
    /// Audited component.
    pub component: Component,
    /// Whether `require_zero_external_deps` was enforced.
    pub zero_external_deps: bool,
    /// Number of Cargo manifests audited.
    pub manifests_checked: usize,
    /// Number of Rust files audited.
    pub rust_files_checked: usize,
    /// Findings reported by `merci::hygiene::check_workspace` and monorepo checks.
    pub findings: Vec<HygieneFinding>,
}

impl ComponentHygiene {
    /// Returns `true` when zero hygiene findings were reported.
    #[must_use]
    pub fn is_clean(&self) -> bool {
        self.findings.is_empty()
    }
}

/// Aggregated hygiene report across selected Marcellus components.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EcosystemHygieneReport {
    /// Per-component hygiene reports in canonical order.
    pub components: Vec<ComponentHygiene>,
}

impl EcosystemHygieneReport {
    /// Returns `true` when every audited component is clean.
    #[must_use]
    pub fn is_clean(&self) -> bool {
        self.components.iter().all(ComponentHygiene::is_clean)
    }
}

/// Runs `merci::hygiene::check_workspace` across the selected Marcellus
/// components using each component's default Marcellus policy.
///
/// In a unified monorepo checkout where `Cargo.lock` lives at the workspace
/// root rather than inside each component subdirectory, zero-external-dep
/// components (`max`) are verified directly against their `Cargo.toml`
/// dependency tables so lockfile hoisting does not produce false positives.
///
/// # Errors
/// Returns an error if a requested component is absent or `merci::hygiene`
/// cannot read a component's root manifest.
pub fn check_ecosystem_hygiene(
    root: &MarcellusRoot,
    requested: &[Component],
) -> Result<EcosystemHygieneReport, String> {
    let selected = root.select(requested)?;
    let mut components = Vec::with_capacity(selected.len());
    for component in selected {
        let dir = root.component_dir(component)?;
        let mut policy = component.hygiene_policy();
        let enforce_zero_deps = policy.require_zero_external_deps;
        let hoisted_lockfile =
            enforce_zero_deps && root.is_monorepo() && !dir.join("Cargo.lock").is_file();
        if hoisted_lockfile {
            policy.require_zero_external_deps = false;
        }
        let report: HygieneReport = check_workspace(&dir, &policy)
            .map_err(|e| format!("{component}: hygiene check failed: {e}"))?;
        let mut findings = report.findings;
        if hoisted_lockfile {
            check_manifest_zero_deps(&dir, &mut findings);
        }
        components.push(ComponentHygiene {
            component,
            zero_external_deps: enforce_zero_deps,
            manifests_checked: report.manifests_checked,
            rust_files_checked: report.rust_files_checked,
            findings,
        });
    }
    Ok(EcosystemHygieneReport { components })
}

fn check_manifest_zero_deps(component_dir: &Path, findings: &mut Vec<HygieneFinding>) {
    let mut manifests = vec![("Cargo.toml".to_owned(), component_dir.join("Cargo.toml"))];
    let crates_dir = component_dir.join("crates");
    if let Ok(entries) = fs::read_dir(&crates_dir) {
        let mut subdirs: Vec<_> = entries.flatten().map(|e| e.path()).collect();
        subdirs.sort();
        for sub in subdirs {
            let manifest = sub.join("Cargo.toml");
            if manifest.is_file()
                && let Some(name) = sub.file_name().and_then(|n| n.to_str())
            {
                manifests.push((format!("crates/{name}/Cargo.toml"), manifest));
            }
        }
    }
    for (rel, path) in manifests {
        let Ok(text) = fs::read_to_string(&path) else {
            findings.push(HygieneFinding {
                path: rel,
                rule: "deps.manifest_unreadable",
                message: "cannot read manifest for zero-dependency audit".to_owned(),
            });
            continue;
        };
        let Ok(parsed) = text.parse::<toml::Table>() else {
            findings.push(HygieneFinding {
                path: rel,
                rule: "deps.manifest_invalid",
                message: "cannot parse manifest for zero-dependency audit".to_owned(),
            });
            continue;
        };
        for section in ["dependencies", "dev-dependencies", "build-dependencies"] {
            if let Some(table) = parsed.get(section).and_then(toml::Value::as_table) {
                for (dep_name, spec) in table {
                    let is_local = spec
                        .as_table()
                        .is_some_and(|t| t.contains_key("path") && !t.contains_key("version"));
                    if !is_local {
                        findings.push(HygieneFinding {
                            path: rel.clone(),
                            rule: "deps.external_forbidden",
                            message: format!(
                                "[{section}].{dep_name}: external dependencies are forbidden for zero-dep component"
                            ),
                        });
                    }
                }
            }
        }
    }
}
