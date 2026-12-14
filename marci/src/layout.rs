//! Marcellus component definitions and checkout layout discovery.

use std::fmt;
use std::path::{Path, PathBuf};
use std::str::FromStr;

use merci::hygiene::HygienePolicy;
use serde::Serialize;

/// A first-party Marcellus physics/simulation component.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Component {
    /// Conservative electromagnetic currents, heat certificates, and mesh transfers (`max`).
    Max,
    /// Conservative transport, Stokes flow, and event-driven simulation (`navier`).
    Navier,
    /// Periodic quasi-static and Hall magnetohydrodynamics (`mhd`).
    Mhd,
}

impl Component {
    /// All Marcellus components in canonical dependency order.
    pub const ALL: [Self; 3] = [Self::Max, Self::Navier, Self::Mhd];

    /// Directory and crate identifier for this component.
    #[must_use]
    pub const fn id(self) -> &'static str {
        match self {
            Self::Max => "max",
            Self::Navier => "navier",
            Self::Mhd => "mhd",
        }
    }

    /// Expected SPDX license expression for Marcellus components.
    #[must_use]
    pub const fn expected_license(self) -> &'static str {
        "AGPL-3.0-only"
    }

    /// Default [`HygienePolicy`] enforced for this component.
    ///
    /// `max` is zero-external-dependency by policy; `navier` and `mhd` enforce
    /// the standard safe-Rust, no-build-script, no-redirection policy.
    #[must_use]
    pub fn hygiene_policy(self) -> HygienePolicy {
        let mut policy = HygienePolicy::default();
        if self == Self::Max {
            policy.require_zero_external_deps = true;
        }
        policy
    }
}

impl fmt::Display for Component {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.id())
    }
}

impl FromStr for Component {
    type Err = String;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        match value {
            "max" => Ok(Self::Max),
            "navier" => Ok(Self::Navier),
            "mhd" => Ok(Self::Mhd),
            other => Err(format!(
                "unknown Marcellus component '{other}' (expected one of: max, navier, mhd)"
            )),
        }
    }
}

/// Resolved root containing one or more Marcellus components (`max/`, `navier/`, `mhd/`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MarcellusRoot {
    root: PathBuf,
    present: Vec<Component>,
}

impl MarcellusRoot {
    /// Resolves a Marcellus root from an explicit directory or by searching the
    /// current directory and its parent (so invoking `marci` from inside
    /// `marci/`, `max/`, `navier/`, or `mhd/` works automatically).
    ///
    /// # Errors
    /// Returns an error if the root cannot be canonicalized or contains none of
    /// `{max, navier, mhd}` with a `Cargo.toml`.
    pub fn discover(explicit: Option<&Path>) -> Result<Self, String> {
        if let Some(path) = explicit {
            return Self::open(path);
        }
        let cwd = std::env::current_dir()
            .map_err(|e| format!("cannot determine current directory: {e}"))?;
        if let Ok(found) = Self::open(&cwd) {
            return Ok(found);
        }
        if let Some(parent) = cwd.parent()
            && let Ok(found) = Self::open(parent)
        {
            return Ok(found);
        }
        Err(format!(
            "no Marcellus components (max, navier, mhd) found under {} or its parent; pass --root DIR",
            cwd.display()
        ))
    }

    /// Opens an explicit directory containing Marcellus component subdirectories.
    ///
    /// # Errors
    /// Returns an error if `root` cannot be canonicalized or has no components.
    pub fn open(root: &Path) -> Result<Self, String> {
        let canonical = std::fs::canonicalize(root)
            .map_err(|e| format!("cannot canonicalize {}: {e}", root.display()))?;
        let present: Vec<Component> = Component::ALL
            .into_iter()
            .filter(|c| canonical.join(c.id()).join("Cargo.toml").is_file())
            .collect();
        if present.is_empty() {
            return Err(format!(
                "no Marcellus components (max, navier, mhd) found under {}",
                canonical.display()
            ));
        }
        Ok(Self {
            root: canonical,
            present,
        })
    }

    /// Canonical path to the resolved root directory.
    #[must_use]
    pub fn path(&self) -> &Path {
        &self.root
    }

    /// Components discovered under this root, in canonical order.
    #[must_use]
    pub fn present(&self) -> &[Component] {
        &self.present
    }

    /// Returns `true` if `root/Cargo.toml` exists (unified monorepo layout).
    #[must_use]
    pub fn is_monorepo(&self) -> bool {
        self.root.join("Cargo.toml").is_file()
    }

    /// Returns the checkout directory for `component`, failing if absent.
    ///
    /// # Errors
    /// Returns an error if `component` is not present under this root.
    pub fn component_dir(&self, component: Component) -> Result<PathBuf, String> {
        let dir = self.root.join(component.id());
        if dir.join("Cargo.toml").is_file() {
            Ok(dir)
        } else {
            Err(format!(
                "component '{component}' not found under {}",
                self.root.display()
            ))
        }
    }

    /// Resolves a requested component subset, defaulting to all present components.
    ///
    /// # Errors
    /// Returns an error if any requested component is not present under this root.
    pub fn select(&self, requested: &[Component]) -> Result<Vec<Component>, String> {
        if requested.is_empty() {
            return Ok(self.present.clone());
        }
        let mut selected = Vec::new();
        for &component in requested {
            let _ = self.component_dir(component)?;
            if !selected.contains(&component) {
                selected.push(component);
            }
        }
        Ok(selected)
    }
}
