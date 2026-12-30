//! Dataset manifests: raw documents to validated, path-confined manifests.
//!
//! A manifest enumerates the source items of a dataset and, for paired
//! training, their aligned target audio (PRD §18.1). This module is the
//! raw→validated typestate for that document (refoundation A5): deserialization
//! lands *only* in [`RawDatasetManifest`], whose sole exit is the validating
//! constructor [`RawDatasetManifest::validate`]. There is no other way to
//! obtain a [`Manifest`], so a consumer cannot be handed an unchecked document
//! The old "forgot to call `validate()`" hole is closed by type, not by
//! discipline.
//!
//! What the two tiers separate:
//!
//! - [`RawDatasetManifest`] / [`RawDatasetItem`] are plain serde data with
//!   `#[serde(deny_unknown_fields)]`. A typo'd or misplaced field is a parse
//!   error, so the CLI no longer needs a mirrored strict-config schema to gain
//!   the same rejection. Fields are public; the type carries no invariants.
//! - [`Manifest`] / [`ManifestItem`] speak the domain vocabulary: a
//!   [`SampleRate`] (never a raw `u32` that could be zero), a [`SourceKind`]
//!   enum (never a stringly `source_type`), and [`ItemPath`]-typed paths whose
//!   confinement invariant is carried by the type. Fields are private; the
//!   accessors hand back proven values.
//!
//! [`ItemPath`] is where path confinement becomes structural: a value of that
//! type is provably relative and non-escaping, and [`ItemPath::join`] is the
//! only filesystem-facing operation this module exports. Nothing else can turn
//! a manifest string into a `PathBuf`.

use std::collections::HashSet;
use std::path::{Component, Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::error::{Error, Result};
use crate::latent::Metadata;
use crate::time::SampleRate;

/// The source modality of a dataset (PRD §14.1).
///
/// Parsed once, here, from the manifest's `source_type` field; threaded as this
/// enum everywhere thereafter, replacing the stringly `source_type: String`
/// flow that was re-reconciled per consumer. `#[non_exhaustive]`, so a future
/// modality is an additive change and downstream matches keep a wildcard arm.
///
/// The serde representation matches the historical strings exactly
/// (`"tabular"`, `"time_series"`, `"embeddings"`); an unknown modality is a
/// parse error, not a silent fallback.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
#[non_exhaustive]
pub enum SourceKind {
    /// One feature row per item.
    Tabular,
    /// Equal-length rows laid out as `[steps, channels]`.
    TimeSeries,
    /// One embedding vector per item.
    Embeddings,
}

impl std::fmt::Display for SourceKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let s = match self {
            SourceKind::Tabular => "tabular",
            SourceKind::TimeSeries => "time_series",
            SourceKind::Embeddings => "embeddings",
        };
        f.write_str(s)
    }
}

/// A validated, root-relative, non-escaping item path.
///
/// The confinement invariant of PRD §18.1 as a type: an `ItemPath` is provably
/// relative, contains at least one real path component, and has no
/// parent-directory (`..`), root, or drive-prefix component, so a manifest
/// cannot name a file outside the dataset root a caller selects. `./`
/// (current-directory) components are permitted and ignored. The invariant is
/// checked once, by [`new`](Self::new), and thereafter carried by the type;
/// [`join`](Self::join) is the only operation that touches the filesystem
/// namespace.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(transparent)]
pub struct ItemPath(PathBuf);

impl ItemPath {
    /// Validate a manifest path string into a confined [`ItemPath`].
    ///
    /// Returns [`Error::Validation`] if the path is empty, absolute, carries a
    /// drive prefix, contains a `..` component, or reduces to no real component
    /// (e.g. `"."` alone).
    pub fn new(path: impl Into<String>) -> Result<Self> {
        let path = PathBuf::from(path.into());
        if path.as_os_str().is_empty() {
            return Err(Error::validation("item path must not be empty"));
        }
        let mut saw_normal = false;
        for component in path.components() {
            match component {
                Component::Normal(_) => saw_normal = true,
                Component::CurDir => {}
                Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                    return Err(Self::escape_error(&path));
                }
            }
        }
        if !saw_normal {
            return Err(Self::escape_error(&path));
        }
        Ok(Self(path))
    }

    /// Resolve this path under `root`. The only filesystem-facing operation the
    /// manifest module exports; safe because the invariant guarantees the join
    /// stays under `root`.
    pub fn join(&self, root: &Path) -> PathBuf {
        root.join(&self.0)
    }

    /// The confined path itself, relative to an unspecified root.
    pub fn as_path(&self) -> &Path {
        &self.0
    }

    fn escape_error(path: &Path) -> Error {
        Error::validation(format!(
            "path must be root-relative without parent-directory escape: {}",
            path.display()
        ))
    }
}

impl std::fmt::Display for ItemPath {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0.display())
    }
}

impl TryFrom<String> for ItemPath {
    type Error = Error;

    fn try_from(path: String) -> Result<Self> {
        Self::new(path)
    }
}

impl<'de> Deserialize<'de> for ItemPath {
    fn deserialize<D>(deserializer: D) -> std::result::Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        // Deserialize as a string then route through the validating gate, so a
        // hand-built manifest with an escaping path fails closed at decode.
        let raw = String::deserialize(deserializer)?;
        ItemPath::new(raw).map_err(serde::de::Error::custom)
    }
}

/// A raw dataset manifest as deserialized, before validation.
///
/// `#[serde(deny_unknown_fields)]`: an unexpected key is a parse error, which
/// is what let the CLI drop its mirrored strict schema. This type is plain
/// data with public fields and no invariants, and its only meaningful exit is
/// [`validate`](Self::validate).
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawDatasetManifest {
    /// Stable identifier for the dataset.
    pub dataset_id: String,
    /// Dataset version string.
    pub version: String,
    /// Source modality (parsed to a [`SourceKind`] on validation).
    pub source_type: SourceKind,
    /// Whether items carry aligned target audio (PRD §14.1).
    #[serde(default)]
    pub paired_audio: bool,
    /// Audio sample rate the items are recorded at, in hertz (validated
    /// nonzero on the way to [`Manifest`]).
    pub sample_rate: u32,
    /// The source items in the dataset.
    #[serde(default)]
    pub items: Vec<RawDatasetItem>,
}

/// One raw source item, optionally paired with target audio.
///
/// `paths` are validated into [`ItemPath`]s at deserialization (the serde gate
/// on [`ItemPath`]), so an escaping path fails before validation even runs;
/// `validate` then proves the cross-field invariants (unique ids, paired-audio
/// presence, positive durations).
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawDatasetItem {
    /// Item id, unique within the dataset.
    pub id: String,
    /// Confined path to the source data for this item.
    pub source_path: ItemPath,
    /// Confined path to the aligned target audio, when paired.
    #[serde(default)]
    pub audio_path: Option<ItemPath>,
    /// Clip duration in seconds, when known.
    #[serde(default)]
    pub duration_seconds: Option<f32>,
    /// Free-form provenance, alignment info, and labels. Stays untyped: the
    /// manifest boundary does not interpret it.
    #[serde(default)]
    pub metadata: Metadata,
}

impl RawDatasetManifest {
    /// Parse a manifest from JSON bytes.
    ///
    /// Proves only the *document shape*: the field set, their types, and the
    /// [`ItemPath`] confinement gate. Dataset invariants (a nonzero sample
    /// rate, non-empty and unique ids, paired items carrying audio, positive
    /// declared durations) are [`validate`](Self::validate)'s responsibility. A
    /// parse failure is an [`Error::Json`]; a semantic failure is an
    /// [`Error::Validation`].
    pub fn from_json_slice(bytes: &[u8]) -> Result<Self> {
        Ok(serde_json::from_slice(bytes)?)
    }

    /// Validate structural invariants and produce a [`Manifest`] (PRD FR-004).
    ///
    /// The only path from a raw document to the validated type. Checks: a
    /// nonzero [`SampleRate`], non-empty and unique item ids, an `audio_path`
    /// on every item when the dataset declares `paired_audio`, and strictly
    /// positive declared durations. Consumes `self`; a validated manifest
    /// supersedes the raw document. Returns [`Error::Validation`] describing
    /// the first problem found.
    pub fn validate(self) -> Result<Manifest> {
        let sample_rate = SampleRate::try_from(self.sample_rate)?;

        let mut seen = HashSet::with_capacity(self.items.len());
        let mut items = Vec::with_capacity(self.items.len());
        for item in self.items {
            if item.id.trim().is_empty() {
                return Err(Error::validation("dataset item has an empty id"));
            }
            if !seen.insert(item.id.clone()) {
                return Err(Error::validation(format!("duplicate item id: {}", item.id)));
            }
            if self.paired_audio && item.audio_path.is_none() {
                return Err(Error::validation(format!(
                    "item {} is missing an audio_path but the dataset is paired",
                    item.id
                )));
            }
            let duration = match item.duration_seconds {
                Some(d) if d <= 0.0 || !d.is_finite() => {
                    return Err(Error::validation(format!(
                        "item {} has non-positive duration {d}",
                        item.id
                    )));
                }
                other => other,
            };
            items.push(ManifestItem {
                id: item.id,
                source_path: item.source_path,
                audio_path: item.audio_path,
                duration_seconds: duration,
                metadata: item.metadata,
            });
        }

        Ok(Manifest {
            dataset_id: self.dataset_id,
            version: self.version,
            source_type: self.source_type,
            paired_audio: self.paired_audio,
            sample_rate,
            items,
        })
    }
}

/// A validated dataset manifest.
///
/// Obtainable only through [`RawDatasetManifest::validate`], so holding one is
/// proof its invariants hold: a nonzero [`SampleRate`], unique non-empty ids,
/// paired items carrying audio, and confined paths. Fields are private; the
/// accessors return the proven values. Item order is *ordered evidence*: the
/// manifest order is preserved so training, evaluation, and report rows join
/// without re-sorting.
#[derive(Clone, Debug, Serialize)]
pub struct Manifest {
    dataset_id: String,
    version: String,
    source_type: SourceKind,
    paired_audio: bool,
    sample_rate: SampleRate,
    items: Vec<ManifestItem>,
}

/// One validated source item.
///
/// Constructed only as part of [`RawDatasetManifest::validate`]; its paths are
/// [`ItemPath`]s (confined) and its declared duration, if present, is strictly
/// positive and finite.
#[derive(Clone, Debug, Serialize)]
pub struct ManifestItem {
    id: String,
    source_path: ItemPath,
    audio_path: Option<ItemPath>,
    duration_seconds: Option<f32>,
    metadata: Metadata,
}

impl Manifest {
    /// Stable identifier for the dataset.
    pub fn dataset_id(&self) -> &str {
        &self.dataset_id
    }

    /// Dataset version string.
    pub fn version(&self) -> &str {
        &self.version
    }

    /// The source modality, parsed once.
    pub fn source_type(&self) -> SourceKind {
        self.source_type
    }

    /// Whether items carry aligned target audio.
    pub fn paired_audio(&self) -> bool {
        self.paired_audio
    }

    /// The validated (nonzero) sample rate.
    pub fn sample_rate(&self) -> SampleRate {
        self.sample_rate
    }

    /// The items, in preserved manifest order (ordered evidence).
    pub fn items(&self) -> &[ManifestItem] {
        &self.items
    }
}

impl ManifestItem {
    /// Item id, unique within the dataset.
    pub fn id(&self) -> &str {
        &self.id
    }

    /// The confined source path.
    pub fn source_path(&self) -> &ItemPath {
        &self.source_path
    }

    /// The confined paired-audio path, if this item is paired.
    pub fn audio_path(&self) -> Option<&ItemPath> {
        self.audio_path.as_ref()
    }

    /// The declared clip duration in seconds (strictly positive), if known.
    pub fn duration_seconds(&self) -> Option<f32> {
        self.duration_seconds
    }

    /// Free-form provenance, alignment info, and labels.
    pub fn metadata(&self) -> &Metadata {
        &self.metadata
    }
}

#[cfg(test)]
mod tests;
