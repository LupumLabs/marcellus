//! Encoded-latent caching (PRD FR-013, NFR-003).
//!
//! Encoding target audio into codec latents is expensive, so the pipeline
//! caches results and reuses them across runs. This module defines the
//! [`LatentCache`] trait over [`AnyLatent`] values (the
//! dynamic serialization-edge representation a cache stores), an in-memory
//! implementation, and the typed [`SidecarKey`] that names one encoded window.
//! A filesystem-backed cache implementing the same trait remains future work.

use std::collections::HashMap;
use std::fmt;
use std::str::FromStr;

use helena::{AnyLatent, Error};

/// A typed cache/sidecar key: one encoded window of one dataset item.
///
/// Replaces the stringly keys the cache used to take. The two indices are the
/// item's position in the manifest (ordered evidence) and the window's position
/// within that item's segmentation, so a key is unambiguous and totally ordered.
///
/// # Display / `FromStr` round-trip
///
/// The canonical string form is `item{i}_win{j}` (e.g. `item0_win3`), and
/// [`FromStr`] parses exactly that back. This is the sidecar naming convention
/// Wave 4's CLI is to adopt; it *supersedes* the pre-refoundation
/// `helena-cli` filename stem `{item_index:06}_{window_index:04}` (zero-padded,
/// no `item`/`win` labels), a sanctioned pre-publish break named here so the two
/// halves land on one scheme.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SidecarKey {
    /// The item's position in the manifest (0-based).
    pub item_index: usize,
    /// The window's position within the item's segmentation (0-based).
    pub window_index: usize,
}

impl SidecarKey {
    /// A key for window `window_index` of item `item_index`.
    pub fn new(item_index: usize, window_index: usize) -> Self {
        Self {
            item_index,
            window_index,
        }
    }
}

impl fmt::Display for SidecarKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "item{}_win{}", self.item_index, self.window_index)
    }
}

impl FromStr for SidecarKey {
    type Err = Error;

    fn from_str(s: &str) -> Result<Self, Error> {
        let parse = || {
            let rest = s.strip_prefix("item")?;
            let (item, window) = rest.split_once("_win")?;
            Some(Self {
                item_index: item.parse().ok()?,
                window_index: window.parse().ok()?,
            })
        };
        parse().ok_or_else(|| {
            Error::validation(format!(
                "sidecar key must look like `item{{i}}_win{{j}}`, got {s:?}"
            ))
        })
    }
}

/// A keyed store of encoded audio latents.
///
/// Keys are [`SidecarKey`]s — one per encoded item/window — so a cache hit is
/// tied to a concrete manifest position rather than an opaque hash string.
pub trait LatentCache {
    /// Fetch a cached latent, if present.
    fn get(&self, key: SidecarKey) -> Option<AnyLatent>;

    /// Insert or replace a cached latent.
    fn put(&mut self, key: SidecarKey, latent: AnyLatent);

    /// Whether a key is present.
    fn contains(&self, key: SidecarKey) -> bool {
        self.get(key).is_some()
    }
}

/// A simple in-process [`LatentCache`] backed by a [`HashMap`].
#[derive(Clone, Debug, Default)]
pub struct MemoryCache {
    entries: HashMap<SidecarKey, AnyLatent>,
}

impl MemoryCache {
    /// An empty cache.
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of cached entries.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the cache is empty.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

impl LatentCache for MemoryCache {
    fn get(&self, key: SidecarKey) -> Option<AnyLatent> {
        self.entries.get(&key).cloned()
    }

    fn put(&mut self, key: SidecarKey, latent: AnyLatent) {
        self.entries.insert(key, latent);
    }

    fn contains(&self, key: SidecarKey) -> bool {
        self.entries.contains_key(&key)
    }
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;

    use helena::{Continuous, FrameSeq, Latent, SampleRate, TimeBase};

    use super::*;

    fn continuous_latent() -> AnyLatent {
        let tb = TimeBase::new(
            SampleRate::try_from(16_000).unwrap(),
            NonZeroU32::new(4).unwrap(),
        );
        Latent::<Continuous>::new(FrameSeq::new(2, 1, vec![0.5, -0.5]).unwrap(), tb).into()
    }

    #[test]
    fn round_trips_a_latent() {
        let mut cache = MemoryCache::new();
        let key = SidecarKey::new(0, 3);
        assert!(!cache.contains(key));
        cache.put(key, continuous_latent());
        assert!(cache.contains(key));
        assert_eq!(cache.get(key), Some(continuous_latent()));
        assert_eq!(cache.len(), 1);
    }

    #[test]
    fn sidecar_key_display_and_parse_round_trip() {
        let key = SidecarKey::new(12, 4);
        assert_eq!(key.to_string(), "item12_win4");
        assert_eq!("item12_win4".parse::<SidecarKey>().unwrap(), key);
        // Malformed keys fail closed.
        assert!("12_4".parse::<SidecarKey>().is_err());
        assert!("itemX_win0".parse::<SidecarKey>().is_err());
        assert!("item0".parse::<SidecarKey>().is_err());
    }
}
