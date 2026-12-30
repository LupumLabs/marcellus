use std::path::Path;

use helena::{AnyLatent, Conditioning, KindTag, Manifest};
use serde::Serialize;

#[derive(Debug, Serialize)]
pub(crate) struct ManifestReport {
    pub dataset_id: String,
    pub source_type: String,
    pub items: usize,
}

#[derive(Debug, Serialize)]
pub(crate) struct CodecReport {
    pub kind: String,
    pub sample_rate: u32,
    /// The codec's latent kind (`"Continuous"`), renamed from the old `latent_type`
    /// which conflated the config's declared string with the actual kind.
    pub latent_kind: String,
}

#[derive(Debug, Serialize)]
pub(crate) struct ConditioningReport {
    pub z_global: Option<Vec<usize>>,
    pub z_temporal: Option<Vec<usize>>,
    pub z_acoustic: Option<Vec<usize>>,
    pub z_event: Option<Vec<usize>>,
    pub z_noise: Option<Vec<usize>>,
    pub mask: Option<Vec<usize>>,
}

#[derive(Debug, Serialize)]
pub(crate) struct LatentFileReport {
    pub item_id: String,
    pub item_index: usize,
    pub window_index: usize,
    pub path: String,
    /// The latent's kind (`"Continuous"`), renamed from the old `latent_type`.
    pub latent_kind: String,
    pub shape: Option<Vec<usize>>,
}

impl ManifestReport {
    pub(crate) fn new(manifest: &Manifest) -> Self {
        Self {
            dataset_id: manifest.dataset_id().to_owned(),
            source_type: manifest.source_type().to_string(),
            items: manifest.items().len(),
        }
    }
}

impl ConditioningReport {
    pub(crate) fn new(conditioning: &Conditioning) -> Self {
        Self {
            z_global: conditioning.global().map(|g| g.tensor().shape().to_vec()),
            z_temporal: conditioning
                .temporal()
                .map(|t| t.features().shape().to_vec()),
            z_acoustic: conditioning.acoustic().map(|t| t.shape().to_vec()),
            z_event: conditioning.event().map(|t| t.shape().to_vec()),
            z_noise: conditioning.noise().map(|t| t.shape().to_vec()),
            mask: conditioning
                .temporal()
                .and_then(|t| t.mask())
                .map(|m| vec![m.len()]),
        }
    }
}

impl LatentFileReport {
    pub(crate) fn new(
        item_id: &str,
        item_index: usize,
        window_index: usize,
        path: &Path,
        latent: &AnyLatent,
    ) -> Self {
        let (latent_kind, shape) = match latent {
            AnyLatent::Continuous(latent) => (
                KindTag::Continuous,
                Some(vec![latent.repr().frames(), latent.repr().dim()]),
            ),
            AnyLatent::Tokens(latent) => (KindTag::Tokens, {
                let grid = latent.repr();
                let frames = grid.as_slice().first().map(Vec::len).unwrap_or(0);
                Some(vec![grid.codebooks(), frames])
            }),
        };
        Self {
            item_id: item_id.to_owned(),
            item_index,
            window_index,
            path: path.display().to_string(),
            latent_kind: format!("{latent_kind:?}"),
            shape,
        }
    }
}
