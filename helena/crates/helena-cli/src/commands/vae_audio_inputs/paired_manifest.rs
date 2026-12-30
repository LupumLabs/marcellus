use std::num::NonZeroUsize;
use std::path::Path;

use helena::manifest::{RawDatasetItem, RawDatasetManifest};
use helena::{Error, ExperimentSpec, ManifestItem, Result};
use helena_data::manifest::load_manifest;
use helena_train::dataset::{TargetWaveform, WaveformBatchConfig};

use super::VaeAudioInputs;
use super::loading::{ManifestAudio, ManifestAudioCandidate, load_manifest_audio};

pub(super) fn manifest_audio_inputs(
    manifest_path: &Path,
    root: &Path,
    experiment: &ExperimentSpec,
    batch_config: &WaveformBatchConfig,
    max_windows: Option<NonZeroUsize>,
    paired_audio_purpose: &str,
) -> Result<VaeAudioInputs> {
    let manifest = load_manifest(manifest_path)?.validate()?;
    if manifest.source_type() != experiment.source_data().kind() {
        return Err(Error::validation(format!(
            "manifest source_type {} does not match config source_data.type {}",
            manifest.source_type(),
            experiment.source_data().kind()
        )));
    }
    if manifest.sample_rate() != experiment.sample_rate() {
        return Err(Error::validation(format!(
            "manifest sample_rate {} does not match VAE sample_rate {}",
            manifest.sample_rate().get(),
            experiment.sample_rate().get()
        )));
    }
    if !manifest.paired_audio() {
        return Err(Error::validation(format!(
            "VAE waveform {paired_audio_purpose} requires a paired-audio manifest"
        )));
    }

    let mut candidates = Vec::with_capacity(manifest.items().len());
    for item in manifest.items() {
        let path = item.audio_path().map(|p| p.join(root)).ok_or_else(|| {
            Error::validation(format!("manifest item {} is missing audio_path", item.id()))
        })?;
        candidates.push(ManifestAudioCandidate {
            item: item.clone(),
            path,
        });
    }

    let mut digests = Vec::with_capacity(candidates.len());
    let mut selected_raw = Vec::with_capacity(candidates.len());
    let mut pending = Vec::with_capacity(candidates.len());
    let loaded = load_manifest_audio(&candidates, batch_config, max_windows)?;
    for loaded in loaded {
        let ManifestAudio { item, pcm, digest } = loaded;
        digests.push(digest);
        let selected_index = selected_raw.len();
        selected_raw.push(raw_item_from(&item));
        pending.push((selected_index, pcm));
    }

    let selected = RawDatasetManifest {
        dataset_id: manifest.dataset_id().to_owned(),
        version: manifest.version().to_owned(),
        source_type: manifest.source_type(),
        paired_audio: manifest.paired_audio(),
        sample_rate: manifest.sample_rate().get(),
        items: selected_raw,
    }
    .validate()?;
    let waveforms = pending
        .into_iter()
        .map(|(index, pcm)| TargetWaveform::new(index, pcm))
        .collect();

    Ok(VaeAudioInputs {
        manifest: selected,
        waveforms,
        digests,
    })
}

fn raw_item_from(item: &ManifestItem) -> RawDatasetItem {
    RawDatasetItem {
        id: item.id().to_owned(),
        source_path: item.source_path().clone(),
        audio_path: item.audio_path().cloned(),
        duration_seconds: item.duration_seconds(),
        metadata: item.metadata().clone(),
    }
}
