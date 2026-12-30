use std::num::NonZeroUsize;
use std::path::PathBuf;

use helena::manifest::{RawDatasetItem, RawDatasetManifest};
use helena::{Error, ItemPath, Result, SampleRate, SourceKind};
use helena_train::dataset::{TargetWaveform, WaveformBatchConfig};

use super::VaeAudioInputs;
use super::loading::{DirectAudio, load_direct_audio};

pub(super) fn direct_audio_inputs(
    command: &str,
    sample_rate: SampleRate,
    paths: &[PathBuf],
    batch_config: &WaveformBatchConfig,
    max_windows: Option<NonZeroUsize>,
) -> Result<VaeAudioInputs> {
    if paths.is_empty() {
        return Err(Error::validation(format!(
            "{command} needs at least one --audio file or a paired-audio manifest"
        )));
    }

    let mut digests = Vec::with_capacity(paths.len());
    let mut raw_items = Vec::with_capacity(paths.len());
    let mut pending = Vec::with_capacity(paths.len());
    let loaded = load_direct_audio(paths, batch_config, max_windows)?;
    for loaded in loaded {
        let DirectAudio { index, pcm, digest } = loaded;
        digests.push(digest);
        let selected_index = raw_items.len();
        let source_path = format!("direct-audio/audio_{index:06}.wav");
        let duration = pcm.duration_seconds() as f32;
        raw_items.push(RawDatasetItem {
            id: format!("audio_{index:06}"),
            source_path: ItemPath::new(source_path.clone())?,
            audio_path: Some(ItemPath::new(source_path)?),
            duration_seconds: (duration > 0.0).then_some(duration),
            metadata: Default::default(),
        });
        pending.push((selected_index, pcm));
    }

    let manifest = RawDatasetManifest {
        dataset_id: "direct-audio".to_owned(),
        version: "0".to_owned(),
        source_type: SourceKind::Tabular,
        paired_audio: true,
        sample_rate: sample_rate.get(),
        items: raw_items,
    }
    .validate()?;
    let waveforms = pending
        .into_iter()
        .map(|(index, pcm)| TargetWaveform::new(index, pcm))
        .collect();

    Ok(VaeAudioInputs {
        manifest,
        waveforms,
        digests,
    })
}
