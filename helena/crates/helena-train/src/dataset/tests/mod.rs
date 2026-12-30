use std::num::{NonZeroU32, NonZeroUsize};

use helena::manifest::RawDatasetItem;
use helena::{
    ChannelLayout, Conditioning, Continuous, FrameSeq, GlobalLatent, ItemPath, Latent, Manifest,
    Pcm, RawDatasetManifest, SampleRate, SourceKind, Tensor, TimeBase,
};

use super::{
    TargetWaveform, TargetWindow, WaveformBatchConfig, WaveformBatchSelection, WaveformFrameRange,
    WaveformFrameRegions, assemble_batches, assemble_waveform_batches,
    assemble_waveform_batches_in_regions, assemble_waveform_batches_selected,
};

fn sr(hz: u32) -> SampleRate {
    SampleRate::try_from(hz).unwrap()
}

fn time_base() -> TimeBase {
    TimeBase::new(sr(48_000), NonZeroU32::new(480).unwrap())
}

/// `z_global` with `num_items` rows of width `cond_dim`, row `i` filled with `i`.
fn batched_conditioning(num_items: usize, cond_dim: usize) -> Conditioning {
    let data: Vec<f32> = (0..num_items)
        .flat_map(|i| std::iter::repeat_n(i as f32, cond_dim))
        .collect();
    let global = GlobalLatent::new(Tensor::new([num_items, cond_dim], data).unwrap()).unwrap();
    Conditioning::new().with_global(global)
}

fn target(
    item_index: usize,
    window_index: usize,
    frames: usize,
    latent_dim: usize,
) -> TargetWindow {
    let data = vec![1.0; frames * latent_dim];
    let latent = Latent::<Continuous>::new(
        FrameSeq::new(frames, latent_dim, data).unwrap(),
        time_base(),
    );
    TargetWindow::new(item_index, window_index, latent)
}

fn paired_manifest(sample_rate: u32) -> Manifest {
    let item = |id: &str, audio: &str| RawDatasetItem {
        id: id.into(),
        source_path: ItemPath::new(format!("source/{id}.json")).unwrap(),
        audio_path: Some(ItemPath::new(audio).unwrap()),
        duration_seconds: None,
        metadata: Default::default(),
    };
    RawDatasetManifest {
        dataset_id: "d".into(),
        version: "1.0.0".into(),
        source_type: SourceKind::Tabular,
        paired_audio: true,
        sample_rate,
        items: vec![item("a", "audio/a.wav"), item("b", "audio/b.wav")],
    }
    .validate()
    .unwrap()
}

fn pcm(samples: &[f32]) -> Pcm {
    Pcm::new(sr(8), ChannelLayout::Mono, samples.to_vec()).unwrap()
}

fn stereo_pcm(samples: &[f32]) -> Pcm {
    Pcm::new(sr(8), ChannelLayout::Stereo, samples.to_vec()).unwrap()
}

fn waveform_config() -> WaveformBatchConfig {
    WaveformBatchConfig::new(
        sr(8),
        0.5,
        0.0,
        NonZeroUsize::new(2).unwrap(),
        NonZeroUsize::new(4).unwrap(),
    )
    .unwrap()
}

mod pairing;
mod waveform;
