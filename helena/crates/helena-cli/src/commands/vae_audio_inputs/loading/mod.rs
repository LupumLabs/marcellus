use std::fs;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

use helena::provenance::sha256_hex;
use helena::{ManifestItem, Pcm, Result};
use helena_train::dataset::WaveformBatchConfig;
use rayon::prelude::*;

use crate::audio::read_audio_bytes;
use crate::commands::shared::path_string;

use super::AudioInputDigest;

mod selection;

use selection::load_capped_audio;

#[derive(Debug)]
pub(super) struct DirectAudio {
    pub(super) index: usize,
    pub(super) pcm: Pcm,
    pub(super) digest: AudioInputDigest,
}

#[derive(Clone, Debug)]
pub(super) struct ManifestAudioCandidate {
    pub(super) item: ManifestItem,
    pub(super) path: PathBuf,
}

#[derive(Debug)]
pub(super) struct ManifestAudio {
    pub(super) item: ManifestItem,
    pub(super) pcm: Pcm,
    pub(super) digest: AudioInputDigest,
}

pub(super) fn load_direct_audio(
    paths: &[PathBuf],
    batch_config: &WaveformBatchConfig,
    max_windows: Option<NonZeroUsize>,
) -> Result<Vec<DirectAudio>> {
    if max_windows.is_none() {
        return paths
            .iter()
            .enumerate()
            .map(|(index, path)| {
                let (pcm, digest) = load_audio(path)?;
                Ok(DirectAudio { index, pcm, digest })
            })
            .collect();
    }

    load_capped_audio(paths.len(), max_windows, |start, end| {
        paths[start..end]
            .par_iter()
            .enumerate()
            .map(|(offset, path)| {
                let index = start + offset;
                let (pcm, digest) = load_audio(path)?;
                let windows = batch_config.window_count(&pcm)?;
                Ok((windows, DirectAudio { index, pcm, digest }))
            })
            .collect::<Vec<Result<_>>>()
            .into_iter()
            .collect()
    })
}

pub(super) fn load_manifest_audio(
    candidates: &[ManifestAudioCandidate],
    batch_config: &WaveformBatchConfig,
    max_windows: Option<NonZeroUsize>,
) -> Result<Vec<ManifestAudio>> {
    if max_windows.is_none() {
        return candidates
            .iter()
            .map(|candidate| {
                let (pcm, digest) = load_audio(&candidate.path)?;
                Ok(ManifestAudio {
                    item: candidate.item.clone(),
                    pcm,
                    digest,
                })
            })
            .collect();
    }

    load_capped_audio(candidates.len(), max_windows, |start, end| {
        candidates[start..end]
            .par_iter()
            .map(|candidate| {
                let (pcm, digest) = load_audio(&candidate.path)?;
                let windows = batch_config.window_count(&pcm)?;
                Ok((
                    windows,
                    ManifestAudio {
                        item: candidate.item.clone(),
                        pcm,
                        digest,
                    },
                ))
            })
            .collect::<Vec<Result<_>>>()
            .into_iter()
            .collect()
    })
}

pub(super) fn load_audio(path: &Path) -> Result<(Pcm, AudioInputDigest)> {
    let bytes = fs::read(path)?;
    let digest = AudioInputDigest::new(path_string(path), sha256_hex(&bytes));
    let pcm = read_audio_bytes(path, bytes)?;
    Ok((pcm, digest))
}
