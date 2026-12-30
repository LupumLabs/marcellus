use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

use helena::{Error, ExperimentSpec, Manifest, Pcm, Result, SampleRate};
use helena_train::dataset::{TargetWaveform, WaveformBatchConfig};
use serde::Serialize;

use crate::commands::shared::resolve_config_relative;
use crate::reports::AudioInputDigestReport;

mod direct;
mod loading;
mod paired_manifest;

use direct::direct_audio_inputs;
use paired_manifest::manifest_audio_inputs;

pub(super) struct VaeAudioInputSpec<'a> {
    pub config_path: &'a Path,
    pub manifest: Option<&'a Path>,
    pub root: Option<&'a Path>,
    pub audio: &'a [PathBuf],
    pub max_windows: Option<NonZeroUsize>,
    pub command: &'static str,
    pub paired_audio_purpose: &'static str,
}

pub(super) struct VaeAudioInputs {
    pub manifest: Manifest,
    pub waveforms: Vec<TargetWaveform>,
    pub digests: Vec<AudioInputDigest>,
}

#[derive(Clone, Debug, Serialize)]
pub(super) struct AudioInputDigest {
    path: String,
    sha256: String,
}

impl AudioInputDigest {
    pub(super) fn new(path: String, sha256: String) -> Self {
        Self { path, sha256 }
    }

    pub(super) fn path(&self) -> &str {
        &self.path
    }

    pub(super) fn sha256(&self) -> &str {
        &self.sha256
    }
}

pub(super) fn audio_input_digest_reports(
    digests: &[AudioInputDigest],
) -> Vec<AudioInputDigestReport> {
    digests
        .iter()
        .map(|digest| AudioInputDigestReport {
            path: digest.path().to_owned(),
            sha256: digest.sha256().to_owned(),
        })
        .collect()
}

pub(in crate::commands) fn read_authenticated_direct_audio(
    path: &Path,
    expected: &AudioInputDigest,
    target_rate: SampleRate,
) -> Result<Pcm> {
    let (pcm, actual) = loading::load_audio(path)?;
    if actual.path() != expected.path() || actual.sha256() != expected.sha256() {
        return Err(Error::validation(format!(
            "audio source changed while preparing a long-form diagnostic: {}",
            path.display()
        )));
    }
    helena_data::audio::resample(&pcm, target_rate)
}

pub(in crate::commands) struct DirectAudioSelection {
    pub(in crate::commands) digests: Vec<AudioInputDigestReport>,
    pub(in crate::commands) windows: usize,
}

pub(in crate::commands) fn select_direct_audio_digest_reports(
    paths: &[PathBuf],
    batch_config: &WaveformBatchConfig,
    max_windows: NonZeroUsize,
) -> Result<DirectAudioSelection> {
    let selected = loading::load_direct_audio(paths, batch_config, Some(max_windows))?;
    let available_windows = selected.iter().try_fold(0usize, |total, audio| {
        total
            .checked_add(batch_config.window_count(&audio.pcm)?)
            .ok_or_else(|| Error::validation("selected audio window count overflowed"))
    })?;
    let windows = available_windows.min(max_windows.get());
    let digests = selected
        .into_iter()
        .map(|audio| AudioInputDigestReport {
            path: audio.digest.path,
            sha256: audio.digest.sha256,
        })
        .collect();
    Ok(DirectAudioSelection { digests, windows })
}

pub(super) fn read_vae_audio_inputs(
    spec: VaeAudioInputSpec<'_>,
    experiment: &ExperimentSpec,
    batch_config: &WaveformBatchConfig,
) -> Result<VaeAudioInputs> {
    if !spec.audio.is_empty() {
        if spec.manifest.is_some() {
            return Err(Error::validation(format!(
                "--audio and --manifest are mutually exclusive for {}",
                spec.command
            )));
        }
        if spec.root.is_some() {
            return Err(Error::validation(format!(
                "--root only applies when {} loads a manifest",
                spec.command
            )));
        }
        return direct_audio_inputs(
            spec.command,
            experiment.sample_rate(),
            spec.audio,
            batch_config,
            spec.max_windows,
        );
    }

    let manifest_path = spec.manifest.map(PathBuf::from).unwrap_or_else(|| {
        resolve_config_relative(spec.config_path, Path::new(experiment.source_data().path()))
    });
    let root = spec.root.map(PathBuf::from).unwrap_or_else(|| {
        manifest_path
            .parent()
            .unwrap_or(Path::new("."))
            .to_path_buf()
    });
    manifest_audio_inputs(
        &manifest_path,
        &root,
        experiment,
        batch_config,
        spec.max_windows,
        spec.paired_audio_purpose,
    )
}
