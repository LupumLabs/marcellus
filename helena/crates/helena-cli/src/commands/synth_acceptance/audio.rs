use std::fs;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

use helena::provenance::sha256_hex;
use helena::{ChannelLayout, Error, Pcm, Result, SampleRate};
use helena_infer::{OodKlWindowPolicy, ProbeAudioSpec, normalize_probe_audio, window_probe_audio};
use helena_model::VaeCheckpointMeta;

use crate::audio::read_audio_bytes;
use crate::commands::shared::{path_string, resolve_config_relative};
use crate::reports::AudioFileReport;

pub(super) struct LoadedAudio {
    pub(super) pcm: Vec<Pcm>,
    pub(super) reports: Vec<AudioFileReport>,
}

pub(super) struct LoadedInDomainAudio {
    pub(super) audio: LoadedAudio,
    pub(super) mean_frame_energy_rms: f32,
}

/// The checkpoint synth config fixes the OOD-KL sample rate, layout, and stride.
pub(super) fn vae_probe_audio_spec(meta: &VaeCheckpointMeta) -> Result<ProbeAudioSpec> {
    let sample_rate = SampleRate::try_from(meta.config.synth.sample_rate)
        .map_err(|_| Error::validation("VAE checkpoint declares a zero sample rate"))?;
    let layout = ChannelLayout::from_channels(meta.config.synth.channels)?;
    let encoder_stride = NonZeroUsize::new(meta.config.encoder.total_stride())
        .expect("validated VAE encoder has positive total stride");
    Ok(ProbeAudioSpec {
        sample_rate,
        layout,
        encoder_stride,
    })
}

pub(super) fn load_audio_set(
    config_path: &Path,
    paths: &[PathBuf],
    spec: ProbeAudioSpec,
    policy: OodKlWindowPolicy,
) -> Result<LoadedAudio> {
    load_audio_set_inner(config_path, paths, spec, policy, None)
}

pub(super) fn load_in_domain_audio_set(
    config_path: &Path,
    paths: &[PathBuf],
    spec: ProbeAudioSpec,
    policy: OodKlWindowPolicy,
) -> Result<LoadedInDomainAudio> {
    let mut frame_energy = FrameEnergyStats::default();
    let audio = load_audio_set_inner(config_path, paths, spec, policy, Some(&mut frame_energy))?;
    Ok(LoadedInDomainAudio {
        audio,
        mean_frame_energy_rms: frame_energy.mean()?,
    })
}

fn load_audio_set_inner(
    config_path: &Path,
    paths: &[PathBuf],
    spec: ProbeAudioSpec,
    policy: OodKlWindowPolicy,
    mut frame_energy: Option<&mut FrameEnergyStats>,
) -> Result<LoadedAudio> {
    if paths.is_empty() {
        return Err(Error::validation(
            "OOD-KL config needs at least one audio file in each set",
        ));
    }
    let mut pcm = Vec::with_capacity(paths.len());
    let mut reports = Vec::with_capacity(paths.len());
    for path in paths {
        let path = resolve_config_relative(config_path, path);
        let bytes = fs::read(&path)?;
        let sha256 = sha256_hex(&bytes);
        let decoded = read_audio_bytes(&path, bytes)?;
        // Rate/channel matching is proved inside `normalize_probe_audio`, so the
        // CLI only adds file-path context.
        let normalized = normalize_probe_audio(decoded, spec).map_err(|err| {
            Error::validation(format!("synth acceptance audio {}: {err}", path.display()))
        })?;
        if let Some(frame_energy) = frame_energy.as_mut() {
            frame_energy.push(&normalized.pcm, spec.encoder_stride)?;
        }
        let windowed = window_probe_audio(normalized, policy)?;
        reports.push(AudioFileReport {
            path: path_string(&path),
            sha256,
            sample_rate: spec.sample_rate.get(),
            channels: layout_channels(spec.layout),
            frames: windowed.original_frames,
            analysis_frames: windowed.analysis_frames,
            dropped_trailing_frames: windowed.dropped_trailing_frames,
            ood_kl_windows: windowed.windows.len(),
            sampled_frames: windowed.sampled_frames,
            unsampled_analysis_frames: windowed.unsampled_analysis_frames,
        });
        pcm.extend(windowed.windows);
    }
    Ok(LoadedAudio { pcm, reports })
}

fn layout_channels(layout: ChannelLayout) -> u16 {
    match layout {
        ChannelLayout::Mono => 1,
        ChannelLayout::Stereo => 2,
    }
}

#[derive(Default)]
struct FrameEnergyStats {
    sum: f64,
    count: usize,
}

impl FrameEnergyStats {
    fn push(&mut self, pcm: &Pcm, stride: NonZeroUsize) -> Result<()> {
        let channels = pcm.channels();
        let stride = stride.get();
        if !pcm.frames().is_multiple_of(stride) {
            return Err(Error::validation(
                "frame-energy calibration audio is not encoder-stride aligned",
            ));
        }
        for channel in 0..channels {
            for frame in 0..(pcm.frames() / stride) {
                let start = frame * stride;
                let mut sum_sq = 0.0f64;
                for offset in 0..stride {
                    let sample = pcm.samples()[(start + offset) * channels + channel] as f64;
                    sum_sq += sample * sample;
                }
                self.sum += (sum_sq / stride as f64).sqrt();
                self.count = self.count.checked_add(1).ok_or_else(|| {
                    Error::validation("frame-energy calibration count overflows usize")
                })?;
            }
        }
        Ok(())
    }

    fn mean(self) -> Result<f32> {
        if self.count == 0 {
            return Err(Error::validation(
                "frame-energy calibration needs at least one latent frame",
            ));
        }
        let mean = self.sum / self.count as f64;
        if !mean.is_finite() || mean > f32::MAX as f64 {
            return Err(Error::validation(
                "frame-energy calibration mean is not representable as f32",
            ));
        }
        Ok(mean as f32)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rate(hz: u32) -> SampleRate {
        SampleRate::try_from(hz).unwrap()
    }

    #[test]
    fn frame_energy_stats_average_latent_frame_rms() {
        let pcm = Pcm::new(rate(8), ChannelLayout::Mono, vec![0.0, 0.1, 0.2, 0.3]).unwrap();
        let mut stats = FrameEnergyStats::default();

        stats.push(&pcm, NonZeroUsize::new(2).unwrap()).unwrap();

        let expected = (((0.0f64 * 0.0 + 0.1 * 0.1) / 2.0).sqrt()
            + ((0.2f64 * 0.2 + 0.3 * 0.3) / 2.0).sqrt())
            / 2.0;
        assert!((f64::from(stats.mean().unwrap()) - expected).abs() < 1e-6);
    }
}
