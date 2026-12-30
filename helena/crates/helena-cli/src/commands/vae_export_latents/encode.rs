use std::collections::{BTreeMap, HashMap};
use std::num::NonZeroUsize;
use std::path::Path;

use helena::{AudioEncoder, ChannelLayout, Error, Fingerprint, Pcm, Result, SampleRate};
use helena_infer::{VaeCodec, slice_pcm};
use helena_model::VaeCheckpointMeta;
use sha2::{Digest, Sha256};

use crate::audio::read_audio_bytes_bounded;
use crate::reports::VaeLatentExportAudioReport;

use super::input::{AudioRoot, FileIdentity};
use super::{EncodedSequence, ExportShape, InputPlan, PreparedExport};

const MAX_AUDIO_FILE_BYTES: u64 = 256 << 20;
const MAX_AUDIO_TOTAL_BYTES: u64 = 2 << 30;
const MAX_DECODED_AUDIO_SAMPLES_PER_RECORDING: usize = 128 << 20;
const MAX_DECODED_AUDIO_SAMPLES_PER_EXPORT: usize = 256 << 20;
const MAX_RESAMPLED_AUDIO_SAMPLES_PER_EXPORT: usize = 256 << 20;
const MAX_RESAMPLE_KERNEL_TAPS: usize = 4_096;
const MAX_RESAMPLE_WEIGHTED_SAMPLES_PER_RECORDING: usize = 256 << 20;
const MAX_RESAMPLE_WEIGHTED_SAMPLES_PER_EXPORT: usize = 1 << 30;

pub(super) fn encode_plan(
    plan: &InputPlan,
    shape: &ExportShape,
    audio_root: &AudioRoot,
    target_rate: SampleRate,
    checkpoint_meta: &VaeCheckpointMeta,
    codec: &VaeCodec,
) -> Result<PreparedExport> {
    let grouped = group_sequences(plan);
    let expected_layout = ChannelLayout::from_channels(checkpoint_meta.config.synth.channels)?;
    let mut work_budget = ExportAudioBudget::new();
    let mut total_audio_bytes = 0u64;
    let mut audio_fingerprints = HashMap::<Fingerprint, String>::new();
    let mut audio_file_identities = HashMap::<FileIdentity, String>::new();
    let mut normalized_recordings = HashMap::<Fingerprint, String>::new();
    let mut latent_contents = HashMap::<Fingerprint, String>::new();
    let mut encoded = std::iter::repeat_with(|| None)
        .take(plan.sequences().len())
        .collect::<Vec<_>>();
    let mut input_audio = Vec::with_capacity(grouped.len());

    for (logical_path, sequence_indices) in grouped {
        let input = audio_root.read_bounded(
            logical_path,
            MAX_AUDIO_FILE_BYTES,
            "VAE latent export audio",
        )?;
        total_audio_bytes = total_audio_bytes
            .checked_add(input.len_u64())
            .ok_or_else(|| Error::validation("VAE latent export audio byte total overflowed"))?;
        if total_audio_bytes > MAX_AUDIO_TOTAL_BYTES {
            return Err(Error::validation(format!(
                "VAE latent export audio inputs exceed the {MAX_AUDIO_TOTAL_BYTES} byte total limit"
            )));
        }
        let fingerprint = input.fingerprint();
        register_unique_audio(
            logical_path,
            fingerprint,
            input.file_identity(),
            &mut audio_fingerprints,
            &mut audio_file_identities,
        )?;
        let decoded = read_audio_bytes_bounded(
            Path::new(logical_path),
            input.into_bytes(),
            work_budget.decode_limit()?,
        )?;
        work_budget.record_decoded(decoded.samples().len())?;
        let source_sample_rate = decoded.rate().get();
        let source_channels = decoded.channels();
        let source_frames = decoded.frames();
        validate_decoded_size(decoded.samples().len(), logical_path, "decoded")?;
        let normalized_frames = helena_data::audio::resampled_frame_count(
            decoded.frames(),
            decoded.rate(),
            target_rate,
        )?;
        let normalized_samples = normalized_frames
            .checked_mul(decoded.channels())
            .ok_or_else(|| Error::validation("resampled audio size overflows usize"))?;
        validate_decoded_size(normalized_samples, logical_path, "resampled")?;
        let (normalized, resample_work) = helena_data::audio::resample_bounded_with_work(
            &decoded,
            target_rate,
            work_budget.resample_budget()?,
        )?;
        work_budget.record_resample(resample_work)?;
        if normalized.layout() != expected_layout {
            return Err(Error::validation(format!(
                "VAE latent export audio {logical_path:?} has {}, expected {expected_layout}",
                normalized.layout()
            )));
        }
        let normalized_fingerprint = normalized_audio_fingerprint(&normalized)?;
        register_normalized_recording(
            logical_path,
            normalized_fingerprint,
            &mut normalized_recordings,
        )?;

        for index in sequence_indices {
            let sequence = &plan.sequences()[index];
            let start = usize::try_from(sequence.start_frame()).map_err(|_| {
                Error::validation(format!(
                    "VAE latent export sequence {:?} start_frame overflows usize",
                    sequence.id()
                ))
            })?;
            let end = usize::try_from(sequence.end_frame()).map_err(|_| {
                Error::validation(format!(
                    "VAE latent export sequence {:?} end_frame overflows usize",
                    sequence.id()
                ))
            })?;
            if end > normalized.frames() {
                return Err(Error::validation(format!(
                    "VAE latent export sequence {:?} ends at frame {end}, but audio {logical_path:?} has {} frames after resampling",
                    sequence.id(),
                    normalized.frames()
                )));
            }
            let pcm = slice_pcm(&normalized, start, shape.audio_frames)?;
            let latent = codec.encode(&pcm)?;
            validate_latent(sequence.id(), &latent, shape)?;
            let content_fingerprint = latent_content_fingerprint(&latent)?;
            if let Some(first) = latent_contents.insert(content_fingerprint, sequence.id().into()) {
                return Err(Error::validation(format!(
                    "VAE latent export sequences {first:?} and {:?} have identical canonical latent content",
                    sequence.id()
                )));
            }
            encoded[index] = Some(latent);
        }

        input_audio.push(VaeLatentExportAudioReport {
            path: logical_path.to_owned(),
            fingerprint,
            normalized_fingerprint,
            source_sample_rate,
            source_channels,
            source_frames,
            normalized_frames: normalized.frames(),
        });
    }

    let sequences = plan
        .sequences()
        .iter()
        .cloned()
        .zip(encoded)
        .enumerate()
        .map(|(index, (plan, latent))| {
            let latent = latent.ok_or_else(|| {
                Error::validation(format!(
                    "VAE latent export plan sequence[{index}] was not encoded"
                ))
            })?;
            Ok(EncodedSequence { plan, latent })
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(PreparedExport {
        sequences,
        input_audio,
    })
}

fn register_normalized_recording(
    logical_path: &str,
    fingerprint: Fingerprint,
    recordings: &mut HashMap<Fingerprint, String>,
) -> Result<()> {
    if let Some(existing) = recordings.insert(fingerprint, logical_path.to_owned()) {
        return Err(Error::validation(format!(
            "VAE latent export audio paths {existing:?} and {logical_path:?} decode to identical normalized PCM"
        )));
    }
    Ok(())
}

fn normalized_audio_fingerprint(audio: &Pcm) -> Result<Fingerprint> {
    let frames = u64::try_from(audio.frames())
        .map_err(|_| Error::validation("normalized audio frame count does not fit its digest"))?;
    let channels = u64::try_from(audio.channels())
        .map_err(|_| Error::validation("normalized audio channel count does not fit its digest"))?;
    let mut hasher = Sha256::new();
    hasher.update(b"helena.normalized-pcm.v1\0");
    hasher.update(u64::from(audio.rate().get()).to_le_bytes());
    hasher.update(channels.to_le_bytes());
    hasher.update(frames.to_le_bytes());
    for &sample in audio.samples() {
        hasher.update(sample.to_le_bytes());
    }
    format!("sha256:{:x}", hasher.finalize()).parse()
}

fn register_unique_audio(
    logical_path: &str,
    fingerprint: Fingerprint,
    file_identity: Option<FileIdentity>,
    fingerprints: &mut HashMap<Fingerprint, String>,
    identities: &mut HashMap<FileIdentity, String>,
) -> Result<()> {
    if let Some(first) = fingerprints.insert(fingerprint, logical_path.to_owned()) {
        return Err(Error::validation(format!(
            "VAE latent export audio paths {first:?} and {logical_path:?} contain identical bytes"
        )));
    }
    if let Some(identity) = file_identity
        && let Some(first) = identities.insert(identity, logical_path.to_owned())
    {
        return Err(Error::validation(format!(
            "VAE latent export audio paths {first:?} and {logical_path:?} identify the same file"
        )));
    }
    Ok(())
}

fn group_sequences(plan: &InputPlan) -> BTreeMap<&str, Vec<usize>> {
    let mut grouped = BTreeMap::<&str, Vec<usize>>::new();
    for (index, sequence) in plan.sequences().iter().enumerate() {
        grouped
            .entry(sequence.audio_path())
            .or_default()
            .push(index);
    }
    grouped
}

fn validate_decoded_size(samples: usize, logical_path: &str, stage: &str) -> Result<()> {
    if samples > MAX_DECODED_AUDIO_SAMPLES_PER_RECORDING {
        return Err(Error::validation(format!(
            "VAE latent export {stage} audio {logical_path:?} contains {samples} samples; limit is {MAX_DECODED_AUDIO_SAMPLES_PER_RECORDING}"
        )));
    }
    Ok(())
}

#[derive(Debug)]
struct ExportAudioBudget {
    maximum_decoded_samples: usize,
    maximum_resampled_samples: usize,
    maximum_weighted_samples: usize,
    decoded_samples: usize,
    resampled_samples: usize,
    weighted_samples: usize,
}

impl ExportAudioBudget {
    const fn new() -> Self {
        Self::with_limits(
            MAX_DECODED_AUDIO_SAMPLES_PER_EXPORT,
            MAX_RESAMPLED_AUDIO_SAMPLES_PER_EXPORT,
            MAX_RESAMPLE_WEIGHTED_SAMPLES_PER_EXPORT,
        )
    }

    const fn with_limits(
        maximum_decoded_samples: usize,
        maximum_resampled_samples: usize,
        maximum_weighted_samples: usize,
    ) -> Self {
        Self {
            maximum_decoded_samples,
            maximum_resampled_samples,
            maximum_weighted_samples,
            decoded_samples: 0,
            resampled_samples: 0,
            weighted_samples: 0,
        }
    }

    fn decode_limit(&self) -> Result<usize> {
        let remaining = self
            .maximum_decoded_samples
            .checked_sub(self.decoded_samples)
            .expect("recorded decoded samples stay within the budget");
        if remaining == 0 {
            return Err(Error::validation(format!(
                "VAE latent export decoded audio reaches the {} sample total limit",
                self.maximum_decoded_samples
            )));
        }
        Ok(remaining.min(MAX_DECODED_AUDIO_SAMPLES_PER_RECORDING))
    }

    fn record_decoded(&mut self, samples: usize) -> Result<()> {
        self.decoded_samples = checked_total(
            self.decoded_samples,
            samples,
            self.maximum_decoded_samples,
            "decoded audio samples",
        )?;
        Ok(())
    }

    fn resample_budget(&self) -> Result<helena_data::audio::ResampleBudget> {
        let output_remaining = self
            .maximum_resampled_samples
            .checked_sub(self.resampled_samples)
            .expect("recorded resampled samples stay within the budget");
        if output_remaining == 0 {
            return Err(Error::validation(format!(
                "VAE latent export resampled audio reaches the {} sample total limit",
                self.maximum_resampled_samples
            )));
        }
        let work_remaining = self
            .maximum_weighted_samples
            .checked_sub(self.weighted_samples)
            .expect("recorded resampling work stays within the budget");
        let output_limit = output_remaining.min(MAX_DECODED_AUDIO_SAMPLES_PER_RECORDING);
        let work_limit = work_remaining.clamp(1, MAX_RESAMPLE_WEIGHTED_SAMPLES_PER_RECORDING);
        Ok(helena_data::audio::ResampleBudget::new(
            NonZeroUsize::new(output_limit).expect("remaining output limit is nonzero"),
            NonZeroUsize::new(MAX_RESAMPLE_KERNEL_TAPS).expect("kernel limit is nonzero"),
            NonZeroUsize::new(work_limit).expect("work limit is clamped to nonzero"),
        ))
    }

    fn record_resample(&mut self, work: helena_data::audio::ResampleWork) -> Result<()> {
        self.record_resample_counts(work.output_samples(), work.weighted_sample_bound())
    }

    fn record_resample_counts(
        &mut self,
        output_samples: usize,
        weighted_samples: usize,
    ) -> Result<()> {
        let next_resampled = checked_total(
            self.resampled_samples,
            output_samples,
            self.maximum_resampled_samples,
            "resampled audio samples",
        )?;
        let next_weighted = checked_total(
            self.weighted_samples,
            weighted_samples,
            self.maximum_weighted_samples,
            "resampling weighted samples",
        )?;
        self.resampled_samples = next_resampled;
        self.weighted_samples = next_weighted;
        Ok(())
    }
}

fn checked_total(total: usize, amount: usize, maximum: usize, label: &str) -> Result<usize> {
    let next = total
        .checked_add(amount)
        .ok_or_else(|| Error::validation(format!("VAE latent export {label} overflow usize")))?;
    if next > maximum {
        return Err(Error::validation(format!(
            "VAE latent export {label} total {next} exceeds the {maximum} limit"
        )));
    }
    Ok(next)
}

fn validate_latent(
    sequence_id: &str,
    latent: &helena::Latent<helena::Continuous>,
    shape: &ExportShape,
) -> Result<()> {
    if latent.time_base() != shape.time_base {
        return Err(Error::ClockMismatch {
            left: latent.time_base(),
            right: shape.time_base,
        });
    }
    if latent.repr().frames() != shape.latent_frames || latent.repr().dim() != shape.latent_dim {
        return Err(Error::validation(format!(
            "VAE latent export sequence {sequence_id:?} encoded as [{}, {}], expected [{}, {}]",
            latent.repr().frames(),
            latent.repr().dim(),
            shape.latent_frames,
            shape.latent_dim
        )));
    }
    Ok(())
}

fn latent_content_fingerprint(latent: &helena::Latent<helena::Continuous>) -> Result<Fingerprint> {
    let frames = u64::try_from(latent.repr().frames())
        .map_err(|_| Error::validation("latent frame count does not fit its content digest"))?;
    let dim = u64::try_from(latent.repr().dim())
        .map_err(|_| Error::validation("latent width does not fit its content digest"))?;
    let clock = latent.time_base();
    let mut hasher = Sha256::new();
    hasher.update(frames.to_le_bytes());
    hasher.update(dim.to_le_bytes());
    hasher.update(u64::from(clock.sample_rate().get()).to_le_bytes());
    hasher.update(u64::from(clock.stride().get()).to_le_bytes());
    for &value in latent.repr().values() {
        hasher.update(value.to_le_bytes());
    }
    format!("sha256:{:x}", hasher.finalize()).parse()
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;

    use helena::{Continuous, FrameSeq, Latent, TimeBase};

    use super::*;

    #[cfg(unix)]
    #[test]
    fn audio_root_rejects_symlink_aliases() {
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(directory.path().join("clip.wav"), b"audio").unwrap();
        std::os::unix::fs::symlink("clip.wav", directory.path().join("alias.wav")).unwrap();
        let root = AudioRoot::open(directory.path()).unwrap();

        assert!(
            root.read_bounded("alias.wav", MAX_AUDIO_FILE_BYTES, "audio")
                .is_err()
        );
    }

    #[test]
    fn audio_custody_rejects_byte_identical_paths() {
        let fingerprint: Fingerprint = helena::provenance::sha256_hex(b"same").parse().unwrap();
        let mut fingerprints = HashMap::new();
        let mut identities = HashMap::new();
        register_unique_audio(
            "first.wav",
            fingerprint,
            None,
            &mut fingerprints,
            &mut identities,
        )
        .unwrap();

        let error = register_unique_audio(
            "second.wav",
            fingerprint,
            None,
            &mut fingerprints,
            &mut identities,
        )
        .unwrap_err();

        assert!(error.to_string().contains("contain identical bytes"));
    }

    #[test]
    fn normalized_audio_custody_rejects_lossless_rewraps() {
        let pcm = Pcm::new(
            SampleRate::try_from(48_000).unwrap(),
            ChannelLayout::Mono,
            vec![0.25, -0.5],
        )
        .unwrap();
        let fingerprint = normalized_audio_fingerprint(&pcm).unwrap();
        let mut recordings = HashMap::new();
        register_normalized_recording("training.wav", fingerprint, &mut recordings).unwrap();

        let error =
            register_normalized_recording("held.flac", fingerprint, &mut recordings).unwrap_err();

        assert!(error.to_string().contains("identical normalized PCM"));
    }

    #[test]
    fn latent_content_fingerprint_matches_profile_byte_order() {
        let latent = Latent::<Continuous>::new(
            FrameSeq::new(2, 2, vec![0.25, -0.5, 1.0, 2.0]).unwrap(),
            TimeBase::new(
                SampleRate::try_from(48_000).unwrap(),
                NonZeroU32::new(32).unwrap(),
            ),
        );
        let fingerprint = latent_content_fingerprint(&latent).unwrap();
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&2u64.to_le_bytes());
        bytes.extend_from_slice(&2u64.to_le_bytes());
        bytes.extend_from_slice(&48_000u64.to_le_bytes());
        bytes.extend_from_slice(&32u64.to_le_bytes());
        for value in [0.25_f32, -0.5, 1.0, 2.0] {
            bytes.extend_from_slice(&value.to_le_bytes());
        }

        assert_eq!(
            fingerprint.to_string(),
            helena::provenance::sha256_hex(&bytes)
        );
    }

    #[test]
    fn aggregate_audio_budget_rejects_cumulative_work() {
        let mut budget = ExportAudioBudget::with_limits(10, 20, 30);
        budget.record_decoded(6).unwrap();
        assert_eq!(budget.decode_limit().unwrap(), 4);
        assert!(budget.record_decoded(5).is_err());

        budget.record_resample_counts(12, 20).unwrap();
        assert!(budget.record_resample_counts(9, 1).is_err());
        assert!(budget.record_resample_counts(1, 11).is_err());
        assert_eq!(budget.resampled_samples, 12);
        assert_eq!(budget.weighted_samples, 20);
    }
}
