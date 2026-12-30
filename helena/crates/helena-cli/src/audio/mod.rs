use std::path::Path;

use helena::{Pcm, Result};

mod pcm;
mod symphonia_backend;
mod wav;

/// Default upper bound on decoded samples for unbounded CLI audio readers (64M samples,
/// 256 MiB of `f32` PCM), preventing forged multi-gigabyte headers from exhausting memory.
pub(super) const DEFAULT_MAX_AUDIO_SAMPLES: usize = 64 * 1024 * 1024;

/// Read an audio file into a finite [`Pcm`] clip at its native sample rate.
pub(crate) fn read_audio(path: impl AsRef<Path>) -> Result<Pcm> {
    let path = path.as_ref();
    if is_wav(path) {
        wav::read_path(path)
    } else {
        symphonia_backend::decode_path(path)
    }
}

/// Decode an immutable byte buffer, using `path` only for format hints and errors.
pub(crate) fn read_audio_bytes(path: impl AsRef<Path>, bytes: Vec<u8>) -> Result<Pcm> {
    read_audio_bytes_bounded(path, bytes, DEFAULT_MAX_AUDIO_SAMPLES)
}

/// Decode immutable bytes while refusing more than `maximum_samples` outputs.
pub(crate) fn read_audio_bytes_bounded(
    path: impl AsRef<Path>,
    bytes: Vec<u8>,
    maximum_samples: usize,
) -> Result<Pcm> {
    let path = path.as_ref();
    if is_wav(path) {
        wav::read_bytes_bounded(path, bytes, maximum_samples)
    } else {
        symphonia_backend::decode_bytes_bounded(path, bytes, maximum_samples)
    }
}

fn is_wav(path: &Path) -> bool {
    matches!(audio_extension(path).as_deref(), Some("wav" | "wave"))
}

fn audio_extension(path: &Path) -> Option<String> {
    path.extension()
        .and_then(|ext| ext.to_str())
        .map(str::to_ascii_lowercase)
}

#[cfg(test)]
mod tests {
    use super::*;
    use hound::{SampleFormat, WavSpec, WavWriter};

    fn write_f32_wav(path: &Path, sample_rate: u32, channels: u16, samples: &[f32]) {
        let spec = WavSpec {
            channels,
            sample_rate,
            bits_per_sample: 32,
            sample_format: SampleFormat::Float,
        };
        let mut writer = WavWriter::create(path, spec).unwrap();
        for &sample in samples {
            writer.write_sample(sample).unwrap();
        }
        writer.finalize().unwrap();
    }

    #[test]
    fn read_audio_routes_wav_through_hound() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("clip.wav");
        let samples = [0.0_f32, 0.25, -0.5, 0.75];
        write_f32_wav(&path, 16_000, 2, &samples);

        let pcm = read_audio(&path).unwrap();
        assert_eq!(pcm.rate().get(), 16_000);
        assert_eq!(pcm.channels(), 2);
        assert_eq!(pcm.samples(), samples.as_slice());
    }

    #[test]
    fn read_audio_accepts_helena_pcm16_wav_exports() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("clip.wav");
        let samples = [0.0_f32, 0.5, -0.5, 1.0, -1.0];
        let pcm = Pcm::new(
            helena::SampleRate::try_from(8_000).unwrap(),
            helena::ChannelLayout::Mono,
            samples.to_vec(),
        )
        .unwrap();
        helena_infer::write_wav(&pcm, &path).unwrap();

        let decoded = read_audio(&path).unwrap();
        assert_eq!(decoded.rate().get(), 8_000);
        assert_eq!(decoded.channels(), 1);
        assert_eq!(decoded.samples().len(), samples.len());
        for (&decoded, expected) in decoded.samples().iter().zip(samples) {
            assert!((decoded - expected).abs() < 2e-5, "{decoded} vs {expected}");
        }
    }

    #[test]
    fn symphonia_decodes_pcm_wav() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("clip.wav");
        let samples = [0.1_f32, -0.2, 0.3, -0.4, 0.5, -0.6];
        write_f32_wav(&path, 22_050, 1, &samples);

        let pcm = symphonia_backend::decode_path(&path).unwrap();
        assert_eq!(pcm.rate().get(), 22_050);
        assert_eq!(pcm.channels(), 1);
        assert_eq!(pcm.samples().len(), samples.len());
        for (&decoded, expected) in pcm.samples().iter().zip(samples) {
            assert!((decoded - expected).abs() < 1e-6, "{decoded} vs {expected}");
        }
    }

    #[test]
    fn read_audio_rejects_undecodable_input() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("clip.bin");
        std::fs::write(&path, b"not audio at all").unwrap();
        assert!(read_audio(&path).is_err());
    }

    #[test]
    fn bounded_byte_decode_rejects_declared_samples_before_allocation() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("clip.wav");
        write_f32_wav(&path, 16_000, 1, &[0.0; 32]);
        let bytes = std::fs::read(&path).unwrap();

        let error = read_audio_bytes_bounded(&path, bytes, 16).unwrap_err();

        assert!(error.to_string().contains("sample limit"));
    }

    fn forged_pcm16_wav_header(declared_data_bytes: u32) -> Vec<u8> {
        let mut buf = Vec::with_capacity(44);
        buf.extend_from_slice(b"RIFF");
        buf.extend_from_slice(&declared_data_bytes.saturating_add(36).to_le_bytes());
        buf.extend_from_slice(b"WAVE");
        buf.extend_from_slice(b"fmt ");
        buf.extend_from_slice(&16u32.to_le_bytes());
        buf.extend_from_slice(&1u16.to_le_bytes()); // PCM
        buf.extend_from_slice(&1u16.to_le_bytes()); // mono
        buf.extend_from_slice(&16_000u32.to_le_bytes()); // sample rate
        buf.extend_from_slice(&32_000u32.to_le_bytes()); // byte rate
        buf.extend_from_slice(&2u16.to_le_bytes()); // block align
        buf.extend_from_slice(&16u16.to_le_bytes()); // bits per sample
        buf.extend_from_slice(b"data");
        buf.extend_from_slice(&declared_data_bytes.to_le_bytes());
        buf
    }

    #[test]
    fn forged_wav_header_does_not_oom_on_path_or_bounded_read() {
        let dir = tempfile::tempdir().unwrap();

        // 44-byte WAV claiming 0xFFFF_FFFE data bytes (~2.15B samples / 8 GiB Vec<f32>).
        let huge_path = dir.path().join("huge_header.wav");
        let huge_bytes = forged_pcm16_wav_header(0xFFFF_FFFE);
        std::fs::write(&huge_path, &huge_bytes).unwrap();
        let err = read_audio(&huge_path).unwrap_err();
        assert!(err.to_string().contains("sample limit"), "{err}");
        let err_bytes = read_audio_bytes(&huge_path, huge_bytes).unwrap_err();
        assert!(
            err_bytes.to_string().contains("sample limit"),
            "{err_bytes}"
        );

        // 44-byte truncated WAV claiming a large budget-admitted sample count must not
        // pre-allocate the declared length before hitting EOF.
        let trunc_bytes = forged_pcm16_wav_header(100_000_000);
        let trunc_err = read_audio_bytes_bounded(&huge_path, trunc_bytes, 60_000_000).unwrap_err();
        assert!(
            matches!(
                trunc_err,
                helena::Error::Io(_) | helena::Error::Unsupported(_)
            ),
            "expected EOF/decode error on truncated forged WAV, got {trunc_err:?}"
        );
    }
}
