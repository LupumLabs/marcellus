use std::path::Path;

use helena::{Pcm, Result};

mod pcm;
mod symphonia_backend;
mod wav;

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
    read_audio_bytes_bounded(path, bytes, usize::MAX)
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
}
