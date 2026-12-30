//! WAV export (PRD FR-041).
//!
//! Writes a [`Pcm`] clip as 16-bit PCM via the `hound` crate. FLAC/MP3 (PRD
//! FR-042) depend on the runtime environment and are left to a later,
//! feature-gated backend.

use std::io::BufWriter;
use std::path::Path;

use helena::{Error, Pcm, Result};
use hound::{SampleFormat, WavSpec, WavWriter};

/// Write `pcm` to `path` as a broadly playable 16-bit PCM WAV file.
///
/// Written atomically via [`helena_io::write_atomic`]: staged in a sibling temp
/// file and renamed into place, so a crash never leaves a partial WAV. The
/// rename replaces the destination inode, so a symlink or hardlink at `path` is
/// replaced rather than written through. hound's header back-patching needs a
/// seekable sink, so the staging handle is wrapped in a [`BufWriter`].
///
/// [`Pcm`] samples are finite by construction, so the only per-sample transform
/// left is clamping to the 16-bit PCM range before quantization; the clip's
/// nonzero [`helena::SampleRate`] and mono/stereo [`helena::ChannelLayout`] map
/// straight onto the WAV header.
pub fn write_wav(pcm: &Pcm, path: impl AsRef<Path>) -> Result<()> {
    let channels = u16::try_from(pcm.channels()).map_err(|_| {
        Error::validation(format!(
            "WAV export channel count {} does not fit a WAV header",
            pcm.channels()
        ))
    })?;
    let spec = WavSpec {
        channels,
        sample_rate: pcm.rate().get(),
        bits_per_sample: 16,
        sample_format: SampleFormat::Int,
    };
    helena_io::write_atomic(path, |file| {
        let mut writer = WavWriter::new(BufWriter::new(file), spec).map_err(hound_io)?;
        for &sample in pcm.samples() {
            writer
                .write_sample(pcm16_sample(sample))
                .map_err(hound_io)?;
        }
        // Consumes the writer, flushing the BufWriter and patching the header.
        writer.finalize().map_err(hound_io)?;
        Ok(())
    })
    .map_err(io_err)
}

/// Quantize a finite `f32` sample to 16-bit PCM, clamping to `[-1.0, 1.0]`.
///
/// Non-finite samples are unrepresentable in a [`Pcm`] (its construction
/// invariant), so this only needs the range clamp; `i16::MIN` is used for the
/// negative rail so the quantization is symmetric about the two integer
/// extremes.
fn pcm16_sample(sample: f32) -> i16 {
    let sample = sample.clamp(-1.0, 1.0);
    if sample <= -1.0 {
        i16::MIN
    } else {
        (sample * f32::from(i16::MAX)).round() as i16
    }
}

/// Map a `hound` error into a [`std::io::Error`] for the atomic-write closure.
///
/// The staging closure's error channel is `std::io::Error`; a hound failure is
/// wrapped so it propagates through [`helena_io::write_atomic`] and back out as
/// an [`Error::Io`].
fn hound_io(err: hound::Error) -> std::io::Error {
    match err {
        hound::Error::IoError(io) => io,
        other => std::io::Error::other(other.to_string()),
    }
}

/// Lift a rim [`helena_io::IoError`] into the workspace [`Error`].
fn io_err(err: helena_io::IoError) -> Error {
    match err {
        helena_io::IoError::Io(e) => Error::Io(e),
        helena_io::IoError::Json(e) => Error::Json(e),
        other => Error::validation(other.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use helena::{ChannelLayout, SampleRate};

    fn rate(hz: u32) -> SampleRate {
        SampleRate::try_from(hz).unwrap()
    }

    #[test]
    fn writes_a_readable_wav() {
        let pcm = Pcm::new(
            rate(8_000),
            ChannelLayout::Mono,
            vec![0.0, 0.25, -0.25, 0.5, -2.0, 2.0],
        )
        .unwrap();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("out.wav");
        write_wav(&pcm, &path).unwrap();

        let mut reader = hound::WavReader::open(&path).unwrap();
        assert_eq!(reader.spec().channels, 1);
        assert_eq!(reader.spec().sample_rate, 8_000);
        assert_eq!(reader.spec().bits_per_sample, 16);
        assert_eq!(reader.spec().sample_format, SampleFormat::Int);
        assert_eq!(reader.len(), 6);
        let samples = reader
            .samples::<i16>()
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        // Out-of-range nominal amplitudes clamp to the 16-bit rails.
        assert_eq!(samples, [0, 8192, -8192, 16384, i16::MIN, i16::MAX]);

        // The staged temp file was renamed away, leaving only the destination
        // (the atomic-write contract, exercised through this writer).
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
    }

    #[test]
    fn writes_stereo_interleaved() {
        let pcm = Pcm::new(
            rate(16_000),
            ChannelLayout::Stereo,
            vec![0.0, 1.0, -1.0, 0.5],
        )
        .unwrap();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("stereo.wav");
        write_wav(&pcm, &path).unwrap();

        let reader = hound::WavReader::open(&path).unwrap();
        assert_eq!(reader.spec().channels, 2);
        assert_eq!(reader.len(), 4);
    }
}
