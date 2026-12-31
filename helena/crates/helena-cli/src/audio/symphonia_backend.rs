use std::fs::File;
use std::io::Cursor;
use std::path::Path;

use helena::{Error, Pcm, Result};
use symphonia::core::audio::SampleBuffer;
use symphonia::core::codecs::{CODEC_TYPE_NULL, CODEC_TYPE_OPUS, DecoderOptions};
use symphonia::core::errors::Error as SymphoniaError;
use symphonia::core::formats::FormatOptions;
use symphonia::core::io::MediaSourceStream;
use symphonia::core::meta::MetadataOptions;
use symphonia::core::probe::Hint;

use super::DEFAULT_MAX_AUDIO_SAMPLES;
use super::pcm::pcm_from_parts;

pub(super) fn decode_path(path: &Path) -> Result<Pcm> {
    let file = File::open(path).map_err(Error::Io)?;
    let stream = MediaSourceStream::new(Box::new(file), Default::default());
    decode_stream(path, stream, DEFAULT_MAX_AUDIO_SAMPLES)
}

pub(super) fn decode_bytes_bounded(
    path: &Path,
    bytes: Vec<u8>,
    maximum_samples: usize,
) -> Result<Pcm> {
    let stream = MediaSourceStream::new(Box::new(Cursor::new(bytes)), Default::default());
    decode_stream(path, stream, maximum_samples)
}

fn decode_stream(path: &Path, stream: MediaSourceStream, maximum_samples: usize) -> Result<Pcm> {
    let mut hint = Hint::new();
    if let Some(extension) = path.extension().and_then(|ext| ext.to_str()) {
        hint.with_extension(extension);
    }

    let probed = symphonia::default::get_probe()
        .format(
            &hint,
            stream,
            &FormatOptions::default(),
            &MetadataOptions::default(),
        )
        .map_err(|err| map_symphonia(err, path))?;
    let mut format = probed.format;

    let (track_id, codec_params) = {
        let track = format
            .tracks()
            .iter()
            .find(|track| track.codec_params.codec != CODEC_TYPE_NULL)
            .ok_or_else(|| {
                Error::Unsupported(format!("no decodable audio track in {}", path.display()))
            })?;
        if track.codec_params.codec == CODEC_TYPE_OPUS {
            return Err(opus_unsupported(path));
        }
        (track.id, track.codec_params.clone())
    };

    let sample_rate = codec_params
        .sample_rate
        .ok_or_else(|| Error::Unsupported(format!("missing sample rate in {}", path.display())))?;
    let channels = codec_params
        .channels
        .ok_or_else(|| Error::Unsupported(format!("missing channel layout in {}", path.display())))?
        .count();
    let channels = u16::try_from(channels)
        .map_err(|_| Error::Unsupported(format!("too many channels in {}", path.display())))?;
    if let Some(frames) = codec_params.n_frames {
        let samples = usize::try_from(frames)
            .ok()
            .and_then(|frames| frames.checked_mul(usize::from(channels)))
            .ok_or_else(|| Error::validation("declared audio sample count overflows usize"))?;
        require_sample_budget(path, samples, maximum_samples)?;
    }

    let mut decoder = symphonia::default::get_codecs()
        .make(&codec_params, &DecoderOptions::default())
        .map_err(|err| map_symphonia(err, path))?;

    let mut samples: Vec<f32> = Vec::new();
    loop {
        let packet = match format.next_packet() {
            Ok(packet) => packet,
            Err(SymphoniaError::IoError(err))
                if err.kind() == std::io::ErrorKind::UnexpectedEof =>
            {
                break;
            }
            Err(err) => return Err(map_symphonia(err, path)),
        };
        if packet.track_id() != track_id {
            continue;
        }
        match decoder.decode(&packet) {
            Ok(decoded) => {
                let decoded_samples = decoded
                    .capacity()
                    .checked_mul(decoded.spec().channels.count())
                    .ok_or_else(|| {
                        Error::validation("decoded audio sample count overflows usize")
                    })?;
                let next_samples = samples.len().checked_add(decoded_samples).ok_or_else(|| {
                    Error::validation("decoded audio sample total overflows usize")
                })?;
                require_sample_budget(path, next_samples, maximum_samples)?;
                let mut buffer =
                    SampleBuffer::<f32>::new(decoded.capacity() as u64, *decoded.spec());
                buffer.copy_interleaved_ref(decoded);
                for &sample in buffer.samples() {
                    if !sample.is_finite() {
                        return Err(Error::validation(format!(
                            "non-finite sample decoded from {}",
                            path.display()
                        )));
                    }
                }
                samples.extend_from_slice(buffer.samples());
            }
            Err(SymphoniaError::DecodeError(_)) => continue,
            Err(SymphoniaError::IoError(err))
                if err.kind() == std::io::ErrorKind::UnexpectedEof =>
            {
                break;
            }
            Err(err) => return Err(map_symphonia(err, path)),
        }
    }

    pcm_from_parts(path, sample_rate, channels, samples)
}

fn require_sample_budget(path: &Path, samples: usize, maximum_samples: usize) -> Result<()> {
    if samples > maximum_samples {
        return Err(Error::validation(format!(
            "audio {} would decode {samples} samples; sample limit is {maximum_samples}",
            path.display()
        )));
    }
    Ok(())
}

fn opus_unsupported(path: &Path) -> Error {
    Error::Unsupported(format!(
        "{} is Opus, which has no pure-Rust decoder, so helena cannot ingest it directly. \
         Convert it once to lossless FLAC (`ffmpeg -i {} output.flac`) and point helena at the .flac.",
        path.display(),
        path.display(),
    ))
}

fn map_symphonia(err: SymphoniaError, path: &Path) -> Error {
    match err {
        SymphoniaError::IoError(io) => Error::Io(io),
        other => Error::Unsupported(format!("{} ({})", other, path.display())),
    }
}
