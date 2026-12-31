use std::io::{Cursor, Read};
use std::path::Path;

use helena::{Error, Pcm, Result};
use hound::{SampleFormat, WavReader};

use super::DEFAULT_MAX_AUDIO_SAMPLES;
use super::pcm::{pcm_from_parts, pcm16_to_f32};

/// Cap initial sample buffer pre-allocation so a tiny forged WAV header declaring a large
/// `data` chunk cannot reserve hundreds of megabytes before reading any payload bytes.
const MAX_INITIAL_SAMPLE_CAPACITY: usize = 65_536;

pub(super) fn read_path(path: &Path) -> Result<Pcm> {
    read_reader(
        path,
        WavReader::open(path).map_err(map_hound)?,
        DEFAULT_MAX_AUDIO_SAMPLES,
    )
}

pub(super) fn read_bytes_bounded(
    path: &Path,
    bytes: Vec<u8>,
    maximum_samples: usize,
) -> Result<Pcm> {
    read_reader(
        path,
        WavReader::new(Cursor::new(bytes)).map_err(map_hound)?,
        maximum_samples,
    )
}

fn read_reader<R: Read>(
    path: &Path,
    mut reader: WavReader<R>,
    maximum_samples: usize,
) -> Result<Pcm> {
    let spec = reader.spec();
    let declared_samples = usize::try_from(reader.len()).map_err(|_| {
        Error::validation(format!(
            "WAV sample count does not fit usize: {}",
            path.display()
        ))
    })?;
    require_sample_budget(path, declared_samples, maximum_samples)?;
    let mut samples = Vec::new();
    samples
        .try_reserve(declared_samples.min(MAX_INITIAL_SAMPLE_CAPACITY))
        .map_err(|_| {
            Error::validation(format!(
                "audio {} sample buffer allocation failed",
                path.display()
            ))
        })?;
    match (spec.sample_format, spec.bits_per_sample) {
        (SampleFormat::Float, 32) => {
            for sample in reader.samples::<f32>() {
                require_next_sample(path, samples.len(), maximum_samples)?;
                let sample = sample.map_err(map_hound)?;
                if !sample.is_finite() {
                    return Err(Error::validation(format!(
                        "non-finite WAV sample in {:?}",
                        path
                    )));
                }
                samples.push(sample);
            }
        }
        (SampleFormat::Int, 16) => {
            for sample in reader.samples::<i16>() {
                require_next_sample(path, samples.len(), maximum_samples)?;
                samples.push(pcm16_to_f32(sample.map_err(map_hound)?));
            }
        }
        _ => {
            return Err(Error::Unsupported(format!(
                "only 32-bit float or 16-bit PCM WAV is supported for encode-audio; {:?} has {:?}/{} bits",
                path, spec.sample_format, spec.bits_per_sample
            )));
        }
    }
    pcm_from_parts(path, spec.sample_rate, spec.channels, samples)
}

fn require_sample_budget(path: &Path, samples: usize, maximum_samples: usize) -> Result<()> {
    if samples > maximum_samples {
        return Err(Error::validation(format!(
            "audio {} declares {samples} samples; sample limit is {maximum_samples}",
            path.display()
        )));
    }
    Ok(())
}

fn require_next_sample(path: &Path, samples: usize, maximum_samples: usize) -> Result<()> {
    if samples == maximum_samples {
        return Err(Error::validation(format!(
            "audio {} exceeds the {maximum_samples} sample limit while decoding",
            path.display()
        )));
    }
    Ok(())
}

fn map_hound(err: hound::Error) -> Error {
    match err {
        hound::Error::IoError(io) => Error::Io(io),
        other => Error::Unsupported(other.to_string()),
    }
}
