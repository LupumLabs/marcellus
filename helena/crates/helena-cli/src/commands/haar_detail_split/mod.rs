use std::ffi::OsStr;
use std::num::NonZeroUsize;
use std::path::Path;

use helena::{Error, Fingerprint, Result};
use helena_train::dataset::{WaveformFrameRange, WaveformFrameRegions};
use serde::{Deserialize, Serialize};

use crate::commands::shared::{parse_config_bytes, path_string};
use crate::commands::vae_audio_inputs::AudioInputDigest;
use crate::reports::{
    HaarDetailEvaluationRangeReport, HaarDetailFrameSplitReport, HaarDetailSplitSourceReport,
};

mod recipe;

const SCHEMA_VERSION: u32 = 1;
const MAX_SPLIT_BYTES: u64 = 64 * 1024;
const SOURCE_FILENAMES: [&str; 3] = ["000000.flac", "000001.flac", "000002.flac"];

#[derive(Clone, Debug, Serialize)]
pub(super) struct HaarDetailFrameSplit {
    schema_version: u32,
    sample_rate: u32,
    embargo_frames: usize,
    sources: Vec<HaarDetailSplitSource>,
}

#[derive(Clone, Debug, Serialize)]
struct HaarDetailSplitSource {
    filename: String,
    sha256: Fingerprint,
    frames: usize,
    evaluation: Vec<HaarDetailEvaluationRange>,
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct HaarDetailEvaluationRange {
    start_frame: usize,
    end_frame: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct HaarDetailEvaluationCoordinate {
    pub(super) source_index: usize,
    pub(super) block_index: usize,
    pub(super) start_frame: usize,
    pub(super) end_frame: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawHaarDetailFrameSplit {
    schema_version: u32,
    sample_rate: u32,
    embargo_frames: usize,
    sources: Vec<RawHaarDetailSplitSource>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawHaarDetailSplitSource {
    filename: String,
    sha256: Fingerprint,
    frames: usize,
    evaluation: Vec<HaarDetailEvaluationRange>,
}

impl HaarDetailFrameSplit {
    pub(super) fn load(
        path: &Path,
        expected_sample_rate: u32,
        window_frames: NonZeroUsize,
        hop_frames: NonZeroUsize,
    ) -> Result<Self> {
        let bytes = read_bounded(path)?;
        let raw: RawHaarDetailFrameSplit =
            parse_config_bytes(path, &bytes, "Haar detail frame split")?;
        Self::validate(raw, expected_sample_rate, window_frames, hop_frames)
    }

    fn validate(
        raw: RawHaarDetailFrameSplit,
        expected_sample_rate: u32,
        window_frames: NonZeroUsize,
        hop_frames: NonZeroUsize,
    ) -> Result<Self> {
        if raw.schema_version != SCHEMA_VERSION {
            return Err(Error::validation(format!(
                "Haar detail frame split schema_version {} is unsupported; expected {SCHEMA_VERSION}",
                raw.schema_version
            )));
        }
        if raw.sample_rate != expected_sample_rate {
            return Err(Error::validation(format!(
                "Haar detail frame split sample_rate {} does not match experiment sample rate {expected_sample_rate}",
                raw.sample_rate
            )));
        }
        if raw.embargo_frames < window_frames.get() {
            return Err(Error::validation(format!(
                "Haar detail frame split embargo {} must be at least one waveform window ({})",
                raw.embargo_frames,
                window_frames.get()
            )));
        }
        if raw.sources.len() != SOURCE_FILENAMES.len() {
            return Err(Error::validation(format!(
                "Haar detail frame split needs exactly {} sources",
                SOURCE_FILENAMES.len()
            )));
        }

        let mut sources = Vec::with_capacity(raw.sources.len());
        for (item_index, (source, expected_filename)) in
            raw.sources.into_iter().zip(SOURCE_FILENAMES).enumerate()
        {
            if source.filename != expected_filename {
                return Err(Error::validation(format!(
                    "Haar detail frame split source {item_index} must be named {expected_filename}"
                )));
            }
            validate_evaluation_ranges(
                item_index,
                source.frames,
                &source.evaluation,
                raw.embargo_frames,
                window_frames.get(),
                hop_frames.get(),
            )?;
            sources.push(HaarDetailSplitSource {
                filename: source.filename,
                sha256: source.sha256,
                frames: source.frames,
                evaluation: source.evaluation,
            });
        }
        for left in 0..sources.len() {
            for right in left + 1..sources.len() {
                if sources[left].sha256 == sources[right].sha256 {
                    return Err(Error::validation(format!(
                        "Haar detail frame split sources {left} and {right} have the same content digest"
                    )));
                }
            }
        }

        Ok(Self {
            schema_version: raw.schema_version,
            sample_rate: raw.sample_rate,
            embargo_frames: raw.embargo_frames,
            sources,
        })
    }

    pub(super) fn fingerprint(&self) -> Result<Fingerprint> {
        Fingerprint::of(self)
    }

    pub(super) fn training_regions(&self) -> Result<WaveformFrameRegions> {
        let by_item = self
            .sources
            .iter()
            .map(|source| {
                let mut ranges = Vec::with_capacity(source.evaluation.len() + 1);
                let mut start_frame = 0usize;
                for evaluation in &source.evaluation {
                    let end_frame = evaluation
                        .start_frame
                        .checked_sub(self.embargo_frames)
                        .ok_or_else(|| {
                            Error::validation("validated Haar detail leading embargo underflowed")
                        })?;
                    if start_frame < end_frame {
                        ranges.push(WaveformFrameRange::new(start_frame, end_frame)?);
                    }
                    start_frame = evaluation
                        .end_frame
                        .checked_add(self.embargo_frames)
                        .ok_or_else(|| {
                            Error::validation("validated Haar detail trailing embargo overflowed")
                        })?;
                }
                if start_frame < source.frames {
                    ranges.push(WaveformFrameRange::new(start_frame, source.frames)?);
                }
                Ok(ranges)
            })
            .collect::<Result<Vec<_>>>()?;
        WaveformFrameRegions::new(by_item)
    }

    pub(super) fn evaluation_regions(&self) -> Result<WaveformFrameRegions> {
        WaveformFrameRegions::new(
            self.sources
                .iter()
                .map(|source| {
                    source
                        .evaluation
                        .iter()
                        .map(|range| WaveformFrameRange::new(range.start_frame, range.end_frame))
                        .collect::<Result<Vec<_>>>()
                })
                .collect::<Result<Vec<_>>>()?,
        )
    }

    pub(super) fn evaluation_coordinate(
        &self,
        source_index: usize,
        start_frame: usize,
        end_frame: usize,
    ) -> Result<HaarDetailEvaluationCoordinate> {
        let source = self.sources.get(source_index).ok_or_else(|| {
            Error::validation(format!(
                "Haar detail evaluation references unexpected source {source_index}"
            ))
        })?;
        let block_index = source
            .evaluation
            .iter()
            .position(|range| range.start_frame <= start_frame && end_frame <= range.end_frame)
            .ok_or_else(|| {
                Error::validation(format!(
                    "Haar detail evaluation window [{start_frame}, {end_frame}) is outside source {source_index} evaluation blocks"
                ))
            })?;
        Ok(HaarDetailEvaluationCoordinate {
            source_index,
            block_index,
            start_frame,
            end_frame,
        })
    }

    pub(super) fn authenticate(
        &self,
        audio: &[AudioInputDigest],
        source_frames: &[usize],
    ) -> Result<()> {
        if audio.len() != self.sources.len() || source_frames.len() != self.sources.len() {
            return Err(Error::validation(format!(
                "Haar detail frame split authenticates {} sources, but {} audio file(s) and {} frame count(s) were loaded",
                self.sources.len(),
                audio.len(),
                source_frames.len()
            )));
        }
        for (item_index, ((expected, actual), &frames)) in self
            .sources
            .iter()
            .zip(audio)
            .zip(source_frames)
            .enumerate()
        {
            let filename = Path::new(actual.path()).file_name();
            if filename != Some(OsStr::new(&expected.filename)) {
                return Err(Error::validation(format!(
                    "Haar detail audio source {item_index} must be named {}",
                    expected.filename
                )));
            }
            if actual.sha256() != expected.sha256.to_string() {
                return Err(Error::validation(format!(
                    "Haar detail audio source {item_index} digest does not match the frame split"
                )));
            }
            if frames != expected.frames {
                return Err(Error::validation(format!(
                    "Haar detail audio source {item_index} has {frames} resampled frames; the frame split requires {}",
                    expected.frames
                )));
            }
        }
        Ok(())
    }

    pub(super) fn source_count(&self) -> usize {
        self.sources.len()
    }

    pub(super) fn evaluation_cell_count(&self) -> Result<usize> {
        self.sources.iter().try_fold(0usize, |count, source| {
            count.checked_add(source.evaluation.len()).ok_or_else(|| {
                Error::validation("Haar detail evaluation cell count overflows usize")
            })
        })
    }

    pub(super) fn validate_exact_evaluation_cell_coverage(
        &self,
        coordinates: &[HaarDetailEvaluationCoordinate],
    ) -> Result<()> {
        let expected = self.evaluation_cell_count()?;
        if coordinates.len() != expected {
            return Err(Error::validation(format!(
                "Haar detail qualification requires one excerpt for each of {expected} evaluation cells, got {}",
                coordinates.len()
            )));
        }
        let mut seen = self
            .sources
            .iter()
            .map(|source| vec![false; source.evaluation.len()])
            .collect::<Vec<_>>();
        for coordinate in coordinates {
            let cell = seen
                .get_mut(coordinate.source_index)
                .and_then(|blocks| blocks.get_mut(coordinate.block_index))
                .ok_or_else(|| {
                    Error::validation(format!(
                        "Haar detail qualification references unknown evaluation cell {}:{}",
                        coordinate.source_index, coordinate.block_index
                    ))
                })?;
            if *cell {
                return Err(Error::validation(format!(
                    "Haar detail qualification has multiple excerpts for evaluation cell {}:{}",
                    coordinate.source_index, coordinate.block_index
                )));
            }
            *cell = true;
        }
        Ok(())
    }

    pub(super) fn evaluation_range(
        &self,
        source_index: usize,
        block_index: usize,
    ) -> Result<HaarDetailEvaluationCoordinate> {
        let source = self.sources.get(source_index).ok_or_else(|| {
            Error::validation(format!(
                "Haar detail evaluation references unexpected source {source_index}"
            ))
        })?;
        let range = source.evaluation.get(block_index).ok_or_else(|| {
            Error::validation(format!(
                "Haar detail evaluation source {source_index} has no block {block_index}"
            ))
        })?;
        Ok(HaarDetailEvaluationCoordinate {
            source_index,
            block_index,
            start_frame: range.start_frame,
            end_frame: range.end_frame,
        })
    }

    pub(super) fn report(&self, path: &Path) -> Result<HaarDetailFrameSplitReport> {
        Ok(HaarDetailFrameSplitReport {
            path: path_string(path),
            fingerprint: self.fingerprint()?.to_string(),
            sample_rate: self.sample_rate,
            embargo_frames: self.embargo_frames,
            sources: self
                .sources
                .iter()
                .map(|source| HaarDetailSplitSourceReport {
                    filename: source.filename.clone(),
                    sha256: source.sha256.to_string(),
                    frames: source.frames,
                    evaluation: source
                        .evaluation
                        .iter()
                        .map(|range| HaarDetailEvaluationRangeReport {
                            start_frame: range.start_frame,
                            end_frame: range.end_frame,
                        })
                        .collect(),
                })
                .collect(),
        })
    }
}

fn validate_evaluation_ranges(
    item_index: usize,
    frames: usize,
    ranges: &[HaarDetailEvaluationRange],
    embargo_frames: usize,
    window_frames: usize,
    hop_frames: usize,
) -> Result<()> {
    if frames == 0 {
        return Err(Error::validation(format!(
            "Haar detail frame split source {item_index} has zero frames"
        )));
    }
    if ranges.is_empty() {
        return Err(Error::validation(format!(
            "Haar detail frame split source {item_index} needs an evaluation range"
        )));
    }
    let mut prior_embargo_end = 0usize;
    let mut has_training_window = false;
    for (range_index, range) in ranges.iter().enumerate() {
        if range.start_frame >= range.end_frame || range.end_frame > frames {
            return Err(Error::validation(format!(
                "Haar detail evaluation range {item_index}:{range_index} is empty or out of bounds"
            )));
        }
        if !contains_aligned_window(
            range.start_frame,
            range.end_frame,
            window_frames,
            hop_frames,
        )? {
            return Err(Error::validation(format!(
                "Haar detail evaluation range {item_index}:{range_index} contains no aligned waveform window"
            )));
        }
        let embargo_start = range.start_frame.checked_sub(embargo_frames).ok_or_else(|| {
            Error::validation(format!(
                "Haar detail evaluation range {item_index}:{range_index} leaves no leading embargo"
            ))
        })?;
        let embargo_end = range
            .end_frame
            .checked_add(embargo_frames)
            .ok_or_else(|| Error::validation("Haar detail evaluation embargo overflows usize"))?;
        if embargo_end > frames {
            return Err(Error::validation(format!(
                "Haar detail evaluation range {item_index}:{range_index} leaves no trailing embargo"
            )));
        }
        if range_index > 0 && embargo_start < prior_embargo_end {
            return Err(Error::validation(format!(
                "Haar detail evaluation ranges for source {item_index} overlap or have overlapping embargoes"
            )));
        }
        has_training_window |=
            contains_aligned_window(prior_embargo_end, embargo_start, window_frames, hop_frames)?;
        prior_embargo_end = embargo_end;
    }
    has_training_window |=
        contains_aligned_window(prior_embargo_end, frames, window_frames, hop_frames)?;
    if !has_training_window {
        return Err(Error::validation(format!(
            "Haar detail frame split source {item_index} has no aligned training window outside its embargoed evaluation ranges"
        )));
    }
    Ok(())
}

fn contains_aligned_window(
    start_frame: usize,
    end_frame: usize,
    window_frames: usize,
    hop_frames: usize,
) -> Result<bool> {
    let remainder = start_frame % hop_frames;
    let aligned_start = if remainder == 0 {
        start_frame
    } else {
        start_frame
            .checked_add(hop_frames - remainder)
            .ok_or_else(|| Error::validation("aligned waveform window start overflows usize"))?
    };
    Ok(aligned_start
        .checked_add(window_frames)
        .is_some_and(|window_end| window_end <= end_frame))
}

fn read_bounded(path: &Path) -> Result<Vec<u8>> {
    helena_io::read_bounded(path, MAX_SPLIT_BYTES).map_err(|error| match error {
        helena_io::IoError::Io(error) => Error::Io(error),
        helena_io::IoError::Json(error) => Error::Json(error),
        other => Error::validation(other),
    })
}

#[cfg(test)]
mod tests;
