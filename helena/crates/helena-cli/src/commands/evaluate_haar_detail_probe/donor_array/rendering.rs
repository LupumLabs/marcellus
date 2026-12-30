use std::fs;
use std::num::NonZeroUsize;
use std::path::Path;

use helena::{Error, Pcm, Result};
use helena_infer::write_wav;

use crate::commands::haar_detail_split::HaarDetailEvaluationCoordinate;
use crate::commands::shared::path_string;
use crate::reports::HaarDetailPreviewFileReport;

pub(super) fn repeated_montage(clip: &Pcm, slots: NonZeroUsize) -> Result<Pcm> {
    montage(&vec![clip; slots.get()])
}

pub(super) fn candidate_montage(candidates: &[Pcm], slots: NonZeroUsize) -> Result<Pcm> {
    if candidates.len() != slots.get() {
        return Err(Error::validation(
            "long-form donor family does not cover every synchronized slot",
        ));
    }
    montage(&candidates.iter().collect::<Vec<_>>())
}

pub(super) fn attribution_montage(target: &Pcm, donors: &[Pcm], candidates: &[Pcm]) -> Result<Pcm> {
    if donors.is_empty() || donors.len() != candidates.len() {
        return Err(Error::validation(
            "long-form donor attribution needs one candidate for every donor",
        ));
    }
    let clip_count = donors
        .len()
        .checked_mul(3)
        .ok_or_else(|| Error::validation("long-form donor attribution clip count overflows"))?;
    let mut clips = Vec::with_capacity(clip_count);
    for (donor, candidate) in donors.iter().zip(candidates) {
        clips.extend([target, donor, candidate]);
    }
    montage(&clips)
}

pub(super) fn array_montage(original: &Pcm, identity: &Pcm, candidates: &[&Pcm]) -> Result<Pcm> {
    let mut clips = Vec::with_capacity(2 + candidates.len());
    clips.push(original);
    clips.push(identity);
    clips.extend_from_slice(candidates);
    montage(&clips)
}

fn montage(clips: &[&Pcm]) -> Result<Pcm> {
    let Some(first) = clips.first() else {
        return Err(Error::validation(
            "long-form donor array montage needs a clip",
        ));
    };
    let separator_frames = first.rate().get() as usize / 4;
    let separator_samples = separator_frames
        .checked_mul(first.channels())
        .ok_or_else(|| Error::validation("long-form donor array montage overflows usize"))?;
    let capacity = clips
        .len()
        .checked_mul(first.samples().len())
        .and_then(|samples| {
            clips
                .len()
                .checked_sub(1)
                .and_then(|separators| separators.checked_mul(separator_samples))
                .and_then(|separators| samples.checked_add(separators))
        })
        .ok_or_else(|| Error::validation("long-form donor array montage overflows usize"))?;
    let mut samples = Vec::with_capacity(capacity);
    for (index, clip) in clips.iter().enumerate() {
        if clip.rate() != first.rate()
            || clip.layout() != first.layout()
            || clip.frames() != first.frames()
        {
            return Err(Error::validation(
                "long-form donor array montage clips do not share one audio extent",
            ));
        }
        if index > 0 {
            samples.resize(samples.len() + separator_samples, 0.0);
        }
        samples.extend_from_slice(clip.samples());
    }
    Pcm::new(first.rate(), first.layout(), samples)
}

pub(super) fn slice_pcm(source: &Pcm, coordinate: HaarDetailEvaluationCoordinate) -> Result<Pcm> {
    if coordinate.start_frame >= coordinate.end_frame || coordinate.end_frame > source.frames() {
        return Err(Error::validation(
            "long-form donor array interval is empty or exceeds its source",
        ));
    }
    let channels = source.channels();
    let start = coordinate
        .start_frame
        .checked_mul(channels)
        .ok_or_else(|| Error::validation("long-form donor array sample start overflows"))?;
    let end = coordinate
        .end_frame
        .checked_mul(channels)
        .ok_or_else(|| Error::validation("long-form donor array sample end overflows"))?;
    Pcm::new(
        source.rate(),
        source.layout(),
        source.samples()[start..end].to_vec(),
    )
}

pub(super) fn reconstruct(carrier: &Pcm, residual: &Pcm) -> Result<Pcm> {
    if carrier.rate() != residual.rate()
        || carrier.layout() != residual.layout()
        || carrier.frames() != residual.frames()
    {
        return Err(Error::validation(
            "long-form donor array carrier and residual must share one audio extent",
        ));
    }
    Pcm::new(
        carrier.rate(),
        carrier.layout(),
        carrier
            .samples()
            .iter()
            .zip(residual.samples())
            .map(|(&carrier, &residual)| carrier + residual)
            .collect(),
    )
}

pub(super) fn write_array_file(
    out: &Path,
    control: &str,
    pcm: &Pcm,
    reports: &mut Vec<HaarDetailPreviewFileReport>,
) -> Result<()> {
    let path = out.join(format!("{control}.wav"));
    write_wav(pcm, &path)?;
    let bytes = fs::read(&path)?;
    reports.push(HaarDetailPreviewFileReport {
        control: control.to_owned(),
        path: path_string(&path),
        sha256: helena::provenance::sha256_hex(&bytes),
    });
    Ok(())
}
