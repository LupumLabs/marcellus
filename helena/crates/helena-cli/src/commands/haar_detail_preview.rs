use std::cmp::Reverse;
use std::fs;
use std::path::Path;

use helena::{Error, Pcm, Result};
use helena_infer::{HaarDetailDonorPair, write_wav};

use crate::commands::haar_detail_split::HaarDetailEvaluationCoordinate;
use crate::commands::shared::path_string;
use crate::reports::{
    HaarDetailDonorPreviewReport, HaarDetailDonorScope, HaarDetailPreviewFileReport,
    HaarDetailPreviewReport,
};

const PREVIEW_BLOCK_INDEX: usize = 0;
const DONOR_PREVIEW_TARGETS_PER_CELL: usize = 3;

pub(super) struct DonorLagPreviewData {
    pub(super) lag_windows: usize,
    pub(super) distance_frames: usize,
    pub(super) pairs: Vec<HaarDetailDonorPair>,
    pub(super) donor_high_residuals: Vec<Pcm>,
    pub(super) donor_high_mid_high_residuals: Vec<Pcm>,
}

pub(super) struct DonorLagSweepEvaluation {
    pub(super) reports: Vec<crate::reports::HaarDetailDonorLagReport>,
    pub(super) previews: Vec<DonorLagPreviewData>,
}

pub(super) struct HaarDetailPreviewControl<'a> {
    pub(super) name: &'static str,
    pub(super) residuals: &'a [Pcm],
}

pub(super) struct HaarDetailPreviewSpec<'a> {
    pub(super) out: Option<&'a Path>,
    pub(super) source_count: usize,
    pub(super) coordinates: &'a [HaarDetailEvaluationCoordinate],
    pub(super) originals: &'a [Pcm],
    pub(super) carriers: &'a [Pcm],
    pub(super) controls: &'a [HaarDetailPreviewControl<'a>],
}

pub(super) struct HaarDetailDonorPreviewSpec<'a> {
    pub(super) out: Option<&'a Path>,
    pub(super) source_count: usize,
    pub(super) rate: helena::SampleRate,
    pub(super) coordinates: &'a [HaarDetailEvaluationCoordinate],
    pub(super) originals: &'a [Pcm],
    pub(super) carriers: &'a [Pcm],
    pub(super) identity_residuals: &'a [Pcm],
    pub(super) lags: &'a [DonorLagPreviewData],
}

pub(super) fn export_haar_detail_previews(
    spec: HaarDetailPreviewSpec<'_>,
) -> Result<Vec<HaarDetailPreviewReport>> {
    let Some(out) = spec.out else {
        return Ok(Vec::new());
    };
    if spec.coordinates.len() != spec.originals.len()
        || spec.coordinates.len() != spec.carriers.len()
        || spec
            .controls
            .iter()
            .any(|control| control.residuals.len() != spec.coordinates.len())
    {
        return Err(Error::validation(
            "Haar detail preview inputs do not share one window count",
        ));
    }
    fs::create_dir(out).map_err(|error| {
        if error.kind() == std::io::ErrorKind::AlreadyExists {
            Error::validation(format!(
                "Haar detail preview output already exists: {}",
                out.display()
            ))
        } else {
            Error::Io(error)
        }
    })?;

    let mut reports = Vec::with_capacity(spec.source_count);
    for source_index in 0..spec.source_count {
        let indices = non_overlapping_preview_indices(
            spec.coordinates,
            source_index,
            PREVIEW_BLOCK_INDEX,
            spec.originals.first().map_or(0, Pcm::frames),
        )?;
        let original = montage(spec.originals, &indices)?;
        let carrier = montage(spec.carriers, &indices)?;
        let mut files = Vec::with_capacity(2 + spec.controls.len());
        write_preview(out, source_index, "original", &original, &mut files)?;
        write_preview(out, source_index, "carrier", &carrier, &mut files)?;
        for control in spec.controls {
            let reconstructed = reconstructed_montage(spec.carriers, control.residuals, &indices)?;
            write_preview(out, source_index, control.name, &reconstructed, &mut files)?;
        }
        reports.push(HaarDetailPreviewReport {
            source_index,
            block_index: PREVIEW_BLOCK_INDEX,
            windows: indices.len(),
            frames: original.frames(),
            files,
        });
    }
    Ok(reports)
}

pub(super) fn export_haar_detail_donor_previews(
    spec: HaarDetailDonorPreviewSpec<'_>,
) -> Result<Vec<HaarDetailDonorPreviewReport>> {
    let Some(out) = spec.out else {
        return Ok(Vec::new());
    };
    if spec.lags.is_empty() {
        return Ok(Vec::new());
    }
    let window_count = spec.coordinates.len();
    if window_count != spec.originals.len()
        || window_count != spec.carriers.len()
        || window_count != spec.identity_residuals.len()
    {
        return Err(Error::validation(
            "Haar detail donor preview inputs do not share one window count",
        ));
    }
    let mut lag_order = spec.lags.iter().enumerate().collect::<Vec<_>>();
    lag_order.sort_unstable_by_key(|(lag_index, lag)| (Reverse(lag.lag_windows), *lag_index));
    let mut selected_pair_positions = Vec::with_capacity(spec.lags.len());
    let mut selected_targets =
        vec![
            Vec::with_capacity(spec.lags.len() * DONOR_PREVIEW_TARGETS_PER_CELL);
            spec.source_count
        ];
    for (lag_index, lag) in lag_order {
        if lag.donor_high_residuals.len() != lag.pairs.len()
            || lag.donor_high_mid_high_residuals.len() != lag.pairs.len()
        {
            return Err(Error::validation(
                "Haar detail donor preview residuals do not match pair order",
            ));
        }
        if lag.pairs.iter().any(|pair| {
            pair.target() >= spec.coordinates.len() || pair.donor() >= spec.coordinates.len()
        }) {
            return Err(Error::validation(
                "Haar detail donor preview pair index is out of range",
            ));
        }
        let mut positions = Vec::with_capacity(spec.source_count);
        for (source_index, excluded_targets) in selected_targets.iter_mut().enumerate() {
            let mut source_positions = Vec::with_capacity(DONOR_PREVIEW_TARGETS_PER_CELL);
            for _ in 0..DONOR_PREVIEW_TARGETS_PER_CELL {
                let position = preview_pair_position(
                    spec.coordinates,
                    &lag.pairs,
                    source_index,
                    excluded_targets,
                )?;
                excluded_targets.push(lag.pairs[position].target());
                source_positions.push(position);
            }
            positions.push(source_positions);
        }
        selected_pair_positions.push((lag_index, positions));
    }
    selected_pair_positions.sort_unstable_by_key(|(lag_index, _)| *lag_index);
    let selected_pair_positions = selected_pair_positions
        .into_iter()
        .map(|(_, positions)| positions)
        .collect::<Vec<_>>();
    let donor_out = out.join("donors");
    fs::create_dir(&donor_out).map_err(|error| {
        if error.kind() == std::io::ErrorKind::AlreadyExists {
            Error::validation(format!(
                "Haar detail donor preview output already exists: {}",
                donor_out.display()
            ))
        } else {
            Error::Io(error)
        }
    })?;

    let mut reports =
        Vec::with_capacity(spec.lags.len() * spec.source_count * DONOR_PREVIEW_TARGETS_PER_CELL);
    for (lag, source_positions) in spec.lags.iter().zip(selected_pair_positions) {
        for pair_positions in source_positions {
            for (target_slot, pair_position) in pair_positions.into_iter().enumerate() {
                let pair = lag.pairs[pair_position];
                let target = &spec.coordinates[pair.target()];
                let donor = &spec.coordinates[pair.donor()];
                let original = selected_index(spec.originals, pair.target())?;
                let carrier = selected_index(spec.carriers, pair.target())?;
                let mut files = Vec::with_capacity(4);
                write_donor_preview(
                    &donor_out,
                    lag.lag_windows,
                    target,
                    donor,
                    "original",
                    original,
                    &mut files,
                )?;
                let identity = reconstruct(
                    carrier,
                    selected_index(spec.identity_residuals, pair.target())?,
                )?;
                write_donor_preview(
                    &donor_out,
                    lag.lag_windows,
                    target,
                    donor,
                    "identity",
                    &identity,
                    &mut files,
                )?;
                for (name, residuals) in [
                    ("donor_high", &lag.donor_high_residuals),
                    ("donor_high_mid_high", &lag.donor_high_mid_high_residuals),
                ] {
                    let reconstructed = reconstruct(carrier, &residuals[pair_position])?;
                    write_donor_preview(
                        &donor_out,
                        lag.lag_windows,
                        target,
                        donor,
                        name,
                        &reconstructed,
                        &mut files,
                    )?;
                }
                reports.push(HaarDetailDonorPreviewReport {
                    donor_scope: HaarDetailDonorScope::EvaluationDiagnostic,
                    lag_windows: lag.lag_windows,
                    target_slot,
                    distance_frames: lag.distance_frames,
                    distance_seconds: lag.distance_frames as f64 / f64::from(spec.rate.get()),
                    target_index: pair.target(),
                    target_source: target.source_index,
                    target_block: target.block_index,
                    target_start_frame: target.start_frame,
                    target_end_frame: target.end_frame,
                    donor_index: pair.donor(),
                    donor_source: donor.source_index,
                    donor_block: donor.block_index,
                    donor_start_frame: donor.start_frame,
                    donor_end_frame: donor.end_frame,
                    files,
                });
            }
        }
    }
    Ok(reports)
}

fn preview_pair_position(
    coordinates: &[HaarDetailEvaluationCoordinate],
    pairs: &[HaarDetailDonorPair],
    source_index: usize,
    excluded_targets: &[usize],
) -> Result<usize> {
    pairs
        .iter()
        .position(|pair| {
            let target = &coordinates[pair.target()];
            let donor = &coordinates[pair.donor()];
            target.source_index == source_index
                && target.start_frame < donor.start_frame
                && excluded_targets.iter().all(|excluded| {
                    let selected = &coordinates[*excluded];
                    target.end_frame <= selected.start_frame
                        || selected.end_frame <= target.start_frame
                })
        })
        .ok_or_else(|| {
            Error::validation(format!(
                "Haar detail donor preview has no unused forward target for source {source_index}"
            ))
        })
}

fn selected_index(waveforms: &[Pcm], index: usize) -> Result<&Pcm> {
    waveforms
        .get(index)
        .ok_or_else(|| Error::validation("Haar detail donor preview index is out of range"))
}

fn reconstruct(carrier: &Pcm, residual: &Pcm) -> Result<Pcm> {
    validate_montage_layout(carrier, residual)?;
    if carrier.frames() != residual.frames() {
        return Err(Error::validation(
            "Haar detail donor preview carrier and residual lengths differ",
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

fn write_donor_preview(
    out: &Path,
    lag_windows: usize,
    target: &HaarDetailEvaluationCoordinate,
    donor: &HaarDetailEvaluationCoordinate,
    control: &'static str,
    pcm: &Pcm,
    files: &mut Vec<HaarDetailPreviewFileReport>,
) -> Result<()> {
    let path = out.join(format!(
        "lag-{lag_windows:02}-source-{:02}-block-{:02}-target-{}-donor-{}-{control}.wav",
        target.source_index, target.block_index, target.start_frame, donor.start_frame
    ));
    write_wav(pcm, &path)?;
    files.push(preview_file_report(control, &path)?);
    Ok(())
}

fn non_overlapping_preview_indices(
    coordinates: &[HaarDetailEvaluationCoordinate],
    source_index: usize,
    block_index: usize,
    window_frames: usize,
) -> Result<Vec<usize>> {
    if window_frames == 0 {
        return Err(Error::validation(
            "Haar detail preview window length is zero",
        ));
    }
    let mut candidates = coordinates
        .iter()
        .enumerate()
        .filter(|(_, coordinate)| {
            coordinate.source_index == source_index && coordinate.block_index == block_index
        })
        .map(|(index, coordinate)| (coordinate.start_frame, index))
        .collect::<Vec<_>>();
    candidates.sort_unstable();
    let Some(&(first_start, _)) = candidates.first() else {
        return Err(Error::validation(format!(
            "Haar detail preview has no window for source {source_index}, block {block_index}"
        )));
    };
    let mut selected = Vec::with_capacity(candidates.len().div_ceil(2));
    let mut next_start = first_start;
    for (start_frame, index) in candidates {
        if start_frame < next_start {
            continue;
        }
        if start_frame != next_start {
            return Err(Error::validation(format!(
                "Haar detail preview source {source_index}, block {block_index} has a gap before frame {start_frame}"
            )));
        }
        selected.push(index);
        next_start = next_start.checked_add(window_frames).ok_or_else(|| {
            Error::validation("Haar detail preview frame position overflows usize")
        })?;
    }
    Ok(selected)
}

fn montage(waveforms: &[Pcm], indices: &[usize]) -> Result<Pcm> {
    let first = selected_waveform(waveforms, indices, 0)?;
    let sample_capacity = indices.iter().try_fold(0usize, |total, &index| {
        waveforms
            .get(index)
            .and_then(|waveform| total.checked_add(waveform.samples().len()))
            .ok_or_else(|| Error::validation("Haar detail preview sample count overflows usize"))
    })?;
    let mut samples = Vec::with_capacity(sample_capacity);
    for (position, _) in indices.iter().enumerate() {
        let waveform = selected_waveform(waveforms, indices, position)?;
        validate_montage_layout(first, waveform)?;
        samples.extend_from_slice(waveform.samples());
    }
    Pcm::new(first.rate(), first.layout(), samples)
}

fn reconstructed_montage(carriers: &[Pcm], residuals: &[Pcm], indices: &[usize]) -> Result<Pcm> {
    let carrier = selected_waveform(carriers, indices, 0)?;
    let residual = selected_waveform(residuals, indices, 0)?;
    validate_montage_layout(carrier, residual)?;
    let sample_capacity = indices
        .len()
        .checked_mul(carrier.samples().len())
        .ok_or_else(|| Error::validation("Haar detail preview sample count overflows usize"))?;
    let mut samples = Vec::with_capacity(sample_capacity);
    for (position, _) in indices.iter().enumerate() {
        let carrier = selected_waveform(carriers, indices, position)?;
        let residual = selected_waveform(residuals, indices, position)?;
        validate_montage_layout(carrier, residual)?;
        if carrier.frames() != residual.frames() {
            return Err(Error::validation(
                "Haar detail preview carrier and residual lengths differ",
            ));
        }
        samples.extend(
            carrier
                .samples()
                .iter()
                .zip(residual.samples())
                .map(|(&carrier, &residual)| carrier + residual),
        );
    }
    Pcm::new(carrier.rate(), carrier.layout(), samples)
}

fn selected_waveform<'a>(
    waveforms: &'a [Pcm],
    indices: &[usize],
    position: usize,
) -> Result<&'a Pcm> {
    indices
        .get(position)
        .and_then(|&index| waveforms.get(index))
        .ok_or_else(|| Error::validation("Haar detail preview references a missing window"))
}

fn validate_montage_layout(expected: &Pcm, actual: &Pcm) -> Result<()> {
    if expected.rate() != actual.rate() || expected.layout() != actual.layout() {
        return Err(Error::validation(
            "Haar detail preview windows do not share one audio layout",
        ));
    }
    Ok(())
}

fn write_preview(
    out: &Path,
    source_index: usize,
    control: &'static str,
    pcm: &Pcm,
    files: &mut Vec<HaarDetailPreviewFileReport>,
) -> Result<()> {
    let path = out.join(format!(
        "source-{source_index:02}-block-{PREVIEW_BLOCK_INDEX:02}-{control}.wav"
    ));
    write_wav(pcm, &path)?;
    files.push(preview_file_report(control, &path)?);
    Ok(())
}

fn preview_file_report(control: &str, path: &Path) -> Result<HaarDetailPreviewFileReport> {
    let bytes = fs::read(path)?;
    Ok(HaarDetailPreviewFileReport {
        control: control.to_owned(),
        path: path_string(path),
        sha256: helena::provenance::sha256_hex(&bytes),
    })
}

#[cfg(test)]
mod tests;
