use std::fs;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

use helena::{Error, Pcm, Result, SampleRate};
use helena_dsp::HaarBand;
use helena_infer::{
    HaarDetailDonorArrayIntervention, HaarDetailDonorArrayInterventionSpec, HaarDetailProbeCodec,
};
use helena_model::{
    DETAIL_ADAPTER_INPUT_STRIDE, DETAIL_ADAPTER_OUTPUT_STRIDE, HaarBandMask, HaarCodeBlockFrames,
    HaarInnovationGain,
};
use helena_train::WaveformBatch;

use super::push_control;
use crate::commands::HaarDetailDonorArrayMode;
use crate::commands::evaluate_residual_probe::metrics::named_control_report;
use crate::commands::haar_detail_split::{HaarDetailEvaluationCoordinate, HaarDetailFrameSplit};
use crate::commands::vae_audio_inputs::{AudioInputDigest, read_authenticated_direct_audio};
use crate::reports::{
    HaarDetailDonorArrayAttributionReport, HaarDetailDonorArrayIntervalReport,
    HaarDetailDonorArrayInterventionReport, HaarDetailDonorArrayModeReport,
    HaarDetailDonorArrayReport, HaarDetailDonorArrayVariationReport, HaarDetailDonorScope,
};

mod rendering;

use rendering::{
    array_montage, attribution_montage, candidate_montage, reconstruct, repeated_montage,
    slice_pcm, write_array_file,
};

const MAX_VARIANTS: usize = 16;
const LOW_BANDS: [HaarBand; 1] = [HaarBand::Low];
const LOW_LOW_MID_BANDS: [HaarBand; 2] = [HaarBand::Low, HaarBand::LowMid];
const ALL_BANDS: [HaarBand; 4] = [
    HaarBand::Low,
    HaarBand::LowMid,
    HaarBand::HighMid,
    HaarBand::High,
];
const HIGH_BANDS: [HaarBand; 1] = [HaarBand::High];
const HIGH_MID_HIGH_BANDS: [HaarBand; 2] = [HaarBand::HighMid, HaarBand::High];
const COMPATIBILITY_VARIATIONS: [VariationSpec; 2] = [
    VariationSpec {
        intervention: HaarDetailDonorArrayIntervention::BandTransplant(HaarBandMask::HIGH),
        label: "high",
        bands: &HIGH_BANDS,
    },
    VariationSpec {
        intervention: HaarDetailDonorArrayIntervention::BandTransplant(
            HaarBandMask::HIGH_MID.union(HaarBandMask::HIGH),
        ),
        label: "high-mid-high",
        bands: &HIGH_MID_HIGH_BANDS,
    },
];
const STRUCTURAL_MISMATCH_VARIATIONS: [VariationSpec; 3] = [
    VariationSpec {
        intervention: HaarDetailDonorArrayIntervention::BandTransplant(HaarBandMask::LOW),
        label: "low",
        bands: &LOW_BANDS,
    },
    VariationSpec {
        intervention: HaarDetailDonorArrayIntervention::BandTransplant(
            HaarBandMask::LOW.union(HaarBandMask::LOW_MID),
        ),
        label: "low-low-mid",
        bands: &LOW_LOW_MID_BANDS,
    },
    VariationSpec {
        intervention: HaarDetailDonorArrayIntervention::BandTransplant(HaarBandMask::ALL),
        label: "full-mismatch",
        bands: &ALL_BANDS,
    },
];

#[derive(Clone, Copy)]
struct VariationSpec {
    intervention: HaarDetailDonorArrayIntervention,
    label: &'static str,
    bands: &'static [HaarBand],
}

fn variation_specs(mode: HaarDetailDonorArrayMode, rate: SampleRate) -> Result<Vec<VariationSpec>> {
    match mode {
        HaarDetailDonorArrayMode::Compatibility => Ok(COMPATIBILITY_VARIATIONS.to_vec()),
        HaarDetailDonorArrayMode::StructuralMismatch => Ok(STRUCTURAL_MISMATCH_VARIATIONS.to_vec()),
        HaarDetailDonorArrayMode::TargetAnchoredInnovation => [
            (40, "low-innovation-040ms"),
            (80, "low-innovation-080ms"),
            (160, "low-innovation-160ms"),
        ]
        .into_iter()
        .map(|(milliseconds, label)| {
            Ok(VariationSpec {
                intervention: HaarDetailDonorArrayIntervention::BlockInnovation {
                    mask: HaarBandMask::LOW,
                    block_frames: block_frames_for_duration(rate, milliseconds)?,
                },
                label,
                bands: &LOW_BANDS,
            })
        })
        .collect(),
        HaarDetailDonorArrayMode::ContinuousInnovation => [
            (50, "low-continuous-innovation-05pct"),
            (100, "low-continuous-innovation-10pct"),
            (200, "low-continuous-innovation-20pct"),
        ]
        .into_iter()
        .map(|(gain_per_mille, label)| {
            Ok(VariationSpec {
                intervention: HaarDetailDonorArrayIntervention::CenteredInnovation {
                    mask: HaarBandMask::LOW,
                    gain: HaarInnovationGain::from_per_mille(gain_per_mille)?,
                },
                label,
                bands: &LOW_BANDS,
            })
        })
        .collect(),
    }
}

fn block_frames_for_duration(rate: SampleRate, milliseconds: usize) -> Result<HaarCodeBlockFrames> {
    let scaled_frames = (rate.get() as usize)
        .checked_mul(milliseconds)
        .ok_or_else(|| Error::validation("Haar innovation block duration overflows usize"))?;
    if !scaled_frames.is_multiple_of(1_000) {
        return Err(Error::validation(format!(
            "{milliseconds} ms is not exactly representable at {} Hz",
            rate.get()
        )));
    }
    let waveform_frames = scaled_frames / 1_000;
    if !waveform_frames.is_multiple_of(DETAIL_ADAPTER_OUTPUT_STRIDE) {
        return Err(Error::validation(format!(
            "{milliseconds} ms at {} Hz does not align to the {DETAIL_ADAPTER_OUTPUT_STRIDE}-frame Haar code stride",
            rate.get()
        )));
    }
    HaarCodeBlockFrames::new(waveform_frames / DETAIL_ADAPTER_OUTPUT_STRIDE)
}

pub(super) struct DonorArrayInput {
    sequence_windows: usize,
    target: HaarDetailEvaluationCoordinate,
    donors: Vec<HaarDetailEvaluationCoordinate>,
    batches: Vec<WaveformBatch>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum DonorArrayRequest {
    Disabled,
    Enabled {
        sequence_windows: NonZeroUsize,
        variants: NonZeroUsize,
        source_index: usize,
        block_index: usize,
    },
}

impl DonorArrayRequest {
    pub(super) fn new(
        sequence_windows: Option<NonZeroUsize>,
        variants: Option<NonZeroUsize>,
        source_index: usize,
        block_index: usize,
    ) -> Result<Self> {
        match (sequence_windows, variants) {
            (None, None) => Ok(Self::Disabled),
            (Some(sequence_windows), Some(variants)) => Ok(Self::Enabled {
                sequence_windows,
                variants,
                source_index,
                block_index,
            }),
            _ => Err(Error::validation(
                "long-form donor arrays require both --donor-array-windows and --donor-array-variants",
            )),
        }
    }

    pub(super) const fn is_enabled(self) -> bool {
        matches!(self, Self::Enabled { .. })
    }
}

impl DonorArrayInput {
    pub(super) fn batches(&self) -> &[WaveformBatch] {
        &self.batches
    }
}

pub(super) fn prepare_donor_array(
    request: DonorArrayRequest,
    split: &HaarDetailFrameSplit,
    audio: &[PathBuf],
    digests: &[AudioInputDigest],
    rate: SampleRate,
    base_window_frames: usize,
) -> Result<Option<DonorArrayInput>> {
    let DonorArrayRequest::Enabled {
        sequence_windows,
        variants,
        source_index,
        block_index,
    } = request
    else {
        return Ok(None);
    };
    if variants.get() > MAX_VARIANTS {
        return Err(Error::validation(format!(
            "long-form donor arrays support at most {MAX_VARIANTS} variants"
        )));
    }
    let sequence_frames = base_window_frames
        .checked_mul(sequence_windows.get())
        .ok_or_else(|| Error::validation("long-form donor array extent overflows usize"))?;
    if !sequence_frames.is_multiple_of(DETAIL_ADAPTER_INPUT_STRIDE) {
        return Err(Error::validation(format!(
            "long-form donor array extent must be a multiple of {DETAIL_ADAPTER_INPUT_STRIDE} frames"
        )));
    }
    let block = split.evaluation_range(source_index, block_index)?;
    let interval_count = variants
        .get()
        .checked_add(1)
        .ok_or_else(|| Error::validation("long-form donor array interval count overflows"))?;
    let required_frames = sequence_frames
        .checked_mul(interval_count)
        .ok_or_else(|| Error::validation("long-form donor array coverage overflows usize"))?;
    if block.end_frame - block.start_frame < required_frames {
        return Err(Error::validation(format!(
            "evaluation block {source_index}:{block_index} has {} frames, but the long-form donor array needs {required_frames}",
            block.end_frame - block.start_frame
        )));
    }
    let path = audio
        .get(source_index)
        .ok_or_else(|| Error::validation("long-form donor array source path is missing"))?;
    let digest = digests
        .get(source_index)
        .ok_or_else(|| Error::validation("long-form donor array source digest is missing"))?;
    let source = read_authenticated_direct_audio(path, digest, rate)?;
    let mut intervals = Vec::with_capacity(interval_count);
    let mut batches = Vec::with_capacity(interval_count);
    for slot in 0..interval_count {
        let start_frame = block
            .start_frame
            .checked_add(slot.checked_mul(sequence_frames).ok_or_else(|| {
                Error::validation("long-form donor array interval offset overflows usize")
            })?)
            .ok_or_else(|| Error::validation("long-form donor array interval start overflows"))?;
        let end_frame = start_frame
            .checked_add(sequence_frames)
            .ok_or_else(|| Error::validation("long-form donor array interval end overflows"))?;
        let coordinate = HaarDetailEvaluationCoordinate {
            source_index,
            block_index,
            start_frame,
            end_frame,
        };
        let pcm = slice_pcm(&source, coordinate)?;
        batches.push(WaveformBatch::new(
            pcm.channels() as u16,
            pcm.into_samples(),
        )?);
        intervals.push(coordinate);
    }
    let target = intervals.remove(0);
    Ok(Some(DonorArrayInput {
        sequence_windows: sequence_windows.get(),
        target,
        donors: intervals,
        batches,
    }))
}

pub(super) fn evaluate_and_export_donor_array(
    input: DonorArrayInput,
    mode: HaarDetailDonorArrayMode,
    out: &Path,
    codec: &HaarDetailProbeCodec,
    originals: &[Pcm],
    carriers: &[Pcm],
    residuals: &[Pcm],
) -> Result<HaarDetailDonorArrayReport> {
    if originals.len() != input.batches.len()
        || carriers.len() != input.batches.len()
        || residuals.len() != input.batches.len()
        || originals.len() != input.donors.len() + 1
    {
        return Err(Error::validation(
            "long-form donor array frozen waveforms do not match its interval plan",
        ));
    }
    let donor_count = NonZeroUsize::new(input.donors.len())
        .expect("validated donor array has at least one donor");
    let variation_specs = variation_specs(mode, originals[0].rate())?;
    let interventions = variation_specs
        .iter()
        .map(|variation| variation.intervention)
        .collect::<Vec<_>>();
    let spec = HaarDetailDonorArrayInterventionSpec::new(&interventions, donor_count)?;
    let evaluated =
        codec.evaluate_donor_intervention_array(&residuals[0], &residuals[1..], spec)?;
    if evaluated.donor_identities().len() != donor_count.get() {
        return Err(Error::validation(
            "long-form donor array evaluator changed the donor-identity denominator",
        ));
    }
    let target_original = [originals[0].clone()];
    let target_carrier = [carriers[0].clone()];
    let target_residual = [residuals[0].clone()];
    let identity_residual = [evaluated.identity().clone()];
    let mut target_identity_reports = Vec::with_capacity(1);
    push_control(
        &mut target_identity_reports,
        "target_identity",
        "continuous target detail decoded beneath its own continuous carrier",
        &target_original,
        &target_carrier,
        &target_residual,
        &identity_residual,
    )?;
    let mut donor_identity_reports = Vec::with_capacity(1);
    push_control(
        &mut donor_identity_reports,
        "donor_identity",
        "each continuous donor detail decoded beneath its own continuous carrier",
        &originals[1..],
        &carriers[1..],
        &residuals[1..],
        evaluated.donor_identities(),
    )?;

    let donor_out = out.join("donor-array");
    fs::create_dir(&donor_out).map_err(|error| {
        if error.kind() == std::io::ErrorKind::AlreadyExists {
            Error::validation(format!(
                "long-form donor array output already exists: {}",
                donor_out.display()
            ))
        } else {
            Error::Io(error)
        }
    })?;
    let mut files = Vec::with_capacity(
        7 + donor_count.get() * (2 + variation_specs.len()) + variation_specs.len() * 2,
    );
    write_array_file(&donor_out, "target-original", &originals[0], &mut files)?;
    let target_identity = reconstruct(&carriers[0], evaluated.identity())?;
    write_array_file(&donor_out, "target-identity", &target_identity, &mut files)?;
    let donor_identities = carriers[1..]
        .iter()
        .zip(evaluated.donor_identities())
        .map(|(carrier, residual)| reconstruct(carrier, residual))
        .collect::<Result<Vec<_>>>()?;
    for (slot, (original, identity)) in originals[1..].iter().zip(&donor_identities).enumerate() {
        write_array_file(
            &donor_out,
            &format!("donor-original-{:02}", slot + 1),
            original,
            &mut files,
        )?;
        write_array_file(
            &donor_out,
            &format!("donor-identity-{:02}", slot + 1),
            identity,
            &mut files,
        )?;
    }

    let repeated_originals = vec![originals[0].clone(); input.donors.len()];
    let repeated_carriers = vec![carriers[0].clone(); input.donors.len()];
    let repeated_residuals = vec![residuals[0].clone(); input.donors.len()];
    let mut variation_reports = Vec::with_capacity(variation_specs.len());
    let mut variation_candidates = variation_specs
        .iter()
        .map(|_| Vec::with_capacity(input.donors.len()))
        .collect::<Vec<_>>();
    if evaluated.variations().len() != variation_specs.len() {
        return Err(Error::validation(
            "long-form donor array evaluator changed the requested variation count",
        ));
    }
    for (variation_index, (variation_spec, variation)) in variation_specs
        .iter()
        .zip(evaluated.variations())
        .enumerate()
    {
        if variation.intervention() != variation_spec.intervention {
            return Err(Error::validation(
                "long-form donor array evaluator changed the requested intervention order",
            ));
        }
        validate_code_distances(
            mode,
            variation.donor_code_rms_distances(),
            variation.candidate_code_rms_distances(),
            variation.candidate_code_rms_distance_floors(),
            donor_count,
        )?;
        let label = variation_spec.label;
        let mut target_relative_reports = Vec::with_capacity(1);
        push_control(
            &mut target_relative_reports,
            &format!("{label}_target_relative"),
            variation_description(variation_spec.intervention),
            &repeated_originals,
            &repeated_carriers,
            &repeated_residuals,
            variation.candidates(),
        )?;
        for (slot, residual) in variation.candidates().iter().enumerate() {
            let candidate = reconstruct(&carriers[0], residual)?;
            write_array_file(
                &donor_out,
                &format!("{label}-variant-{:02}", slot + 1),
                &candidate,
                &mut files,
            )?;
            variation_candidates[variation_index].push(candidate);
        }
        let donor_relative = named_control_report(
            &format!("{label}_donor_relative"),
            "transplanted output scored against the corresponding donor original and residual",
            &originals[1..],
            &residuals[1..],
            &variation_candidates[variation_index],
            variation.candidates(),
        )?;
        variation_reports.push(HaarDetailDonorArrayVariationReport {
            donor_bands: variation_spec.bands.to_vec(),
            intervention: intervention_report(*variation_spec),
            donor_code_rms_distances: variation.donor_code_rms_distances().to_vec(),
            candidate_code_rms_distances: variation.candidate_code_rms_distances().to_vec(),
            candidate_code_rms_distance_floors: variation
                .candidate_code_rms_distance_floors()
                .to_vec(),
            attribution: HaarDetailDonorArrayAttributionReport {
                target_relative: target_relative_reports.remove(0),
                donor_relative,
            },
        });
    }
    let target_original_array = repeated_montage(&originals[0], donor_count)?;
    let target_identity_array = repeated_montage(&target_identity, donor_count)?;
    let donor_original_array = candidate_montage(&originals[1..], donor_count)?;
    let donor_identity_array = candidate_montage(&donor_identities, donor_count)?;
    write_array_file(
        &donor_out,
        "target-original-array",
        &target_original_array,
        &mut files,
    )?;
    write_array_file(
        &donor_out,
        "target-identity-array",
        &target_identity_array,
        &mut files,
    )?;
    write_array_file(
        &donor_out,
        "donor-original-array",
        &donor_original_array,
        &mut files,
    )?;
    write_array_file(
        &donor_out,
        "donor-identity-array",
        &donor_identity_array,
        &mut files,
    )?;
    for (variation_spec, candidates) in variation_specs.iter().zip(&variation_candidates) {
        let candidate_array = candidate_montage(candidates, donor_count)?;
        write_array_file(
            &donor_out,
            &format!("{}-array", variation_spec.label),
            &candidate_array,
            &mut files,
        )?;
        let attribution = attribution_montage(&originals[0], &originals[1..], candidates)?;
        write_array_file(
            &donor_out,
            &format!("{}-target-donor-variant-montage", variation_spec.label),
            &attribution,
            &mut files,
        )?;
    }
    let montage_candidates = variation_candidates.iter().flatten().collect::<Vec<_>>();
    let montage = array_montage(&originals[0], &target_identity, &montage_candidates)?;
    write_array_file(&donor_out, "all-variants-montage", &montage, &mut files)?;

    Ok(HaarDetailDonorArrayReport {
        donor_scope: HaarDetailDonorScope::EvaluationDiagnostic,
        mode: match mode {
            HaarDetailDonorArrayMode::Compatibility => {
                HaarDetailDonorArrayModeReport::Compatibility
            }
            HaarDetailDonorArrayMode::StructuralMismatch => {
                HaarDetailDonorArrayModeReport::StructuralMismatch
            }
            HaarDetailDonorArrayMode::TargetAnchoredInnovation => {
                HaarDetailDonorArrayModeReport::TargetAnchoredInnovation
            }
            HaarDetailDonorArrayMode::ContinuousInnovation => {
                HaarDetailDonorArrayModeReport::ContinuousInnovation
            }
        },
        source_index: input.target.source_index,
        block_index: input.target.block_index,
        sequence_windows: input.sequence_windows,
        sequence_frames: input.target.end_frame - input.target.start_frame,
        target_start_frame: input.target.start_frame,
        target_end_frame: input.target.end_frame,
        donors: input
            .donors
            .into_iter()
            .enumerate()
            .map(|(slot, donor)| HaarDetailDonorArrayIntervalReport {
                slot,
                start_frame: donor.start_frame,
                end_frame: donor.end_frame,
            })
            .collect(),
        target_identity_control: target_identity_reports.remove(0),
        donor_identity_control: donor_identity_reports.remove(0),
        variations: variation_reports,
        files,
    })
}

fn validate_code_distances(
    mode: HaarDetailDonorArrayMode,
    donor_distances: &[f64],
    candidate_distances: &[f64],
    candidate_distance_floors: &[f64],
    donors: NonZeroUsize,
) -> Result<()> {
    if donor_distances.len() != donors.get()
        || candidate_distances.len() != donors.get()
        || candidate_distance_floors.len() != donors.get()
    {
        return Err(Error::validation(
            "long-form donor array evaluator changed the donor-distance denominator",
        ));
    }
    if candidate_distance_floors
        .iter()
        .any(|&floor| !floor.is_finite() || floor <= 0.0)
    {
        return Err(Error::validation(
            "Haar candidate code-distance floors must be positive and finite",
        ));
    }
    if mode != HaarDetailDonorArrayMode::Compatibility
        && (donor_distances.iter().any(|&distance| distance <= 0.0)
            || candidate_distances
                .iter()
                .zip(candidate_distance_floors)
                .any(|(&distance, &floor)| distance <= floor))
    {
        return Err(Error::validation(
            "structural Haar intervention requires every donor and candidate to differ from the target",
        ));
    }
    Ok(())
}

fn variation_description(intervention: HaarDetailDonorArrayIntervention) -> &'static str {
    match intervention {
        HaarDetailDonorArrayIntervention::BandTransplant(_) => {
            "continuous teacher-code bands transplanted from non-overlapping excerpts in the same authenticated evaluation block"
        }
        HaarDetailDonorArrayIntervention::BlockInnovation { .. } => {
            "target block means preserved while donor zero-mean fluctuations replace the selected teacher-code bands"
        }
        HaarDetailDonorArrayIntervention::CenteredInnovation { .. } => {
            "complete target teacher-code bands plus one bounded passage-centered continuous donor trajectory"
        }
    }
}

fn intervention_report(spec: VariationSpec) -> HaarDetailDonorArrayInterventionReport {
    match spec.intervention {
        HaarDetailDonorArrayIntervention::BandTransplant(_) => {
            HaarDetailDonorArrayInterventionReport::BandTransplant
        }
        HaarDetailDonorArrayIntervention::BlockInnovation { block_frames, .. } => {
            HaarDetailDonorArrayInterventionReport::BlockInnovation {
                block_code_frames: block_frames.get(),
                block_waveform_frames: block_frames.get() * DETAIL_ADAPTER_OUTPUT_STRIDE,
            }
        }
        HaarDetailDonorArrayIntervention::CenteredInnovation { gain, .. } => {
            HaarDetailDonorArrayInterventionReport::CenteredInnovation {
                gain_per_mille: gain.per_mille(),
            }
        }
    }
}

#[cfg(test)]
mod tests;
