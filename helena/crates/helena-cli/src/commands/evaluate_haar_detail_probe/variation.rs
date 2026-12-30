use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;

use helena::{Error, Pcm, Result, SampleRate};
use helena_dsp::HaarBand;
use helena_infer::{HaarDetailDonorPair, HaarDetailDonorVariation, HaarDetailProbeCodec};
use helena_model::HaarBandMask;

use crate::commands::haar_detail_preview::{DonorLagPreviewData, DonorLagSweepEvaluation};
use crate::commands::haar_detail_split::HaarDetailEvaluationCoordinate;
use crate::reports::{
    HaarDetailBandTransplantReport, HaarDetailDonorLagReport, HaarDetailDonorPairReport,
    HaarDetailDonorScope,
};

const MAX_DONOR_LAGS: usize = 4;
const MAX_DONOR_LAG_WINDOWS: usize = 16;

pub(super) struct DonorBandSpec {
    pub(super) name: &'static str,
    pub(super) mask: HaarBandMask,
    pub(super) bands: &'static [HaarBand],
    preview: Option<DonorPreviewBand>,
}

#[derive(Clone, Copy)]
enum DonorPreviewBand {
    High,
    HighMidHigh,
}

pub(super) struct DonorLagPlan {
    lag_windows: usize,
    distance_frames: usize,
    pairs: Vec<HaarDetailDonorPair>,
}

pub(super) struct DonorLagSweepSpec<'a> {
    pub(super) coordinates: &'a [HaarDetailEvaluationCoordinate],
    pub(super) source_count: usize,
    pub(super) lags: &'a [NonZeroUsize],
    pub(super) rate: SampleRate,
    pub(super) originals: &'a [Pcm],
    pub(super) carriers: &'a [Pcm],
    pub(super) target_residuals: &'a [Pcm],
    pub(super) identity_residuals: &'a [Pcm],
    pub(super) zero_residuals: &'a [Pcm],
}

impl DonorLagPlan {
    pub(super) const fn lag_windows(&self) -> usize {
        self.lag_windows
    }

    pub(super) const fn distance_frames(&self) -> usize {
        self.distance_frames
    }

    pub(super) fn pairs(&self) -> &[HaarDetailDonorPair] {
        &self.pairs
    }
}

pub(super) fn donor_band_specs() -> [DonorBandSpec; 7] {
    const LOW: &[HaarBand] = &[HaarBand::Low];
    const LOW_MID: &[HaarBand] = &[HaarBand::LowMid];
    const HIGH_MID: &[HaarBand] = &[HaarBand::HighMid];
    const HIGH: &[HaarBand] = &[HaarBand::High];
    const HIGH_TWO: &[HaarBand] = &[HaarBand::HighMid, HaarBand::High];
    const HIGH_THREE: &[HaarBand] = &[HaarBand::LowMid, HaarBand::HighMid, HaarBand::High];
    const ALL: &[HaarBand] = &[
        HaarBand::Low,
        HaarBand::LowMid,
        HaarBand::HighMid,
        HaarBand::High,
    ];

    [
        DonorBandSpec {
            name: "donor_low",
            mask: HaarBandMask::LOW,
            bands: LOW,
            preview: None,
        },
        DonorBandSpec {
            name: "donor_low_mid",
            mask: HaarBandMask::LOW_MID,
            bands: LOW_MID,
            preview: None,
        },
        DonorBandSpec {
            name: "donor_high_mid",
            mask: HaarBandMask::HIGH_MID,
            bands: HIGH_MID,
            preview: None,
        },
        DonorBandSpec {
            name: "donor_high",
            mask: HaarBandMask::HIGH,
            bands: HIGH,
            preview: Some(DonorPreviewBand::High),
        },
        DonorBandSpec {
            name: "donor_high_mid_high",
            mask: HaarBandMask::HIGH_MID.union(HaarBandMask::HIGH),
            bands: HIGH_TWO,
            preview: Some(DonorPreviewBand::HighMidHigh),
        },
        DonorBandSpec {
            name: "donor_low_mid_high_mid_high",
            mask: HaarBandMask::LOW_MID
                .union(HaarBandMask::HIGH_MID)
                .union(HaarBandMask::HIGH),
            bands: HIGH_THREE,
            preview: None,
        },
        DonorBandSpec {
            name: "donor_all",
            mask: HaarBandMask::ALL,
            bands: ALL,
            preview: None,
        },
    ]
}

pub(super) fn validate_requested_lags(lags: &[NonZeroUsize]) -> Result<()> {
    if lags.len() > MAX_DONOR_LAGS {
        return Err(Error::validation(format!(
            "Haar detail donor sweep supports at most {MAX_DONOR_LAGS} lags"
        )));
    }
    let mut unique = BTreeSet::new();
    for lag in lags {
        if lag.get() > MAX_DONOR_LAG_WINDOWS {
            return Err(Error::validation(format!(
                "Haar detail donor lag supports at most {MAX_DONOR_LAG_WINDOWS} windows"
            )));
        }
        if !unique.insert(lag.get()) {
            return Err(Error::validation(format!(
                "Haar detail donor lag {} is duplicated",
                lag.get()
            )));
        }
    }
    Ok(())
}

pub(super) fn donor_lag_plans(
    coordinates: &[HaarDetailEvaluationCoordinate],
    source_count: usize,
    lags: &[NonZeroUsize],
) -> Result<Vec<DonorLagPlan>> {
    validate_requested_lags(lags)?;
    let mut groups = BTreeMap::<(usize, usize), Vec<usize>>::new();
    for (index, coordinate) in coordinates.iter().enumerate() {
        groups
            .entry((coordinate.source_index, coordinate.block_index))
            .or_default()
            .push(index);
    }
    for indices in groups.values_mut() {
        indices.sort_unstable_by_key(|&index| coordinates[index].start_frame);
    }
    for source in 0..source_count {
        if !groups.keys().any(|&(candidate, _)| candidate == source) {
            return Err(Error::validation(format!(
                "Haar detail donor sweep has no windows for source {source}"
            )));
        }
    }

    lags.iter()
        .map(|lag| build_lag_plan(coordinates, &groups, lag.get()))
        .collect()
}

pub(super) fn evaluate_donor_lag_sweep(
    codec: &HaarDetailProbeCodec,
    spec: DonorLagSweepSpec<'_>,
) -> Result<DonorLagSweepEvaluation> {
    if spec.lags.is_empty() {
        return Ok(DonorLagSweepEvaluation {
            reports: Vec::new(),
            previews: Vec::new(),
        });
    }
    let plans = donor_lag_plans(spec.coordinates, spec.source_count, spec.lags)?;
    let band_specs = donor_band_specs();
    let variations = plans
        .iter()
        .flat_map(|plan| {
            band_specs
                .iter()
                .map(|spec| HaarDetailDonorVariation::new(spec.mask, plan.pairs().to_vec()))
        })
        .collect::<Result<Vec<_>>>()?;
    let evaluated = codec.evaluate_donor_variations(spec.target_residuals, &variations)?;
    if evaluated.variations().len() != variations.len() {
        return Err(Error::validation(
            "Haar detail donor evaluator returned the wrong variation count",
        ));
    }

    let mut decoded = evaluated.into_variations().into_iter();
    let mut reports = Vec::with_capacity(plans.len());
    let mut previews = Vec::with_capacity(plans.len());
    for plan in &plans {
        let selected_originals = select_targets(spec.originals, plan.pairs())?;
        let selected_carriers = select_targets(spec.carriers, plan.pairs())?;
        let selected_targets = select_targets(spec.target_residuals, plan.pairs())?;
        let selected_identity = select_targets(spec.identity_residuals, plan.pairs())?;
        let selected_zero = select_targets(spec.zero_residuals, plan.pairs())?;
        let identity_control = matched_control(
            "identity_same_denominator",
            "target-window teacher code on the exact fixed-lag pair denominator",
            &selected_originals,
            &selected_carriers,
            &selected_targets,
            &selected_identity,
        )?;
        let zero_control = matched_control(
            "zero_same_denominator",
            "all teacher-code bands zeroed on the exact fixed-lag pair denominator",
            &selected_originals,
            &selected_carriers,
            &selected_targets,
            &selected_zero,
        )?;
        let mut donor_high_residuals = None;
        let mut donor_high_mid_high_residuals = None;
        let band_transplants = band_specs
                .iter()
                .map(|spec| {
                    let residuals = decoded.next().ok_or_else(|| {
                        Error::validation("Haar detail donor evaluator omitted a variation")
                    })?;
                    let mut controls = Vec::with_capacity(1);
                    super::push_control(
                        &mut controls,
                        spec.name,
                        "selected teacher-code bands transplanted from a fixed-lag window in the same source and evaluation block",
                        &selected_originals,
                        &selected_carriers,
                        &selected_targets,
                        &residuals,
                    )?;
                    match spec.preview {
                        Some(DonorPreviewBand::High) => donor_high_residuals = Some(residuals),
                        Some(DonorPreviewBand::HighMidHigh) => {
                            donor_high_mid_high_residuals = Some(residuals);
                        }
                        None => {}
                    }
                    Ok(HaarDetailBandTransplantReport {
                        donor_bands: spec.bands.to_vec(),
                        control: controls
                            .pop()
                            .expect("one donor control was just appended"),
                    })
                })
                .collect::<Result<Vec<_>>>()?;
        reports.push(HaarDetailDonorLagReport {
            donor_scope: HaarDetailDonorScope::EvaluationDiagnostic,
            lag_windows: plan.lag_windows(),
            distance_frames: plan.distance_frames(),
            distance_seconds: plan.distance_frames() as f64 / f64::from(spec.rate.get()),
            pairs: donor_pair_reports(spec.coordinates, plan.pairs()),
            identity_control,
            zero_control,
            band_transplants,
        });
        previews.push(DonorLagPreviewData {
            lag_windows: plan.lag_windows(),
            distance_frames: plan.distance_frames(),
            pairs: plan.pairs().to_vec(),
            donor_high_residuals: donor_high_residuals.ok_or_else(|| {
                Error::validation("Haar detail donor evaluation omitted high-band previews")
            })?,
            donor_high_mid_high_residuals: donor_high_mid_high_residuals.ok_or_else(|| {
                Error::validation(
                    "Haar detail donor evaluation omitted high-mid-plus-high previews",
                )
            })?,
        });
    }
    if decoded.next().is_some() {
        return Err(Error::validation(
            "Haar detail donor evaluator returned excess variations",
        ));
    }
    Ok(DonorLagSweepEvaluation { reports, previews })
}

fn matched_control(
    name: &str,
    definition: &str,
    originals: &[Pcm],
    carriers: &[Pcm],
    target_residuals: &[Pcm],
    predicted_residuals: &[Pcm],
) -> Result<crate::reports::ResidualProbeControlReport> {
    let mut controls = Vec::with_capacity(1);
    super::push_control(
        &mut controls,
        name,
        definition,
        originals,
        carriers,
        target_residuals,
        predicted_residuals,
    )?;
    Ok(controls
        .pop()
        .expect("one matched control was just appended"))
}

fn build_lag_plan(
    coordinates: &[HaarDetailEvaluationCoordinate],
    groups: &BTreeMap<(usize, usize), Vec<usize>>,
    lag_windows: usize,
) -> Result<DonorLagPlan> {
    let mut distance_frames = None;
    let mut pairs = Vec::new();
    for (&(source, block), indices) in groups {
        if indices.len() <= lag_windows {
            return Err(Error::validation(format!(
                "Haar detail donor lag {lag_windows} needs more selected windows in source {source} block {block}"
            )));
        }
        for pair in indices.windows(lag_windows + 1) {
            let lower = pair[0];
            let upper = pair[lag_windows];
            let distance = coordinates[upper]
                .start_frame
                .checked_sub(coordinates[lower].start_frame)
                .ok_or_else(|| Error::validation("sorted donor coordinates regressed"))?;
            if distance == 0 || distance_frames.is_some_and(|expected| expected != distance) {
                return Err(Error::validation(
                    "Haar detail donor lag does not map to one fixed frame distance",
                ));
            }
            distance_frames = Some(distance);
            pairs.push(HaarDetailDonorPair::new(lower, upper)?);
            pairs.push(HaarDetailDonorPair::new(upper, lower)?);
        }
    }
    Ok(DonorLagPlan {
        lag_windows,
        distance_frames: distance_frames
            .ok_or_else(|| Error::validation("Haar detail donor lag produced no pairs"))?,
        pairs,
    })
}

pub(super) fn donor_pair_reports(
    coordinates: &[HaarDetailEvaluationCoordinate],
    pairs: &[HaarDetailDonorPair],
) -> Vec<HaarDetailDonorPairReport> {
    pairs
        .iter()
        .map(|pair| {
            let target = coordinates[pair.target()];
            let donor = coordinates[pair.donor()];
            HaarDetailDonorPairReport {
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
            }
        })
        .collect()
}

pub(super) fn select_targets(values: &[Pcm], pairs: &[HaarDetailDonorPair]) -> Result<Vec<Pcm>> {
    pairs
        .iter()
        .map(|pair| {
            values
                .get(pair.target())
                .cloned()
                .ok_or_else(|| Error::validation("Haar detail donor target index is out of range"))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn coordinate(
        source: usize,
        block: usize,
        start_frame: usize,
    ) -> HaarDetailEvaluationCoordinate {
        HaarDetailEvaluationCoordinate {
            source_index: source,
            block_index: block,
            start_frame,
            end_frame: start_frame + 5,
        }
    }

    #[test]
    fn lag_plan_is_symmetric_fixed_distance_and_block_local() {
        let coordinates = [
            coordinate(0, 0, 0),
            coordinate(0, 0, 10),
            coordinate(0, 0, 20),
            coordinate(1, 0, 100),
            coordinate(1, 0, 110),
            coordinate(1, 0, 120),
        ];
        let plans = donor_lag_plans(&coordinates, 2, &[NonZeroUsize::new(2).unwrap()]).unwrap();
        let plan = &plans[0];

        assert_eq!(plan.distance_frames(), 20);
        assert_eq!(plan.pairs().len(), 4);
        for pair in plan.pairs() {
            assert_eq!(
                coordinates[pair.target()].source_index,
                coordinates[pair.donor()].source_index
            );
            assert_eq!(
                coordinates[pair.target()].block_index,
                coordinates[pair.donor()].block_index
            );
            assert_eq!(
                coordinates[pair.target()]
                    .start_frame
                    .abs_diff(coordinates[pair.donor()].start_frame),
                20
            );
        }
    }

    #[test]
    fn lag_validation_rejects_duplicates_and_underfilled_blocks() {
        let duplicate = [NonZeroUsize::new(1).unwrap(), NonZeroUsize::new(1).unwrap()];
        assert!(validate_requested_lags(&duplicate).is_err());
        let coordinates = [coordinate(0, 0, 0), coordinate(0, 0, 10)];
        assert!(donor_lag_plans(&coordinates, 1, &[NonZeroUsize::new(2).unwrap()]).is_err());
    }

    #[test]
    fn target_selection_preserves_pair_order_and_duplicate_multiplicity() {
        let rate = helena::SampleRate::try_from(8_000).unwrap();
        let values = [0.0, 1.0, 2.0]
            .into_iter()
            .map(|value| Pcm::new(rate, helena::ChannelLayout::Mono, vec![value; 4]).unwrap())
            .collect::<Vec<_>>();
        let pairs = [
            HaarDetailDonorPair::new(2, 0).unwrap(),
            HaarDetailDonorPair::new(0, 2).unwrap(),
            HaarDetailDonorPair::new(2, 1).unwrap(),
        ];

        let selected = select_targets(&values, &pairs).unwrap();

        assert_eq!(
            selected
                .iter()
                .map(|pcm| pcm.samples()[0])
                .collect::<Vec<_>>(),
            vec![2.0, 0.0, 2.0]
        );
    }
}
