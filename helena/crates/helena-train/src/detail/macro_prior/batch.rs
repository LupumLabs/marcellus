use std::sync::Arc;

use burn::prelude::*;
use helena::{Error, Result};
use helena_dsp::{HAAR_BANDS, HaarBand, HaarNormalization, HaarNormalizationFingerprint};
use helena_model::{
    BandCodeSet, BandSignalSet, HaarDetailProbeConfig, HaarMacroAttentionConfig,
    HaarMacroPriorConfig, HaarMacroPriorSource, HaarMacroPriorSourceIdentity,
    HaarMacroStochasticPhysicalSupport, HaarPhysicalGainBounds, HighBand, HighMidBand, LowBand,
    LowMidBand, OwnedBandTensor,
};

use super::{HaarMacroAttentionBatch, HaarMacroPriorPrefixTokens, HaarMacroPriorTargetTokens};
use crate::trainer::{PoolMetrics, TrainingBatchSource};

/// Capability-free disjoint prefix/target view over immutable frozen codes.
#[derive(Clone, Debug)]
pub struct HaarMacroPriorBatch {
    pub(super) channels: usize,
    pub(super) prefix_tokens: HaarMacroPriorPrefixTokens,
    pub(super) normalization: HaarNormalizationFingerprint,
    pub(super) source_identity: HaarMacroPriorSourceIdentity,
    pub(super) storage: HaarMacroPriorStorage,
    pub(super) source: Option<TrainingBatchSource>,
}

#[derive(Clone, Debug)]
pub(super) enum HaarMacroPriorStorage {
    Compact(Box<HaarMacroPriorCompactStorage>),
    Shared {
        codes: Arc<[Vec<f32>; HAAR_BANDS]>,
        physical: Arc<[Vec<f32>; HAAR_BANDS]>,
        total_code_frames: usize,
        total_physical_frames: usize,
    },
}

#[derive(Clone, Debug)]
pub(super) struct HaarMacroPriorCompactStorage {
    pub(super) prefix: [Vec<f32>; HAAR_BANDS],
    pub(super) target_codes: [Vec<f32>; HAAR_BANDS],
    pub(super) target_physical: [Vec<f32>; HAAR_BANDS],
}

pub(super) struct HaarMacroPriorTensors {
    pub(super) prefix: BandCodeSet,
    pub(super) target_codes: BandCodeSet,
    pub(super) target_physical: BandSignalSet,
}

impl HaarMacroPriorBatch {
    /// Independent waveform-channel lanes.
    pub const fn channels(&self) -> usize {
        self.channels
    }

    /// Complete tokens visible to the causal context.
    pub const fn prefix_tokens(&self) -> HaarMacroPriorPrefixTokens {
        self.prefix_tokens
    }

    /// Haar normalization shared by the prefix and target codes.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    /// Exact attention checkpoint used to define the context state.
    pub const fn source_identity(&self) -> HaarMacroPriorSourceIdentity {
        self.source_identity
    }

    pub(crate) fn validate_physical_gain_bounds(
        &self,
        normalization: &HaarNormalization,
        bounds: &HaarPhysicalGainBounds,
    ) -> Result<()> {
        let fingerprint = normalization.fingerprint();
        if self.normalization != fingerprint || bounds.normalization() != fingerprint {
            return Err(Error::validation(
                "macro prior physical gain bounds and target normalization differ",
            ));
        }
        for band in [
            HaarBand::Low,
            HaarBand::LowMid,
            HaarBand::HighMid,
            HaarBand::High,
        ] {
            bounds.validate_target_rms(band, self.target_physical_rms(band, normalization)?)?;
        }
        Ok(())
    }

    pub(crate) fn validate_stochastic_physical_target(
        &self,
        normalization: &HaarNormalization,
        support: HaarMacroStochasticPhysicalSupport,
    ) -> Result<()> {
        self.try_for_each_stochastic_physical_target(
            normalization,
            |band, lane, frame, value| {
                if value.is_finite() && value.abs() < support.limit() {
                    return Ok(());
                }
                Err(Error::validation(format!(
                    "macro prior stochastic physical target {band:?} lane {lane} frame {frame} must be finite and strictly inside (-{}, {}), got {value}",
                    support.limit(),
                    support.limit(),
                )))
            },
        )
    }

    pub(crate) fn try_for_each_stochastic_physical_target(
        &self,
        normalization: &HaarNormalization,
        mut visit: impl FnMut(HaarBand, usize, usize, f32) -> Result<()>,
    ) -> Result<()> {
        if self.normalization != normalization.fingerprint() {
            return Err(Error::validation(
                "macro prior stochastic physical target and normalization differ",
            ));
        }
        let frames = physical_frames_per_token();
        let shared_start = self
            .prefix_tokens
            .get()
            .checked_mul(frames)
            .ok_or_else(|| {
                Error::validation("macro prior physical target offset overflows usize")
            })?;
        for band in [
            HaarBand::Low,
            HaarBand::LowMid,
            HaarBand::HighMid,
            HaarBand::High,
        ] {
            let (values, total_frames, start) = match &self.storage {
                HaarMacroPriorStorage::Compact(compact) => {
                    (&compact.target_physical[band.index()][..], frames, 0)
                }
                HaarMacroPriorStorage::Shared {
                    physical,
                    total_physical_frames,
                    ..
                } => (
                    &physical[band.index()][..],
                    *total_physical_frames,
                    shared_start,
                ),
            };
            let expected = self.channels.checked_mul(total_frames).ok_or_else(|| {
                Error::validation("macro prior physical target shape overflows usize")
            })?;
            let end = start.checked_add(frames).ok_or_else(|| {
                Error::validation("macro prior physical target extent overflows usize")
            })?;
            if values.len() != expected || end > total_frames {
                return Err(Error::shape(
                    vec![self.channels, total_frames],
                    vec![values.len(), start, frames],
                ));
            }
            for lane in 0..self.channels {
                let lane_start = lane * total_frames + start;
                for (frame, value) in values[lane_start..lane_start + frames]
                    .iter()
                    .copied()
                    .enumerate()
                {
                    visit(band, lane, frame, value)?;
                }
            }
        }
        Ok(())
    }

    fn target_physical_rms(
        &self,
        band: HaarBand,
        normalization: &HaarNormalization,
    ) -> Result<f64> {
        let frames = physical_frames_per_token();
        let (values, total_frames, start) = match &self.storage {
            HaarMacroPriorStorage::Compact(compact) => {
                (&compact.target_physical[band.index()][..], frames, 0)
            }
            HaarMacroPriorStorage::Shared {
                physical,
                total_physical_frames,
                ..
            } => (
                &physical[band.index()][..],
                *total_physical_frames,
                self.prefix_tokens.get() * frames,
            ),
        };
        normalized_token_physical_rms(
            values,
            self.channels,
            total_frames,
            start,
            frames,
            normalization.band(band).mean(),
            normalization.band(band).scale(),
        )
    }

    pub(super) fn tensors(&self, device: &Device) -> Result<HaarMacroPriorTensors> {
        let probe = HaarDetailProbeConfig::four_channel_v1();
        let prefix_frames = self.prefix_tokens.get() * code_frames_per_token();
        let prefix_shape = [self.channels, probe.code_channels(), prefix_frames];
        let target_code_shape = [
            self.channels,
            probe.code_channels(),
            code_frames_per_token(),
        ];
        let target_physical_shape = [self.channels, 1, physical_frames_per_token()];
        let (prefix_values, target_code_values, target_physical_values) = match &self.storage {
            HaarMacroPriorStorage::Compact(compact) => {
                let HaarMacroPriorCompactStorage {
                    prefix,
                    target_codes,
                    target_physical,
                } = compact.as_ref();
                (
                    try_clone_bands(prefix)?,
                    try_clone_bands(target_codes)?,
                    try_clone_bands(target_physical)?,
                )
            }
            HaarMacroPriorStorage::Shared {
                codes,
                physical,
                total_code_frames,
                total_physical_frames,
            } => {
                let code_lanes = self.channels * probe.code_channels();
                (
                    copy_bands(codes, code_lanes, *total_code_frames, 0, prefix_frames)?,
                    copy_bands(
                        codes,
                        code_lanes,
                        *total_code_frames,
                        prefix_frames,
                        code_frames_per_token(),
                    )?,
                    copy_bands(
                        physical,
                        self.channels,
                        *total_physical_frames,
                        self.prefix_tokens.get() * physical_frames_per_token(),
                        physical_frames_per_token(),
                    )?,
                )
            }
        };
        let tensor = |values: Vec<f32>, shape| {
            Tensor::<3>::from_data(TensorData::new(values, shape), device)
        };
        let [prefix_low, prefix_low_mid, prefix_high_mid, prefix_high] = prefix_values;
        let prefix = BandCodeSet::from_bands(
            probe,
            self.prefix_tokens.get() * token_waveform_samples(),
            self.normalization,
            OwnedBandTensor::<LowBand>::new(tensor(prefix_low, prefix_shape)),
            OwnedBandTensor::<LowMidBand>::new(tensor(prefix_low_mid, prefix_shape)),
            OwnedBandTensor::<HighMidBand>::new(tensor(prefix_high_mid, prefix_shape)),
            OwnedBandTensor::<HighBand>::new(tensor(prefix_high, prefix_shape)),
        )?;
        let [target_low, target_low_mid, target_high_mid, target_high] = target_code_values;
        let target_codes = BandCodeSet::from_bands(
            probe,
            token_waveform_samples(),
            self.normalization,
            OwnedBandTensor::<LowBand>::new(tensor(target_low, target_code_shape)),
            OwnedBandTensor::<LowMidBand>::new(tensor(target_low_mid, target_code_shape)),
            OwnedBandTensor::<HighMidBand>::new(tensor(target_high_mid, target_code_shape)),
            OwnedBandTensor::<HighBand>::new(tensor(target_high, target_code_shape)),
        )?;
        let [target_low, target_low_mid, target_high_mid, target_high] = target_physical_values;
        let target_physical = BandSignalSet::new(
            token_waveform_samples(),
            self.normalization,
            OwnedBandTensor::<LowBand>::new(tensor(target_low, target_physical_shape)),
            OwnedBandTensor::<LowMidBand>::new(tensor(target_low_mid, target_physical_shape)),
            OwnedBandTensor::<HighMidBand>::new(tensor(target_high_mid, target_physical_shape)),
            OwnedBandTensor::<HighBand>::new(tensor(target_high, target_physical_shape)),
        )?;
        Ok(HaarMacroPriorTensors {
            prefix,
            target_codes,
            target_physical,
        })
    }
}

pub(super) fn normalized_token_physical_rms(
    values: &[f32],
    lanes: usize,
    total_frames: usize,
    start: usize,
    frames: usize,
    mean: f64,
    scale: f64,
) -> Result<f64> {
    let expected = lanes
        .checked_mul(total_frames)
        .ok_or_else(|| Error::validation("physical Haar target shape overflows usize"))?;
    let end = start
        .checked_add(frames)
        .ok_or_else(|| Error::validation("physical Haar target slice overflows usize"))?;
    if values.len() != expected || end > total_frames {
        return Err(Error::shape(
            vec![lanes, total_frames],
            vec![values.len(), start, frames],
        ));
    }
    let count = lanes
        .checked_mul(frames)
        .ok_or_else(|| Error::validation("physical Haar target count overflows usize"))?;
    if count == 0 {
        return Err(Error::validation(
            "physical Haar target RMS needs positive lanes and frames",
        ));
    }
    let mut squared_sum = 0.0;
    for lane in 0..lanes {
        let lane_start = lane * total_frames + start;
        for &normalized in &values[lane_start..lane_start + frames] {
            let physical = f64::from(normalized).mul_add(scale, mean);
            squared_sum = physical.mul_add(physical, squared_sum);
        }
    }
    let rms = (squared_sum / count as f64).sqrt();
    if !rms.is_finite() {
        return Err(Error::validation("physical Haar target RMS must be finite"));
    }
    Ok(rms)
}

impl PoolMetrics for HaarMacroPriorBatch {
    fn batch_source(&self) -> Option<TrainingBatchSource> {
        self.source
    }
}

/// Select one next-token likelihood example from frozen teacher codes.
pub fn freeze_haar_macro_prior_batch(
    batch: &HaarMacroAttentionBatch,
    source: &HaarMacroPriorSource,
    prefix_tokens: HaarMacroPriorPrefixTokens,
) -> Result<HaarMacroPriorBatch> {
    validate_prior_source(batch, source)?;
    validate_prior_prefix(batch, prefix_tokens)?;
    let probe = HaarDetailProbeConfig::four_channel_v1();
    let lanes = batch
        .channels()
        .checked_mul(probe.code_channels())
        .ok_or_else(|| Error::validation("macro prior code lanes overflow usize"))?;
    let prefix_frames = prefix_tokens.get() * code_frames_per_token();
    Ok(HaarMacroPriorBatch {
        channels: batch.channels(),
        prefix_tokens,
        normalization: batch.normalization(),
        source_identity: source.identity()?,
        storage: HaarMacroPriorStorage::Compact(Box::new(HaarMacroPriorCompactStorage {
            prefix: copy_bands(
                batch.code_values(),
                lanes,
                batch.code_frames(),
                0,
                prefix_frames,
            )?,
            target_codes: copy_bands(
                batch.code_values(),
                lanes,
                batch.code_frames(),
                prefix_frames,
                code_frames_per_token(),
            )?,
            target_physical: copy_bands(
                batch.target_values(),
                batch.channels(),
                batch.waveform_samples() / helena_dsp::HAAR_DECIMATION,
                prefix_tokens.get() * physical_frames_per_token(),
                physical_frames_per_token(),
            )?,
        })),
        source: batch.batch_source(),
    })
}

/// Expand a trailing suffix into source-bound teacher-forced next-token views.
pub fn freeze_haar_macro_prior_suffix(
    batch: &HaarMacroAttentionBatch,
    source: &HaarMacroPriorSource,
    target_tokens: HaarMacroPriorTargetTokens,
) -> Result<Vec<HaarMacroPriorBatch>> {
    validate_prior_source(batch, source)?;
    if target_tokens.get() >= batch.tokens() {
        return Err(Error::validation(format!(
            "macro prior suffix of {} tokens leaves no causal prefix in a {}-token batch",
            target_tokens.get(),
            batch.tokens()
        )));
    }
    let first_prefix = batch.tokens() - target_tokens.get();
    for tokens in first_prefix..batch.tokens() {
        HaarMacroPriorConfig::default().validate_prefix_extent(batch.channels(), tokens)?;
    }
    let codes = Arc::new(try_clone_bands(batch.code_values())?);
    let physical = Arc::new(try_clone_bands(batch.target_values())?);
    let mut batches = Vec::new();
    batches
        .try_reserve_exact(target_tokens.get())
        .map_err(|error| {
            Error::validation(format!("cannot allocate macro prior suffix views: {error}"))
        })?;
    for tokens in first_prefix..batch.tokens() {
        batches.push(prior_batch_from_shared(
            batch,
            source,
            HaarMacroPriorPrefixTokens(tokens),
            Arc::clone(&codes),
            Arc::clone(&physical),
        )?);
    }
    Ok(batches)
}

fn validate_prior_source(
    batch: &HaarMacroAttentionBatch,
    source: &HaarMacroPriorSource,
) -> Result<()> {
    let attention = source.attention();
    if batch.source_identity() != attention.source.identity()?
        || batch.normalization() != attention.source.probe().normalization.fingerprint()
    {
        return Err(Error::validation(
            "macro prior batch does not match its attention checkpoint source",
        ));
    }
    Ok(())
}

fn validate_prior_prefix(
    batch: &HaarMacroAttentionBatch,
    prefix_tokens: HaarMacroPriorPrefixTokens,
) -> Result<()> {
    if prefix_tokens.get() >= batch.tokens() {
        return Err(Error::validation(format!(
            "macro prior prefix of {} tokens has no following target in a {}-token batch",
            prefix_tokens.get(),
            batch.tokens()
        )));
    }
    HaarMacroPriorConfig::default()
        .validate_prefix_extent(batch.channels(), prefix_tokens.get())?;
    Ok(())
}

fn prior_batch_from_shared(
    batch: &HaarMacroAttentionBatch,
    source: &HaarMacroPriorSource,
    prefix_tokens: HaarMacroPriorPrefixTokens,
    codes: Arc<[Vec<f32>; HAAR_BANDS]>,
    physical: Arc<[Vec<f32>; HAAR_BANDS]>,
) -> Result<HaarMacroPriorBatch> {
    Ok(HaarMacroPriorBatch {
        channels: batch.channels(),
        prefix_tokens,
        normalization: batch.normalization(),
        source_identity: source.identity()?,
        storage: HaarMacroPriorStorage::Shared {
            codes,
            physical,
            total_code_frames: batch.code_frames(),
            total_physical_frames: batch.waveform_samples() / helena_dsp::HAAR_DECIMATION,
        },
        source: batch.batch_source(),
    })
}

fn copy_bands(
    values: &[Vec<f32>; HAAR_BANDS],
    lanes: usize,
    total_frames: usize,
    start: usize,
    frames: usize,
) -> Result<[Vec<f32>; HAAR_BANDS]> {
    Ok([
        copy_frames(&values[0], lanes, total_frames, start, frames)?,
        copy_frames(&values[1], lanes, total_frames, start, frames)?,
        copy_frames(&values[2], lanes, total_frames, start, frames)?,
        copy_frames(&values[3], lanes, total_frames, start, frames)?,
    ])
}

fn try_clone_bands(values: &[Vec<f32>; HAAR_BANDS]) -> Result<[Vec<f32>; HAAR_BANDS]> {
    Ok([
        try_clone_values(&values[0])?,
        try_clone_values(&values[1])?,
        try_clone_values(&values[2])?,
        try_clone_values(&values[3])?,
    ])
}

fn try_clone_values(values: &[f32]) -> Result<Vec<f32>> {
    let mut cloned = Vec::new();
    cloned.try_reserve_exact(values.len()).map_err(|error| {
        Error::validation(format!("cannot allocate macro prior codes: {error}"))
    })?;
    cloned.extend_from_slice(values);
    Ok(cloned)
}

fn copy_frames(
    values: &[f32],
    lanes: usize,
    total_frames: usize,
    start: usize,
    frames: usize,
) -> Result<Vec<f32>> {
    let end = start
        .checked_add(frames)
        .filter(|end| *end <= total_frames)
        .ok_or_else(|| Error::validation("macro prior code slice exceeds its source"))?;
    let expected = lanes
        .checked_mul(total_frames)
        .ok_or_else(|| Error::validation("macro prior source shape overflows usize"))?;
    if values.len() != expected {
        return Err(Error::shape(vec![lanes, total_frames], vec![values.len()]));
    }
    let output_values = lanes
        .checked_mul(frames)
        .ok_or_else(|| Error::validation("macro prior slice shape overflows usize"))?;
    let mut output = Vec::new();
    output.try_reserve_exact(output_values).map_err(|error| {
        Error::validation(format!("cannot allocate macro prior code slice: {error}"))
    })?;
    for lane in values.chunks_exact(total_frames) {
        output.extend_from_slice(&lane[start..end]);
    }
    Ok(output)
}

pub(super) fn code_frames_per_token() -> usize {
    HaarMacroAttentionConfig::default().code_frames_per_token()
}

pub(super) fn token_waveform_samples() -> usize {
    HaarMacroAttentionConfig::default().token_waveform_samples()
}

pub(super) fn physical_frames_per_token() -> usize {
    token_waveform_samples() / helena_dsp::HAAR_DECIMATION
}
