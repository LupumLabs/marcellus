use burn::optim::{AdamConfig, GradientsParams};
use burn::prelude::*;
use helena::{Error, Result};
use helena_dsp::{HAAR_BANDS, HAAR_DECIMATION, HaarNormalizationFingerprint};
use helena_model::{
    BandCodeSet, BandSignalSet, HaarDetailProbeConfig, HaarMacroAttention,
    HaarMacroAttentionConfig, HaarMacroAttentionDecoder, HaarMacroAttentionSourceIdentity,
    HaarMacroAttentionTeacher, HighBand, HighMidBand, LowBand, LowMidBand, OwnedBandTensor,
};
use serde::{Deserialize, Serialize};

use super::{HaarDetailProbeBatch, l1, synthesize};
use crate::trainer::{
    LearningRate, PoolMetrics, SteppableModule, SynchronizedTrainStep, TrainStep, TrainStepMetrics,
    TrainingBatchSource, synchronize_backend,
};

/// Metric name for suffix-only normalized band reconstruction.
pub const HAAR_MACRO_ATTENTION_BAND_L1_LOSS: &str = "haar_macro_attention.band_l1_loss";
/// Metric name for suffix-only signed waveform reconstruction.
pub const HAAR_MACRO_ATTENTION_WAVEFORM_L1_LOSS: &str = "haar_macro_attention.waveform_l1_loss";

const BAND_METRICS: [&str; HAAR_BANDS] = [
    "haar_macro_attention.low_l1_loss",
    "haar_macro_attention.low_mid_l1_loss",
    "haar_macro_attention.high_mid_l1_loss",
    "haar_macro_attention.high_l1_loss",
];

pub(crate) fn validate_macro_extent(waveform_samples: usize) -> Result<usize> {
    let macro_config = HaarMacroAttentionConfig::default();
    let token_samples = macro_config.token_waveform_samples();
    if waveform_samples == 0 || !waveform_samples.is_multiple_of(token_samples) {
        return Err(Error::validation(format!(
            "macro attention batch length must be a positive multiple of {token_samples} samples"
        )));
    }
    let tokens = waveform_samples / token_samples;
    if tokens > macro_config.context_tokens() {
        return Err(Error::validation(format!(
            "macro attention batch exceeds the {}-token context",
            macro_config.context_tokens()
        )));
    }
    if tokens < 2 {
        return Err(Error::validation(
            "macro attention training needs at least one context token and one scored token",
        ));
    }
    Ok(tokens)
}

/// Positive macro-token extent scored at the end of each long training sequence.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "usize", into = "usize")]
pub struct HaarMacroAttentionLossTokens(usize);

impl HaarMacroAttentionLossTokens {
    /// Validate a suffix extent against the fixed macro-memory capacity.
    pub fn new(tokens: usize) -> Result<Self> {
        let maximum = HaarMacroAttentionConfig::default().context_tokens() - 1;
        if tokens == 0 || tokens > maximum {
            return Err(Error::validation(format!(
                "macro attention loss tokens must be in 1..={maximum}, got {tokens}"
            )));
        }
        Ok(Self(tokens))
    }

    /// Validated token count.
    pub const fn get(self) -> usize {
        self.0
    }
}

impl TryFrom<usize> for HaarMacroAttentionLossTokens {
    type Error = Error;

    fn try_from(value: usize) -> Result<Self> {
        Self::new(value)
    }
}

impl From<HaarMacroAttentionLossTokens> for usize {
    fn from(value: HaarMacroAttentionLossTokens) -> Self {
        value.get()
    }
}

/// One capability-free long sequence of frozen teacher codes and normalized targets.
#[derive(Clone, Debug)]
pub struct HaarMacroAttentionBatch {
    waveform_samples: usize,
    channels: usize,
    normalization: HaarNormalizationFingerprint,
    source_identity: HaarMacroAttentionSourceIdentity,
    codes: [Vec<f32>; HAAR_BANDS],
    targets: [Vec<f32>; HAAR_BANDS],
    source: Option<TrainingBatchSource>,
}

impl HaarMacroAttentionBatch {
    fn new(
        waveform_samples: usize,
        channels: usize,
        normalization: HaarNormalizationFingerprint,
        source_identity: HaarMacroAttentionSourceIdentity,
        codes: [Vec<f32>; HAAR_BANDS],
        targets: [Vec<f32>; HAAR_BANDS],
        source: Option<TrainingBatchSource>,
    ) -> Result<Self> {
        validate_macro_extent(waveform_samples)?;
        if channels == 0 {
            return Err(Error::validation(
                "macro attention batch channels must be positive",
            ));
        }
        let probe = HaarDetailProbeConfig::four_channel_v1();
        let code_frames = waveform_samples / probe.block_samples();
        let code_values = channels
            .checked_mul(probe.code_channels())
            .and_then(|value| value.checked_mul(code_frames))
            .ok_or_else(|| Error::validation("macro attention code shape overflows usize"))?;
        let band_frames = waveform_samples / HAAR_DECIMATION;
        let target_values = channels
            .checked_mul(band_frames)
            .ok_or_else(|| Error::validation("macro attention target shape overflows usize"))?;
        for (index, values) in codes.iter().enumerate() {
            if values.len() != code_values {
                return Err(Error::shape(
                    vec![channels, probe.code_channels(), code_frames],
                    vec![index, values.len()],
                ));
            }
        }
        for (index, values) in targets.iter().enumerate() {
            if values.len() != target_values {
                return Err(Error::shape(
                    vec![channels, 1, band_frames],
                    vec![index, values.len()],
                ));
            }
        }
        if let Some(index) = codes
            .iter()
            .chain(targets.iter())
            .flatten()
            .position(|value| !value.is_finite())
        {
            return Err(Error::validation(format!(
                "macro attention batch contains a non-finite value at combined index {index}"
            )));
        }
        Ok(Self {
            waveform_samples,
            channels,
            normalization,
            source_identity,
            codes,
            targets,
            source,
        })
    }

    /// Exact waveform extent represented by every tensor.
    pub const fn waveform_samples(&self) -> usize {
        self.waveform_samples
    }

    /// Independent waveform-channel lanes.
    pub const fn channels(&self) -> usize {
        self.channels
    }

    /// Immutable macro records in this sequence.
    pub fn tokens(&self) -> usize {
        self.waveform_samples / HaarMacroAttentionConfig::default().token_waveform_samples()
    }

    /// Four-channel Haar code frames.
    pub const fn code_frames(&self) -> usize {
        self.waveform_samples / HaarDetailProbeConfig::four_channel_v1().block_samples()
    }

    /// Accepted teacher normalization identity.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    /// Exact probe checkpoint that produced these codes.
    pub const fn source_identity(&self) -> HaarMacroAttentionSourceIdentity {
        self.source_identity
    }

    pub(super) const fn code_values(&self) -> &[Vec<f32>; HAAR_BANDS] {
        &self.codes
    }

    pub(super) const fn target_values(&self) -> &[Vec<f32>; HAAR_BANDS] {
        &self.targets
    }

    fn tensors(&self, device: &Device) -> Result<(BandCodeSet, BandSignalSet)> {
        let probe = HaarDetailProbeConfig::four_channel_v1();
        let code_shape = [self.channels, probe.code_channels(), self.code_frames()];
        let code = |band: usize| {
            Tensor::<3>::from_data(
                TensorData::new(self.codes[band].clone(), code_shape),
                device,
            )
        };
        let codes = BandCodeSet::from_bands(
            probe,
            self.waveform_samples,
            self.normalization,
            OwnedBandTensor::<LowBand>::new(code(0)),
            OwnedBandTensor::<LowMidBand>::new(code(1)),
            OwnedBandTensor::<HighMidBand>::new(code(2)),
            OwnedBandTensor::<HighBand>::new(code(3)),
        )?;
        let frames = self.waveform_samples / HAAR_DECIMATION;
        let target_shape = [self.channels, 1, frames];
        let target = |band: usize| {
            Tensor::<3>::from_data(
                TensorData::new(self.targets[band].clone(), target_shape),
                device,
            )
        };
        let targets = BandSignalSet::new(
            self.waveform_samples,
            self.normalization,
            OwnedBandTensor::<LowBand>::new(target(0)),
            OwnedBandTensor::<LowMidBand>::new(target(1)),
            OwnedBandTensor::<HighMidBand>::new(target(2)),
            OwnedBandTensor::<HighBand>::new(target(3)),
        )?;
        Ok((codes, targets))
    }
}

impl PoolMetrics for HaarMacroAttentionBatch {
    fn batch_source(&self) -> Option<TrainingBatchSource> {
        self.source
    }
}

/// Freeze one normalized long residual through the authenticated teacher encoder.
pub fn freeze_haar_macro_attention_batch(
    teacher: &HaarMacroAttentionTeacher,
    batch: &HaarDetailProbeBatch,
) -> Result<HaarMacroAttentionBatch> {
    validate_macro_extent(batch.original_len())?;
    if batch.normalization() != teacher.normalization() {
        return Err(Error::validation(
            "macro attention batch normalization does not match its authenticated teacher",
        ));
    }
    let targets = batch.tensors(teacher.device())?;
    let codes = teacher.encode(targets.clone())?;
    let export = |tensor: &Tensor<3>, name: &str| {
        tensor
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .map_err(|error| {
                Error::validation(format!("macro attention {name} export is not f32: {error}"))
            })
    };
    HaarMacroAttentionBatch::new(
        batch.original_len(),
        batch.channels(),
        batch.normalization(),
        teacher.source_identity(),
        [
            export(codes.low().tensor(), "low codes")?,
            export(codes.low_mid().tensor(), "low-mid codes")?,
            export(codes.high_mid().tensor(), "high-mid codes")?,
            export(codes.high().tensor(), "high codes")?,
        ],
        [
            export(targets.low().tensor(), "low target")?,
            export(targets.low_mid().tensor(), "low-mid target")?,
            export(targets.high_mid().tensor(), "high-mid target")?,
            export(targets.high().tensor(), "high target")?,
        ],
        batch.batch_source(),
    )
}

/// Freeze multiple long examples before releasing the teacher encoder.
pub fn freeze_haar_macro_attention_batches(
    teacher: &HaarMacroAttentionTeacher,
    batches: &[HaarDetailProbeBatch],
) -> Result<Vec<HaarMacroAttentionBatch>> {
    if batches.is_empty() {
        return Err(Error::validation(
            "macro attention freezing needs at least one batch",
        ));
    }
    batches
        .iter()
        .map(|batch| freeze_haar_macro_attention_batch(teacher, batch))
        .collect()
}

struct HaarMacroAttentionLoss {
    total: Tensor<1>,
    band_l1: Tensor<1>,
    waveform_l1: Tensor<1>,
    bands: [Tensor<1>; HAAR_BANDS],
}

fn suffix(signal: &BandSignalSet, waveform_samples: usize) -> Result<BandSignalSet> {
    let frames = waveform_samples / HAAR_DECIMATION;
    let start = signal
        .frames()
        .checked_sub(frames)
        .ok_or_else(|| Error::validation("macro attention loss suffix exceeds the batch"))?;
    BandSignalSet::new(
        waveform_samples,
        signal.normalization(),
        OwnedBandTensor::<LowBand>::new(signal.low().tensor().clone().narrow(2, start, frames)),
        OwnedBandTensor::<LowMidBand>::new(
            signal.low_mid().tensor().clone().narrow(2, start, frames),
        ),
        OwnedBandTensor::<HighMidBand>::new(
            signal.high_mid().tensor().clone().narrow(2, start, frames),
        ),
        OwnedBandTensor::<HighBand>::new(signal.high().tensor().clone().narrow(2, start, frames)),
    )
}

fn macro_loss(
    predicted: &BandSignalSet,
    target: &BandSignalSet,
    normalization: &helena_dsp::HaarNormalization,
    loss_tokens: HaarMacroAttentionLossTokens,
) -> Result<HaarMacroAttentionLoss> {
    if predicted.normalization() != normalization.fingerprint()
        || target.normalization() != normalization.fingerprint()
        || predicted.original_len() != target.original_len()
        || predicted.batch() != target.batch()
        || predicted.frames() != target.frames()
    {
        return Err(Error::validation(
            "macro attention prediction and target identities differ",
        ));
    }
    let samples = loss_tokens.get() * HaarMacroAttentionConfig::default().token_waveform_samples();
    let predicted = suffix(predicted, samples)?;
    let target = suffix(target, samples)?;
    let bands = [
        l1(predicted.low().tensor(), target.low().tensor()),
        l1(predicted.low_mid().tensor(), target.low_mid().tensor()),
        l1(predicted.high_mid().tensor(), target.high_mid().tensor()),
        l1(predicted.high().tensor(), target.high().tensor()),
    ];
    let band_l1 = bands
        .iter()
        .skip(1)
        .fold(bands[0].clone(), |sum, loss| sum + loss.clone())
        .div_scalar(HAAR_BANDS as f64);
    let waveform_l1 = l1(
        &synthesize(&predicted, normalization),
        &synthesize(&target, normalization),
    );
    Ok(HaarMacroAttentionLoss {
        total: band_l1.clone() + waveform_l1.clone(),
        band_l1,
        waveform_l1,
        bands,
    })
}

/// Optimizer and suffix-loss policy for macro-only training.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HaarMacroAttentionTrainerConfig {
    learning_rate: f64,
    loss_tokens: HaarMacroAttentionLossTokens,
}

impl HaarMacroAttentionTrainerConfig {
    /// Bind a learning rate to an explicit scored suffix.
    pub const fn new(learning_rate: f64, loss_tokens: HaarMacroAttentionLossTokens) -> Self {
        Self {
            learning_rate,
            loss_tokens,
        }
    }

    /// Suffix extent optimized after the long prefix.
    pub const fn loss_tokens(self) -> HaarMacroAttentionLossTokens {
        self.loss_tokens
    }

    /// Preflight every sequence before optimization or checkpoint effects.
    pub fn validate_batches(&self, batches: &[HaarMacroAttentionBatch]) -> Result<()> {
        if batches.is_empty() {
            return Err(Error::validation(
                "macro attention validation needs at least one frozen batch",
            ));
        }
        for (index, batch) in batches.iter().enumerate() {
            if batch.tokens() <= self.loss_tokens.get() {
                return Err(Error::validation(format!(
                    "macro attention training batch {index} must retain a prefix before its loss suffix"
                )));
            }
        }
        Ok(())
    }

    /// Consume the frozen decoder and initialize the only trainable module.
    pub fn init(self, decoder: HaarMacroAttentionDecoder) -> Result<HaarMacroAttentionTrainer> {
        let learning_rate = LearningRate::new(self.learning_rate)?;
        let normalization = decoder.normalization().clone();
        let source_identity = decoder.source_identity();
        let device = decoder.device().clone();
        crate::runtime::require_training_device(&device)?;
        let attention = decoder.init_attention(HaarMacroAttentionConfig::default())?;
        Ok(HaarMacroAttentionTrainer {
            attention: SteppableModule::new(attention),
            decoder,
            source_identity,
            optimizer: AdamConfig::new().init(),
            normalization,
            loss_tokens: self.loss_tokens,
            learning_rate: learning_rate.get(),
            device,
        })
    }
}

/// Trainer whose optimizer owns only [`HaarMacroAttention`].
pub struct HaarMacroAttentionTrainer {
    attention: SteppableModule<HaarMacroAttention>,
    decoder: HaarMacroAttentionDecoder,
    source_identity: HaarMacroAttentionSourceIdentity,
    optimizer: burn::optim::ModuleOptimizer,
    normalization: helena_dsp::HaarNormalization,
    loss_tokens: HaarMacroAttentionLossTokens,
    learning_rate: f64,
    device: Device,
}

impl HaarMacroAttentionTrainer {
    /// The only trainable module.
    pub fn attention(&self) -> &HaarMacroAttention {
        self.attention.get()
    }

    /// Exact normalization artifact shared by the frozen teacher capabilities.
    pub const fn normalization(&self) -> &helena_dsp::HaarNormalization {
        &self.normalization
    }

    /// Recipe-bound suffix extent optimized by each step.
    pub const fn loss_tokens(&self) -> HaarMacroAttentionLossTokens {
        self.loss_tokens
    }

    #[cfg(test)]
    pub(crate) fn into_decoder(self) -> HaarMacroAttentionDecoder {
        self.decoder
    }
}

impl TrainStep for HaarMacroAttentionTrainer {
    type Batch = HaarMacroAttentionBatch;

    fn train_step(&mut self, batch: &Self::Batch) -> Result<TrainStepMetrics> {
        if batch.normalization() != self.attention.get().normalization()
            || batch.normalization() != self.decoder.normalization().fingerprint()
            || batch.source_identity() != self.source_identity
            || batch.tokens() <= self.loss_tokens.get()
        {
            return Err(Error::validation(
                "macro attention batch must match trainer identity and retain a prefix before its loss suffix",
            ));
        }
        let (codes, target) = batch.tensors(&self.device)?;
        let corrected = self.attention.get().forward(codes)?;
        let predicted = self.decoder.decode(corrected)?;
        let loss = macro_loss(&predicted, &target, &self.normalization, self.loss_tokens)?;
        let values = Tensor::cat(
            [
                loss.total.clone(),
                loss.band_l1.clone(),
                loss.waveform_l1.clone(),
            ]
            .into_iter()
            .chain(loss.bands.iter().cloned())
            .collect(),
            0,
        )
        .into_data()
        .try_to_vec::<f32>()
        .map_err(|error| {
            Error::validation(format!("macro attention metrics are not f32: {error}"))
        })?;
        let [total, band_l1, waveform_l1, low, low_mid, high_mid, high] = values.as_slice() else {
            return Err(Error::validation(
                "macro attention metric transfer returned an invalid component count",
            ));
        };
        let mut metrics = TrainStepMetrics::new(*total)?;
        metrics.insert_scalar(HAAR_MACRO_ATTENTION_BAND_L1_LOSS, *band_l1)?;
        metrics.insert_scalar(HAAR_MACRO_ATTENTION_WAVEFORM_L1_LOSS, *waveform_l1)?;
        for (name, value) in BAND_METRICS.into_iter().zip([low, low_mid, high_mid, high]) {
            metrics.insert_scalar(name, *value)?;
        }

        let mut raw_grads = loss.total.backward();
        let grads = GradientsParams::from_module(&mut raw_grads, self.attention.get());
        let optimizer = &mut self.optimizer;
        let learning_rate = self.learning_rate;
        self.attention
            .step(|attention| optimizer.step(learning_rate, attention, grads));
        Ok(metrics)
    }
}

impl SynchronizedTrainStep for HaarMacroAttentionTrainer {
    fn synchronize(&self) -> Result<()> {
        synchronize_backend(&self.device)
    }
}

#[cfg(test)]
pub(crate) mod tests;
