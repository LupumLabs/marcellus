use burn::optim::{AdamConfig, GradientsParams};
use burn::prelude::*;
use helena::{ChannelLayout, Error, Result};
use helena_dsp::{HAAR_BANDS, HaarBand, HaarNormalizationFingerprint};
use helena_model::detail::HaarDetailEncoder;
use helena_model::vae::Vae;
use helena_model::{
    BAND_CODE_CHANNELS, BandCodeSet, DETAIL_ADAPTER_INPUT_STRIDE, DETAIL_ADAPTER_OUTPUT_STRIDE,
    HaarDetailAdapter, HaarDetailAdapterConfig, HaarDetailAdapterInput, HaarDetailAdapterInputPath,
    HaarDetailAdapterSource, HaarDetailCarrierFeatureBatch, HighBand, HighMidBand, LowBand,
    LowMidBand, OwnedBandTensor,
};

use super::{HaarDetailProbeBatch, HaarDetailResidualBatch};
use crate::trainer::{
    LearningRate, PoolMetrics, SteppableModule, SynchronizedTrainStep, TrainStep, TrainStepMetrics,
    TrainingBatchSource, synchronize_backend,
};
use crate::vae::{
    ResidualProbeBatch, WaveformBatch, freeze_residual_probe_batch, freeze_residual_probe_batches,
};

/// Metric name for the mean teacher-code L1 optimized by the adapter.
pub const HAAR_DETAIL_ADAPTER_CODE_L1_LOSS: &str = "haar_detail_adapter.code_l1_loss";

const BAND_METRICS: [&str; HAAR_BANDS] = [
    "haar_detail_adapter.low_l1_loss",
    "haar_detail_adapter.low_mid_l1_loss",
    "haar_detail_adapter.high_mid_l1_loss",
    "haar_detail_adapter.high_l1_loss",
];

/// One inert adapter example after both frozen models have been released.
#[derive(Clone, Debug)]
pub struct HaarDetailAdapterBatch {
    waveform_samples: usize,
    latent_dim: usize,
    output_layout: ChannelLayout,
    latent: Vec<f32>,
    normalization: HaarNormalizationFingerprint,
    input_path: HaarDetailAdapterInputPath,
    carrier_haar: Option<HaarDetailCarrierFeatureBatch>,
    codes: [Vec<f32>; HAAR_BANDS],
    source: Option<TrainingBatchSource>,
}

struct HaarDetailAdapterBatchValues {
    latent: Vec<f32>,
    carrier_haar: Option<HaarDetailCarrierFeatureBatch>,
    codes: [Vec<f32>; HAAR_BANDS],
}

impl HaarDetailAdapterBatch {
    fn new(
        waveform_samples: usize,
        latent_dim: usize,
        output_layout: ChannelLayout,
        normalization: HaarNormalizationFingerprint,
        input_path: HaarDetailAdapterInputPath,
        values: HaarDetailAdapterBatchValues,
        source: Option<TrainingBatchSource>,
    ) -> Result<Self> {
        let HaarDetailAdapterBatchValues {
            latent,
            carrier_haar,
            codes,
        } = values;
        if waveform_samples == 0 || !waveform_samples.is_multiple_of(DETAIL_ADAPTER_INPUT_STRIDE) {
            return Err(Error::validation(format!(
                "detail adapter batch length must be a positive multiple of {DETAIL_ADAPTER_INPUT_STRIDE} samples"
            )));
        }
        if latent_dim == 0 {
            return Err(Error::validation(
                "detail adapter batch latent width must be positive",
            ));
        }
        let latent_frames = waveform_samples / DETAIL_ADAPTER_INPUT_STRIDE;
        let expected_latent = latent_dim.checked_mul(latent_frames).ok_or_else(|| {
            Error::validation("detail adapter batch latent shape overflows usize")
        })?;
        if latent.len() != expected_latent {
            return Err(Error::shape(
                vec![latent_dim, latent_frames],
                vec![latent.len()],
            ));
        }
        let code_frames = waveform_samples / DETAIL_ADAPTER_OUTPUT_STRIDE;
        let expected_codes = output_layout
            .channels()
            .checked_mul(BAND_CODE_CHANNELS)
            .and_then(|width| width.checked_mul(code_frames))
            .ok_or_else(|| Error::validation("detail adapter batch code shape overflows usize"))?;
        for code in &codes {
            if code.len() != expected_codes {
                return Err(Error::shape(
                    vec![output_layout.channels(), BAND_CODE_CHANNELS, code_frames],
                    vec![code.len()],
                ));
            }
        }
        if let Some(index) = latent
            .iter()
            .chain(codes.iter().flatten())
            .position(|value| !value.is_finite())
        {
            return Err(Error::validation(format!(
                "detail adapter batch contains a non-finite value at combined index {index}"
            )));
        }
        match (input_path.requires_carrier_haar(), &carrier_haar) {
            (false, None) => {}
            (true, Some(features))
                if features.waveform_samples() == waveform_samples
                    && features.layout() == output_layout
                    && features.normalization() == normalization => {}
            (true, None) => {
                return Err(Error::validation(
                    "detail adapter batch is missing required carrier Haar features",
                ));
            }
            (false, Some(_)) => {
                return Err(Error::validation(
                    "latent-only detail adapter batch rejects carrier Haar features",
                ));
            }
            (true, Some(_)) => {
                return Err(Error::validation(
                    "detail adapter carrier features do not match the batch extent, layout, or normalization",
                ));
            }
        }
        Ok(Self {
            waveform_samples,
            latent_dim,
            output_layout,
            latent,
            normalization,
            input_path,
            carrier_haar,
            codes,
            source,
        })
    }

    /// Exact waveform extent represented by the latent and target codes.
    pub const fn waveform_samples(&self) -> usize {
        self.waveform_samples
    }

    /// Frozen source-VAE latent width.
    pub const fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    /// Audio layout represented by the target code batch.
    pub const fn output_layout(&self) -> ChannelLayout {
        self.output_layout
    }

    /// Frozen source-VAE latent frames.
    pub const fn latent_frames(&self) -> usize {
        self.waveform_samples / DETAIL_ADAPTER_INPUT_STRIDE
    }

    /// Frozen Haar target-code frames.
    pub const fn code_frames(&self) -> usize {
        self.waveform_samples / DETAIL_ADAPTER_OUTPUT_STRIDE
    }

    /// Accepted Haar normalization identity carried by every code group.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    /// Deterministic information carried by this inert batch.
    pub const fn input_path(&self) -> HaarDetailAdapterInputPath {
        self.input_path
    }

    /// Frozen carrier-derived features, when required by the adapter topology.
    pub const fn carrier_haar_features(&self) -> Option<&HaarDetailCarrierFeatureBatch> {
        self.carrier_haar.as_ref()
    }

    /// Frozen teacher values for one owned band in channel-major tensor order.
    pub fn band_codes(&self, band: HaarBand) -> &[f32] {
        &self.codes[band.index()]
    }

    fn tensors(&self, device: &Device) -> Result<(HaarDetailAdapterInput, BandCodeSet)> {
        let latent = Tensor::from_data(
            TensorData::new(
                self.latent.clone(),
                [1, self.latent_dim, self.latent_frames()],
            ),
            device,
        );
        let input = match &self.carrier_haar {
            Some(features) => HaarDetailAdapterInput::with_carrier_haar(
                self.waveform_samples,
                latent,
                features.clone().into_tensors(device),
            )?,
            None => HaarDetailAdapterInput::new(self.waveform_samples, latent)?,
        };
        let shape = [
            self.output_layout.channels(),
            BAND_CODE_CHANNELS,
            self.code_frames(),
        ];
        let tensor = |band: usize| {
            Tensor::<3>::from_data(TensorData::new(self.codes[band].clone(), shape), device)
        };
        let target = BandCodeSet::from_bands(
            helena_model::HaarDetailProbeConfig::two_channel_v1(),
            self.waveform_samples,
            self.normalization,
            OwnedBandTensor::<LowBand>::new(tensor(0)),
            OwnedBandTensor::<LowMidBand>::new(tensor(1)),
            OwnedBandTensor::<HighMidBand>::new(tensor(2)),
            OwnedBandTensor::<HighBand>::new(tensor(3)),
        )?;
        Ok((input, target))
    }
}

impl PoolMetrics for HaarDetailAdapterBatch {
    fn batch_source(&self) -> Option<TrainingBatchSource> {
        self.source
    }
}

/// Borrow the frozen VAE and Haar teacher to materialize one capability-free batch.
pub fn freeze_haar_detail_adapter_batch(
    source: &HaarDetailAdapterSource,
    config: &HaarDetailAdapterConfig,
    vae: &Vae,
    teacher: &HaarDetailEncoder,
    batch: &WaveformBatch,
    device: &Device,
) -> Result<HaarDetailAdapterBatch> {
    validate_live_sources(source, config, vae, teacher, device)?;
    let output_layout = ChannelLayout::from_channels(batch.channels() as usize)?;
    if output_layout != source.adapter_config().output_layout() {
        return Err(Error::validation(
            "detail adapter waveform layout does not match the authenticated source",
        ));
    }

    let normalization = &source.probe().normalization;
    let frozen = freeze_residual_probe_batch(vae, batch, device)?;
    let residual = frozen
        .target()
        .iter()
        .zip(frozen.carrier())
        .map(|(target, carrier)| target - carrier)
        .collect();
    let mut residual = HaarDetailResidualBatch::new(frozen.channels(), residual)?;
    if let Some(source) = frozen.batch_source() {
        residual = residual.with_source(source);
    }
    let normalized = HaarDetailProbeBatch::from_residual(residual, normalization)?;
    let targets = teacher.encode(normalized.tensors(device)?)?;
    let export = |tensor: &Tensor<3>, band: &str| {
        tensor
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .map_err(|error| {
                Error::validation(format!(
                    "detail adapter {band} target export is not f32: {error}"
                ))
            })
    };
    let codes = [
        export(targets.low().tensor(), "low")?,
        export(targets.low_mid().tensor(), "low-mid")?,
        export(targets.high_mid().tensor(), "high-mid")?,
        export(targets.high().tensor(), "high")?,
    ];
    let carrier_haar = config
        .input_path()
        .requires_carrier_haar()
        .then(|| {
            HaarDetailCarrierFeatureBatch::analyze(output_layout, frozen.carrier(), normalization)
        })
        .transpose()?;
    HaarDetailAdapterBatch::new(
        frozen.samples_per_channel(),
        frozen.latent_dim(),
        output_layout,
        targets.normalization(),
        config.input_path(),
        HaarDetailAdapterBatchValues {
            latent: frozen.latent().to_vec(),
            carrier_haar,
            codes,
        },
        frozen.batch_source(),
    )
}

fn validate_live_sources(
    source: &HaarDetailAdapterSource,
    config: &HaarDetailAdapterConfig,
    vae: &Vae,
    teacher: &HaarDetailEncoder,
    device: &Device,
) -> Result<()> {
    let expected = source.adapter_config_with_input_path(config.input_path());
    if config != &expected {
        return Err(Error::validation(
            "detail adapter config does not match the authenticated source",
        ));
    }
    if vae.encoder().total_stride() != DETAIL_ADAPTER_INPUT_STRIDE
        || vae.encoder().latent_dim() != expected.latent_dim()
        || vae.encoder().in_channels() != expected.output_layout().channels()
    {
        return Err(Error::validation(
            "live VAE does not match the authenticated stride-32 adapter source",
        ));
    }
    let normalization = &source.probe().normalization;
    if teacher.normalization() != normalization.fingerprint() {
        return Err(Error::validation(format!(
            "live Haar teacher normalization {} does not match authenticated source {}",
            teacher.normalization(),
            normalization.fingerprint()
        )));
    }
    helena_model::validate_module_placement(teacher, device, burn::tensor::DType::F32)
}

/// Materialize one equal-shaped group through a shared VAE and teacher pass.
pub fn freeze_haar_detail_adapter_batches(
    source: &HaarDetailAdapterSource,
    config: &HaarDetailAdapterConfig,
    vae: &Vae,
    teacher: &HaarDetailEncoder,
    batches: &[WaveformBatch],
    device: &Device,
) -> Result<Vec<HaarDetailAdapterBatch>> {
    validate_live_sources(source, config, vae, teacher, device)?;
    if batches.is_empty() {
        return Err(Error::validation(
            "grouped detail adapter freezing needs at least one waveform batch",
        ));
    }
    let frozen = freeze_residual_probe_batches(vae, batches, device)?;
    freeze_adapter_targets(source, config, teacher, frozen, device)
}

fn freeze_adapter_targets(
    source: &HaarDetailAdapterSource,
    config: &HaarDetailAdapterConfig,
    teacher: &HaarDetailEncoder,
    frozen: Vec<ResidualProbeBatch>,
    device: &Device,
) -> Result<Vec<HaarDetailAdapterBatch>> {
    let first = frozen
        .first()
        .ok_or_else(|| Error::validation("grouped adapter target freezing is empty"))?;
    let batch_count = frozen.len();
    let output_layout = ChannelLayout::from_channels(first.channels() as usize)?;
    if output_layout != source.adapter_config().output_layout() {
        return Err(Error::validation(
            "grouped adapter waveform layout does not match the authenticated source",
        ));
    }
    let source_channels = output_layout.channels();
    let target_channels = batch_count
        .checked_mul(source_channels)
        .ok_or_else(|| Error::validation("grouped adapter target channel count overflows usize"))?;
    let target_channels = u16::try_from(target_channels)
        .map_err(|_| Error::validation("grouped adapter target channel count exceeds u16"))?;
    let samples = first.samples_per_channel();
    if frozen.iter().any(|batch| {
        batch.channels() as usize != source_channels
            || batch.samples_per_channel() != samples
            || batch.latent_dim() != first.latent_dim()
            || batch.latent_frames() != first.latent_frames()
    }) {
        return Err(Error::validation(
            "grouped adapter targets must be equal-shaped windows with one source layout",
        ));
    }
    let target_values = batch_count
        .checked_mul(samples)
        .and_then(|values| values.checked_mul(source_channels))
        .ok_or_else(|| Error::validation("grouped adapter target size overflows usize"))?;
    let mut interleaved = Vec::with_capacity(target_values);
    for sample in 0..samples {
        for batch in &frozen {
            for channel in 0..source_channels {
                let index = sample * source_channels + channel;
                interleaved.push(batch.target()[index] - batch.carrier()[index]);
            }
        }
    }
    let normalized = HaarDetailProbeBatch::from_residual(
        HaarDetailResidualBatch::new(target_channels, interleaved)?,
        &source.probe().normalization,
    )?;
    let targets = teacher.encode(normalized.tensors(device)?)?;
    let code_frames = targets.frames();
    let code_channel_len = BAND_CODE_CHANNELS
        .checked_mul(code_frames)
        .ok_or_else(|| Error::validation("grouped adapter code shape overflows usize"))?;
    let code_batch_len = source_channels
        .checked_mul(code_channel_len)
        .ok_or_else(|| Error::validation("grouped adapter example code shape overflows usize"))?;
    let export = |tensor: &Tensor<3>, band: &str| {
        tensor
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .map_err(|error| {
                Error::validation(format!(
                    "grouped detail adapter {band} target export is not f32: {error}"
                ))
            })
    };
    let codes = [
        export(targets.low().tensor(), "low")?,
        export(targets.low_mid().tensor(), "low-mid")?,
        export(targets.high_mid().tensor(), "high-mid")?,
        export(targets.high().tensor(), "high")?,
    ];

    frozen
        .into_iter()
        .enumerate()
        .map(|(index, batch)| {
            let start = index * code_batch_len;
            let end = start + code_batch_len;
            let carrier_haar = config
                .input_path()
                .requires_carrier_haar()
                .then(|| {
                    HaarDetailCarrierFeatureBatch::analyze(
                        output_layout,
                        batch.carrier(),
                        &source.probe().normalization,
                    )
                })
                .transpose()?;
            HaarDetailAdapterBatch::new(
                batch.samples_per_channel(),
                batch.latent_dim(),
                output_layout,
                targets.normalization(),
                config.input_path(),
                HaarDetailAdapterBatchValues {
                    latent: batch.latent().to_vec(),
                    carrier_haar,
                    codes: std::array::from_fn(|band| codes[band][start..end].to_vec()),
                },
                batch.batch_source(),
            )
        })
        .collect()
}

struct HaarDetailAdapterLoss {
    total: Tensor<1>,
    bands: [Tensor<1>; HAAR_BANDS],
}

fn adapter_loss(predicted: &BandCodeSet, target: &BandCodeSet) -> Result<HaarDetailAdapterLoss> {
    if predicted.normalization() != target.normalization() {
        return Err(Error::validation(
            "detail adapter prediction and target normalization differ",
        ));
    }
    if predicted.original_len() != target.original_len()
        || predicted.batch() != target.batch()
        || predicted.frames() != target.frames()
    {
        return Err(Error::shape(
            vec![target.batch(), target.frames(), target.original_len()],
            vec![
                predicted.batch(),
                predicted.frames(),
                predicted.original_len(),
            ],
        ));
    }
    let l1 = |left: &Tensor<3>, right: &Tensor<3>| (left.clone() - right.clone()).abs().mean();
    let bands = [
        l1(predicted.low().tensor(), target.low().tensor()),
        l1(predicted.low_mid().tensor(), target.low_mid().tensor()),
        l1(predicted.high_mid().tensor(), target.high_mid().tensor()),
        l1(predicted.high().tensor(), target.high().tensor()),
    ];
    let total = bands
        .iter()
        .skip(1)
        .fold(bands[0].clone(), |sum, loss| sum + loss.clone())
        .div_scalar(HAAR_BANDS as f64);
    Ok(HaarDetailAdapterLoss { total, bands })
}

/// Optimizer policy for the frozen-source adapter arm.
#[derive(Clone, Copy, Debug)]
pub struct HaarDetailAdapterTrainerConfig {
    learning_rate: f64,
}

impl HaarDetailAdapterTrainerConfig {
    /// Adam learning rate for adapter-only optimization.
    pub const fn new(learning_rate: f64) -> Self {
        Self { learning_rate }
    }

    /// Initialize the only trainable module from the authenticated source.
    pub fn init(
        self,
        source: &HaarDetailAdapterSource,
        config: &HaarDetailAdapterConfig,
        device: &Device,
    ) -> Result<HaarDetailAdapterTrainer> {
        let learning_rate = LearningRate::new(self.learning_rate)?;
        crate::runtime::require_training_device(device)?;
        if config != &source.adapter_config_with_input_path(config.input_path()) {
            return Err(Error::validation(
                "detail adapter trainer config does not match the authenticated source",
            ));
        }
        let adapter = config.try_init(source.probe().normalization.fingerprint(), device)?;
        crate::runtime::lock_training_defaults(device)?;
        Ok(HaarDetailAdapterTrainer {
            adapter: SteppableModule::new(adapter),
            optimizer: AdamConfig::new().init(),
            learning_rate: learning_rate.get(),
            device: device.clone(),
        })
    }
}

/// Trainer whose only optimizable module is [`HaarDetailAdapter`].
pub struct HaarDetailAdapterTrainer {
    adapter: SteppableModule<HaarDetailAdapter>,
    optimizer: burn::optim::ModuleOptimizer,
    learning_rate: f64,
    device: Device,
}

impl HaarDetailAdapterTrainer {
    /// The only trainable module.
    pub fn adapter(&self) -> &HaarDetailAdapter {
        self.adapter.get()
    }
}

impl TrainStep for HaarDetailAdapterTrainer {
    type Batch = HaarDetailAdapterBatch;

    fn train_step(&mut self, batch: &Self::Batch) -> Result<TrainStepMetrics> {
        if batch.normalization() != self.adapter.get().normalization()
            || batch.latent_dim() != self.adapter.get().config().latent_dim()
            || batch.output_layout() != self.adapter.get().config().output_layout()
            || batch.input_path() != self.adapter.get().config().input_path()
        {
            return Err(Error::validation(
                "detail adapter batch does not match trainer source identity",
            ));
        }
        let (input, target) = batch.tensors(&self.device)?;
        let predicted = self.adapter.get().forward(input)?;
        let loss = adapter_loss(&predicted, &target)?;
        let values = Tensor::cat(
            std::iter::once(loss.total.clone())
                .chain(loss.bands.iter().cloned())
                .collect(),
            0,
        )
        .into_data()
        .try_to_vec::<f32>()
        .map_err(|error| {
            Error::validation(format!("detail adapter metrics are not f32: {error}"))
        })?;
        let [total, low, low_mid, high_mid, high] = values.as_slice() else {
            return Err(Error::validation(
                "detail adapter metric transfer returned an invalid component count",
            ));
        };
        let mut metrics = TrainStepMetrics::new(*total)?;
        metrics.insert_scalar(HAAR_DETAIL_ADAPTER_CODE_L1_LOSS, *total)?;
        for (name, value) in BAND_METRICS.into_iter().zip([low, low_mid, high_mid, high]) {
            metrics.insert_scalar(name, *value)?;
        }

        let mut raw_grads = loss.total.backward();
        let grads = GradientsParams::from_module(&mut raw_grads, self.adapter.get());
        let optimizer = &mut self.optimizer;
        let learning_rate = self.learning_rate;
        self.adapter
            .step(|adapter| optimizer.step(learning_rate, adapter, grads));
        Ok(metrics)
    }
}

impl SynchronizedTrainStep for HaarDetailAdapterTrainer {
    fn synchronize(&self) -> Result<()> {
        synchronize_backend(&self.device)
    }
}

#[cfg(test)]
mod tests;
