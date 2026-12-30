//! Training-only boundaries for deterministic band-owned Haar detail models.
//!
//! The probe trainer owns only [`HaarDetailProbe`]. Signed residual windows are
//! materialized before this boundary, normalization is fitted by consuming the
//! training corpus, and neither a VAE nor a carrier handle is reachable during
//! optimization. The adapter boundary follows the same ownership rule: frozen
//! capabilities mint host-owned latent and code targets before its optimizer is
//! constructed.

mod adapter;
mod data;
mod macro_attention;
mod macro_prior;

pub use adapter::{
    HAAR_DETAIL_ADAPTER_CODE_L1_LOSS, HaarDetailAdapterBatch, HaarDetailAdapterTrainer,
    HaarDetailAdapterTrainerConfig, freeze_haar_detail_adapter_batch,
    freeze_haar_detail_adapter_batches,
};
pub use data::{HaarDetailProbeBatch, HaarDetailResidualBatch, HaarDetailTrainingCorpus};
#[cfg(all(test, not(target_family = "wasm")))]
pub(crate) use macro_attention::tests as macro_attention_tests;
pub(crate) use macro_attention::validate_macro_extent;
pub use macro_attention::{
    HAAR_MACRO_ATTENTION_BAND_L1_LOSS, HAAR_MACRO_ATTENTION_WAVEFORM_L1_LOSS,
    HaarMacroAttentionBatch, HaarMacroAttentionLossTokens, HaarMacroAttentionTrainer,
    HaarMacroAttentionTrainerConfig, freeze_haar_macro_attention_batch,
    freeze_haar_macro_attention_batches,
};
pub use macro_prior::{
    FactorizedPhysicalHaarObjective, HAAR_MACRO_INNOVATION_DRAW_POLICY,
    HAAR_MACRO_PRIOR_CODE_MSE_DIAGNOSTIC, HAAR_MACRO_PRIOR_DECODED_PHYSICAL_MSE_LOSS,
    HAAR_MACRO_PRIOR_DEPLOYED_ONE_STEP_PHYSICAL_MSE_LOSS,
    HAAR_MACRO_PRIOR_DIRECT_PHYSICAL_HAAR_MSE_LOSS,
    HAAR_MACRO_PRIOR_FACTORIZED_PHYSICAL_HAAR_MSE_LOSS, HAAR_MACRO_PRIOR_LOCATION_MSE_LOSS,
    HAAR_MACRO_PRIOR_NLL_LOSS, HAAR_MACRO_PRIOR_PHYSICAL_BAND_MSE,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_FIRST_DIFFERENCE_SCORE_LOSS,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_SCORE_LOSS,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_VARIOGRAM_SCORE_LOSS,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_REPULSION_TO_TARGET_RATIO,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_REPULSIVE_DISTANCE,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_TARGET_DISTANCE,
    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_ENERGY_SCORE,
    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSION_TO_TARGET_RATIO,
    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSIVE_DISTANCE,
    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_TARGET_DISTANCE,
    HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_CONTRIBUTION, HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_SCORE,
    HaarMacroInnovationDrawPolicy, HaarMacroInnovationSeed, HaarMacroPriorBatch,
    HaarMacroPriorPrefixTokens, HaarMacroPriorTargetTokens, HaarMacroPriorTrainer,
    HaarMacroPriorTrainerConfig, HaarMacroPriorTrainerObjective,
    PhysicalHaarEnergyFirstDifferenceScoreObjective, PhysicalHaarEnergyScoreObjective,
    PhysicalHaarEnergyVariogramScoreObjective, freeze_haar_macro_prior_batch,
    freeze_haar_macro_prior_suffix,
};

use burn::optim::{AdamConfig, GradientsParams};
use burn::prelude::*;
use helena::{Error, Result};
use helena_dsp::{HAAR_BANDS, HAAR_DECIMATION, HaarBand, HaarNormalization};
use helena_model::{
    BandSignalSet, HaarDetailProbe, HaarDetailProbeConfig, HaarDetailProbeObjectiveProfile,
};

use crate::mrstft::MultiResolutionStftLoss;
use crate::trainer::{
    LearningRate, SteppableModule, SynchronizedTrainStep, TrainStep, TrainStepMetrics,
    synchronize_backend,
};

/// Metric name for the mean normalized per-band L1 term.
pub const HAAR_DETAIL_BAND_L1_LOSS: &str = "haar_detail.band_l1_loss";
/// Metric name for signed synthesized-residual L1.
pub const HAAR_DETAIL_WAVEFORM_L1_LOSS: &str = "haar_detail.waveform_l1_loss";
/// Metric name for the unweighted low-hop magnitude spectral term.
pub const HAAR_DETAIL_SPECTRAL_MAGNITUDE_LOSS: &str = "haar_detail.spectral_magnitude_loss";

const TRANSIENT_STFT_RESOLUTIONS: [(usize, usize); 4] =
    [(64, 16), (128, 32), (256, 64), (512, 128)];
const TRANSIENT_MIN_SAMPLES: usize = TRANSIENT_STFT_RESOLUTIONS[3].0;
const TRANSIENT_MAGNITUDE_WEIGHT: f64 = 0.05;

const BAND_METRICS: [&str; HAAR_BANDS] = [
    "haar_detail.low_l1_loss",
    "haar_detail.low_mid_l1_loss",
    "haar_detail.high_mid_l1_loss",
    "haar_detail.high_l1_loss",
];

/// Fixed signed reconstruction objective for the qualification probe.
struct HaarDetailProbeObjective {
    normalization: HaarNormalization,
    addendum: HaarDetailObjectiveAddendum,
}

enum HaarDetailObjectiveAddendum {
    None,
    TransientSpectral(MultiResolutionStftLoss),
}

/// Decomposed probe loss.
struct HaarDetailProbeLoss {
    total: Tensor<1>,
    /// Mean of the four normalized per-band L1 terms.
    band_l1: Tensor<1>,
    /// Signed synthesized-residual waveform L1.
    waveform_l1: Tensor<1>,
    spectral_magnitude: Option<Tensor<1>>,
    band_losses: [Tensor<1>; HAAR_BANDS],
}

impl HaarDetailProbeObjective {
    /// Bind the objective to one immutable normalization artifact.
    fn new(
        normalization: HaarNormalization,
        profile: HaarDetailProbeObjectiveProfile,
        device: &Device,
    ) -> Result<Self> {
        let addendum = match profile {
            HaarDetailProbeObjectiveProfile::NormalizedL1 => HaarDetailObjectiveAddendum::None,
            HaarDetailProbeObjectiveProfile::TransientSpectralV1 => {
                HaarDetailObjectiveAddendum::TransientSpectral(MultiResolutionStftLoss::new(
                    &TRANSIENT_STFT_RESOLUTIONS,
                    device,
                )?)
            }
        };
        Ok(Self {
            normalization,
            addendum,
        })
    }

    fn validate_signal_len(&self, samples: usize) -> Result<()> {
        if matches!(
            &self.addendum,
            HaarDetailObjectiveAddendum::TransientSpectral(_)
        ) {
            validate_transient_signal_len(samples)?;
        }
        Ok(())
    }

    fn forward(
        &self,
        predicted: &BandSignalSet,
        target: &BandSignalSet,
    ) -> Result<HaarDetailProbeLoss> {
        if predicted.normalization() != self.normalization.fingerprint()
            || target.normalization() != self.normalization.fingerprint()
        {
            return Err(Error::validation(
                "Haar detail objective normalization does not match its tensors",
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
        self.validate_signal_len(target.original_len())?;
        let band_losses = [
            l1(predicted.low().tensor(), target.low().tensor()),
            l1(predicted.low_mid().tensor(), target.low_mid().tensor()),
            l1(predicted.high_mid().tensor(), target.high_mid().tensor()),
            l1(predicted.high().tensor(), target.high().tensor()),
        ];
        let band_l1 = band_losses
            .iter()
            .skip(1)
            .fold(band_losses[0].clone(), |sum, loss| sum + loss.clone())
            .div_scalar(HAAR_BANDS as f64);
        let predicted_waveform = synthesize(predicted, &self.normalization);
        let target_waveform = synthesize(target, &self.normalization);
        let waveform_l1 = l1(&predicted_waveform, &target_waveform);
        let baseline = band_l1.clone() + waveform_l1.clone();
        let (total, spectral_magnitude) = match &self.addendum {
            HaarDetailObjectiveAddendum::None => (baseline, None),
            HaarDetailObjectiveAddendum::TransientSpectral(stft) => {
                let magnitude = stft.forward_channels(predicted_waveform, target_waveform)?;
                let total = baseline + magnitude.clone().mul_scalar(TRANSIENT_MAGNITUDE_WEIGHT);
                (total, Some(magnitude))
            }
        };
        Ok(HaarDetailProbeLoss {
            total,
            band_l1,
            waveform_l1,
            spectral_magnitude,
            band_losses,
        })
    }
}

fn l1(left: &Tensor<3>, right: &Tensor<3>) -> Tensor<1> {
    (left.clone() - right.clone()).abs().mean()
}

fn synthesize(bands: &BandSignalSet, normalization: &HaarNormalization) -> Tensor<3> {
    let denormalize = |tensor: &Tensor<3>, band| {
        let stats = normalization.band(band);
        tensor
            .clone()
            .mul_scalar(stats.scale())
            .add_scalar(stats.mean())
    };
    let low = denormalize(bands.low().tensor(), HaarBand::Low);
    let low_mid = denormalize(bands.low_mid().tensor(), HaarBand::LowMid);
    let high_mid = denormalize(bands.high_mid().tensor(), HaarBand::HighMid);
    let high = denormalize(bands.high().tensor(), HaarBand::High);
    let phases = Tensor::cat(
        vec![
            (low.clone() + low_mid.clone() + high_mid.clone() + high.clone()).mul_scalar(0.5),
            (low.clone() + low_mid.clone() - high_mid.clone() - high.clone()).mul_scalar(0.5),
            (low.clone() - low_mid.clone() - high_mid.clone() + high.clone()).mul_scalar(0.5),
            (low - low_mid + high_mid - high).mul_scalar(0.5),
        ],
        1,
    );
    let [batch, _, frames] = phases.dims();
    phases
        .reshape([batch, 1, HAAR_DECIMATION, frames])
        .swap_dims(2, 3)
        .reshape([batch, 1, frames * HAAR_DECIMATION])
}

/// Optimizer policy for one versioned Haar detail probe topology.
#[derive(Clone, Copy, Debug)]
pub struct HaarDetailProbeTrainerConfig {
    learning_rate: f64,
    probe: HaarDetailProbeConfig,
    objective: HaarDetailProbeObjectiveProfile,
}

impl HaarDetailProbeTrainerConfig {
    /// Adam learning rate for the qualification run.
    pub const fn new(learning_rate: f64, probe: HaarDetailProbeConfig) -> Self {
        Self {
            learning_rate,
            probe,
            objective: HaarDetailProbeObjectiveProfile::NormalizedL1,
        }
    }

    /// Select the immutable objective contract recorded in probe provenance.
    pub const fn with_objective(mut self, objective: HaarDetailProbeObjectiveProfile) -> Self {
        self.objective = objective;
        self
    }

    pub(crate) fn validate_batches(self, batches: &[HaarDetailProbeBatch]) -> Result<()> {
        if self.objective != HaarDetailProbeObjectiveProfile::TransientSpectralV1 {
            return Ok(());
        }
        for (index, batch) in batches.iter().enumerate() {
            validate_transient_signal_len(batch.original_len()).map_err(|error| {
                Error::validation(format!(
                    "Haar detail training batch {index} has {} samples: {error}",
                    batch.original_len()
                ))
            })?;
        }
        Ok(())
    }

    /// Initialize the only trainable module from the fitted artifact.
    pub fn init(
        self,
        normalization: HaarNormalization,
        device: &Device,
    ) -> Result<HaarDetailProbeTrainer> {
        let learning_rate = LearningRate::new(self.learning_rate)?;
        crate::runtime::require_training_device(device)?;
        let probe = self.probe.try_init(normalization.fingerprint(), device)?;
        let objective = HaarDetailProbeObjective::new(normalization, self.objective, device)?;
        crate::runtime::lock_training_defaults(device)?;
        Ok(HaarDetailProbeTrainer {
            probe: SteppableModule::new(probe),
            optimizer: AdamConfig::new().init(),
            objective,
            objective_profile: self.objective,
            learning_rate: learning_rate.get(),
            device: device.clone(),
        })
    }
}

fn validate_transient_signal_len(samples: usize) -> Result<()> {
    if samples < TRANSIENT_MIN_SAMPLES {
        return Err(Error::validation(format!(
            "transient_spectral_v1 needs at least {TRANSIENT_MIN_SAMPLES} waveform samples, got {samples}"
        )));
    }
    Ok(())
}

/// Trainer whose only optimizable module is [`HaarDetailProbe`].
pub struct HaarDetailProbeTrainer {
    probe: SteppableModule<HaarDetailProbe>,
    optimizer: burn::optim::ModuleOptimizer,
    objective: HaarDetailProbeObjective,
    objective_profile: HaarDetailProbeObjectiveProfile,
    learning_rate: f64,
    device: Device,
}

impl HaarDetailProbeTrainer {
    /// The only trainable module.
    pub fn probe(&self) -> &HaarDetailProbe {
        self.probe.get()
    }

    /// Exact normalization artifact bound to the module and objective.
    pub const fn normalization(&self) -> &HaarNormalization {
        &self.objective.normalization
    }

    /// Persisted loss contract for this trainer.
    pub const fn objective_profile(&self) -> HaarDetailProbeObjectiveProfile {
        self.objective_profile
    }
}

impl TrainStep for HaarDetailProbeTrainer {
    type Batch = HaarDetailProbeBatch;

    fn train_step(&mut self, batch: &Self::Batch) -> Result<TrainStepMetrics> {
        if batch.normalization() != self.probe.get().normalization() {
            return Err(Error::validation(format!(
                "Haar detail batch normalization {} does not match trainer {}",
                batch.normalization(),
                self.probe.get().normalization()
            )));
        }
        self.objective.validate_signal_len(batch.original_len())?;
        let target = batch.tensors(&self.device)?;
        let predicted = self.probe.get().forward(target.clone())?;
        let loss = self.objective.forward(&predicted, &target)?;
        let mut metric_tensors = vec![
            ("loss", loss.total.clone()),
            (HAAR_DETAIL_BAND_L1_LOSS, loss.band_l1.clone()),
            (HAAR_DETAIL_WAVEFORM_L1_LOSS, loss.waveform_l1.clone()),
        ];
        if let Some(magnitude) = loss.spectral_magnitude {
            metric_tensors.push((HAAR_DETAIL_SPECTRAL_MAGNITUDE_LOSS, magnitude));
        }
        metric_tensors.extend(
            BAND_METRICS
                .into_iter()
                .zip(loss.band_losses.iter().cloned()),
        );
        let values = Tensor::cat(
            metric_tensors
                .iter()
                .map(|(_, tensor)| tensor.clone())
                .collect(),
            0,
        )
        .into_data()
        .try_to_vec::<f32>()
        .map_err(|error| Error::validation(format!("Haar detail metrics are not f32: {error}")))?;
        if values.len() != metric_tensors.len() {
            return Err(Error::validation(
                "Haar detail metric transfer returned an invalid component count",
            ));
        }
        let mut metrics = TrainStepMetrics::new(values[0])?;
        for ((name, _), value) in metric_tensors.iter().skip(1).zip(values.iter().skip(1)) {
            metrics.insert_scalar(*name, *value)?;
        }

        let mut raw_grads = loss.total.backward();
        let grads = GradientsParams::from_module(&mut raw_grads, self.probe.get());
        let optimizer = &mut self.optimizer;
        let learning_rate = self.learning_rate;
        self.probe
            .step(|probe| optimizer.step(learning_rate, probe, grads));
        Ok(metrics)
    }
}

impl SynchronizedTrainStep for HaarDetailProbeTrainer {
    fn synchronize(&self) -> Result<()> {
        synchronize_backend(&self.device)
    }
}

#[cfg(test)]
mod tests;
