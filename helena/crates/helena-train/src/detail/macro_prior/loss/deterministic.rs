use burn::prelude::*;
use helena::{Error, Result};
use helena_dsp::{HAAR_BANDS, HaarBand, HaarNormalization};
use helena_model::{BandSignalSet, FactorizedPhysicalHaarToken};

use super::super::batch::token_waveform_samples;
use super::super::objective::{
    DECODED_BAND_MSE_METRICS, FACTORIZED_GAIN_MSE_METRICS, FACTORIZED_SHAPE_COSINE_METRICS,
    HAAR_MACRO_PRIOR_CODE_MSE_DIAGNOSTIC, HAAR_MACRO_PRIOR_DIRECT_PHYSICAL_HAAR_MSE_LOSS,
    HAAR_MACRO_PRIOR_FACTORIZED_PHYSICAL_HAAR_MSE_LOSS, HAAR_MACRO_PRIOR_PHYSICAL_BAND_MSE,
};
use super::TrainingLoss;

pub(in crate::detail::macro_prior) fn decoded_physical_loss(
    predicted: BandSignalSet,
    target: BandSignalSet,
    normalization: &HaarNormalization,
    code_mse: Tensor<1>,
    objective_metric: &'static str,
) -> Result<TrainingLoss> {
    physical_quadratic_loss(
        predicted,
        target,
        normalization,
        Some(code_mse),
        objective_metric,
    )
}

pub(in crate::detail::macro_prior) fn direct_physical_loss(
    predicted: BandSignalSet,
    target: BandSignalSet,
    normalization: &HaarNormalization,
) -> Result<TrainingLoss> {
    physical_quadratic_loss(
        predicted,
        target,
        normalization,
        None,
        HAAR_MACRO_PRIOR_DIRECT_PHYSICAL_HAAR_MSE_LOSS,
    )
}

pub(in crate::detail::macro_prior) fn factorized_physical_loss(
    predicted: FactorizedPhysicalHaarToken,
    target: BandSignalSet,
    normalization: &HaarNormalization,
) -> Result<TrainingLoss> {
    if predicted.normalization() != normalization.fingerprint()
        || target.normalization() != normalization.fingerprint()
        || target.original_len() != token_waveform_samples()
    {
        return Err(Error::validation(
            "macro prior factorized physical prediction and target identities differ",
        ));
    }
    let predicted_bands = [
        predicted.low().tensor().clone(),
        predicted.low_mid().tensor().clone(),
        predicted.high_mid().tensor().clone(),
        predicted.high().tensor().clone(),
    ];
    let target_bands = [
        target.low().tensor().clone(),
        target.low_mid().tensor().clone(),
        target.high_mid().tensor().clone(),
        target.high().tensor().clone(),
    ];
    if predicted_bands[0].dims() != target_bands[0].dims()
        || predicted_bands
            .iter()
            .zip(&target_bands)
            .any(|(predicted, target)| {
                predicted.dims() != target.dims()
                    || !crate::runtime::same_execution_context(
                        &predicted.device(),
                        &target.device(),
                    )
            })
    {
        return Err(Error::validation(
            "macro prior factorized physical tensors differ in shape or device",
        ));
    }
    let bands = [
        HaarBand::Low,
        HaarBand::LowMid,
        HaarBand::HighMid,
        HaarBand::High,
    ];
    let physical_targets = std::array::from_fn::<_, HAAR_BANDS, _>(|index| {
        let stats = normalization.band(bands[index]);
        target_bands[index]
            .clone()
            .detach()
            .mul_scalar(stats.scale())
            .add_scalar(stats.mean())
    });
    let physical = std::array::from_fn::<_, HAAR_BANDS, _>(|index| {
        (predicted_bands[index].clone() - physical_targets[index].clone())
            .square()
            .mean()
            .reshape([1])
    });
    let physical_mse = physical
        .iter()
        .skip(1)
        .fold(physical[0].clone(), |sum, band| sum + band.clone())
        .div_scalar(HAAR_BANDS as f64);
    let mean_scale_squared = bands
        .into_iter()
        .map(|band| normalization.band(band).scale().powi(2))
        .sum::<f64>()
        / HAAR_BANDS as f64;
    let total = physical_mse.clone().div_scalar(mean_scale_squared);
    let mut metrics = Vec::with_capacity(2 + 3 * HAAR_BANDS);
    metrics.push((
        HAAR_MACRO_PRIOR_FACTORIZED_PHYSICAL_HAAR_MSE_LOSS,
        total.clone(),
    ));
    metrics.push((HAAR_MACRO_PRIOR_PHYSICAL_BAND_MSE, physical_mse));
    metrics.extend(DECODED_BAND_MSE_METRICS.into_iter().zip(physical));
    for index in 0..HAAR_BANDS {
        let predicted_gain = predicted_bands[index].clone().square().mean().sqrt();
        let target_gain = physical_targets[index].clone().square().mean().sqrt();
        let gain_mse = (predicted_gain.clone() - target_gain.clone())
            .square()
            .reshape([1])
            .detach();
        let shape_cosine = (predicted_bands[index].clone() * physical_targets[index].clone())
            .mean()
            .div(predicted_gain * target_gain)
            .reshape([1])
            .detach();
        metrics.push((FACTORIZED_GAIN_MSE_METRICS[index], gain_mse));
        metrics.push((FACTORIZED_SHAPE_COSINE_METRICS[index], shape_cosine));
    }
    Ok(TrainingLoss { total, metrics })
}

fn physical_quadratic_loss(
    predicted: BandSignalSet,
    target: BandSignalSet,
    normalization: &HaarNormalization,
    code_mse: Option<Tensor<1>>,
    objective_metric: &'static str,
) -> Result<TrainingLoss> {
    if predicted.original_len() != target.original_len()
        || predicted.normalization() != normalization.fingerprint()
        || target.normalization() != normalization.fingerprint()
        || predicted.batch() != target.batch()
        || predicted.frames() != target.frames()
    {
        return Err(Error::validation(
            "macro prior physical prediction and target identities differ",
        ));
    }
    target.validate_device(&predicted.device())?;
    let normalized_mse = [
        (predicted.low().tensor().clone() - target.low().tensor().clone().detach())
            .powf_scalar(2.0)
            .mean()
            .reshape([1]),
        (predicted.low_mid().tensor().clone() - target.low_mid().tensor().clone().detach())
            .powf_scalar(2.0)
            .mean()
            .reshape([1]),
        (predicted.high_mid().tensor().clone() - target.high_mid().tensor().clone().detach())
            .powf_scalar(2.0)
            .mean()
            .reshape([1]),
        (predicted.high().tensor().clone() - target.high().tensor().clone().detach())
            .powf_scalar(2.0)
            .mean()
            .reshape([1]),
    ];
    let scales_squared = [
        normalization.band(HaarBand::Low).scale().powi(2),
        normalization.band(HaarBand::LowMid).scale().powi(2),
        normalization.band(HaarBand::HighMid).scale().powi(2),
        normalization.band(HaarBand::High).scale().powi(2),
    ];
    let physical = std::array::from_fn::<_, HAAR_BANDS, _>(|index| {
        normalized_mse[index]
            .clone()
            .mul_scalar(scales_squared[index])
    });
    let physical_mse = physical
        .iter()
        .skip(1)
        .fold(physical[0].clone(), |sum, band| sum + band.clone())
        .div_scalar(HAAR_BANDS as f64);
    let mean_scale_squared = scales_squared.into_iter().sum::<f64>() / HAAR_BANDS as f64;
    let total = physical_mse.clone().div_scalar(mean_scale_squared);
    let mut metrics = Vec::with_capacity(2 + usize::from(code_mse.is_some()) + HAAR_BANDS);
    metrics.push((objective_metric, total.clone()));
    metrics.push((HAAR_MACRO_PRIOR_PHYSICAL_BAND_MSE, physical_mse));
    if let Some(code_mse) = code_mse {
        metrics.push((HAAR_MACRO_PRIOR_CODE_MSE_DIAGNOSTIC, code_mse));
    }
    metrics.extend(DECODED_BAND_MSE_METRICS.into_iter().zip(physical));
    Ok(TrainingLoss { total, metrics })
}
