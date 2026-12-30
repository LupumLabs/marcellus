use burn::prelude::*;
use helena::{Error, Result};
use helena_dsp::HaarNormalization;
use helena_model::{
    BandSignalSet, HAAR_MACRO_PHYSICAL_ENERGY_DISTANCE_EPSILON_SQUARED,
    physical_haar_energy_distance,
};

use super::super::super::synthesize;
use super::super::batch::token_waveform_samples;
use super::super::objective::{
    ENERGY_RATIO_DENOMINATOR_FLOOR,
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
    HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_CONTRIBUTION, HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_LAGS,
    HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_SCORE, StochasticWaveformScore,
};
use super::TrainingLoss;

pub(in crate::detail::macro_prior) fn physical_energy_score_loss(
    first: BandSignalSet,
    second: BandSignalSet,
    target: BandSignalSet,
    normalization: &HaarNormalization,
    waveform_score: StochasticWaveformScore,
) -> Result<TrainingLoss> {
    validate_physical_energy_inputs(&first, &second, &target, normalization)?;
    let energy = energy_score_terms(
        physical_haar_energy_distance(&first, &target, normalization)?,
        physical_haar_energy_distance(&second, &target, normalization)?,
        physical_haar_energy_distance(&first, &second, normalization)?,
    );
    let mut metrics = vec![
        (
            HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_SCORE_LOSS,
            energy.score.clone(),
        ),
        (
            HAAR_MACRO_PRIOR_PHYSICAL_HAAR_TARGET_DISTANCE,
            energy.target_distance.detach(),
        ),
        (
            HAAR_MACRO_PRIOR_PHYSICAL_HAAR_REPULSIVE_DISTANCE,
            energy.repulsive_distance.detach(),
        ),
        (
            HAAR_MACRO_PRIOR_PHYSICAL_HAAR_REPULSION_TO_TARGET_RATIO,
            energy.repulsion_to_target_ratio,
        ),
    ];
    let total = match waveform_score {
        StochasticWaveformScore::None => energy.score,
        StochasticWaveformScore::Variogram { waveform_scale } => {
            let variogram =
                waveform_variogram_score(&first, &second, &target, normalization, waveform_scale)?;
            let contribution = variogram.clone().mul_scalar(waveform_scale);
            let total = energy.score + contribution.clone();
            metrics.insert(
                0,
                (
                    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_VARIOGRAM_SCORE_LOSS,
                    total.clone(),
                ),
            );
            metrics.push((
                HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_SCORE,
                variogram.detach(),
            ));
            metrics.push((
                HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_CONTRIBUTION,
                contribution.detach(),
            ));
            total
        }
        StochasticWaveformScore::FirstDifferenceEnergy => {
            let first_difference =
                waveform_first_difference_energy_score(&first, &second, &target, normalization)?;
            let total = energy.score + first_difference.score.clone();
            metrics.insert(
                0,
                (
                    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_FIRST_DIFFERENCE_SCORE_LOSS,
                    total.clone(),
                ),
            );
            metrics.extend([
                (
                    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_ENERGY_SCORE,
                    first_difference.score.detach(),
                ),
                (
                    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_TARGET_DISTANCE,
                    first_difference.target_distance.detach(),
                ),
                (
                    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSIVE_DISTANCE,
                    first_difference.repulsive_distance.detach(),
                ),
                (
                    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSION_TO_TARGET_RATIO,
                    first_difference.repulsion_to_target_ratio,
                ),
            ]);
            total
        }
    };
    Ok(TrainingLoss { total, metrics })
}

pub(in crate::detail::macro_prior) struct EnergyScoreTerms {
    pub(in crate::detail::macro_prior) score: Tensor<1>,
    pub(in crate::detail::macro_prior) target_distance: Tensor<1>,
    pub(in crate::detail::macro_prior) repulsive_distance: Tensor<1>,
    pub(in crate::detail::macro_prior) repulsion_to_target_ratio: Tensor<1>,
}

pub(in crate::detail::macro_prior) fn energy_score_terms(
    first_target: Tensor<1>,
    second_target: Tensor<1>,
    pair: Tensor<1>,
) -> EnergyScoreTerms {
    let target_distance = (first_target + second_target).mul_scalar(0.5);
    let repulsive_distance = pair.mul_scalar(0.5);
    let score = target_distance.clone() - repulsive_distance.clone();
    let repulsion_to_target_ratio = repulsive_distance
        .clone()
        .div(
            target_distance
                .clone()
                .clamp_min(ENERGY_RATIO_DENOMINATOR_FLOOR),
        )
        .detach();
    EnergyScoreTerms {
        score,
        target_distance,
        repulsive_distance,
        repulsion_to_target_ratio,
    }
}

pub(in crate::detail::macro_prior) fn waveform_first_difference_energy_score(
    first: &BandSignalSet,
    second: &BandSignalSet,
    target: &BandSignalSet,
    normalization: &HaarNormalization,
) -> Result<EnergyScoreTerms> {
    let first = operator_normalized_first_difference(synthesize(first, normalization))?;
    let second = operator_normalized_first_difference(synthesize(second, normalization))?;
    let target = operator_normalized_first_difference(synthesize(target, normalization))?;
    Ok(energy_score_terms(
        smoothed_rms_distance(first.clone(), target.clone()),
        smoothed_rms_distance(second.clone(), target),
        smoothed_rms_distance(first, second),
    ))
}

fn operator_normalized_first_difference(waveform: Tensor<3>) -> Result<Tensor<3>> {
    let samples = waveform.dims()[2];
    let extent = samples.checked_sub(1).ok_or_else(|| {
        Error::validation("macro prior first-difference score requires at least two samples")
    })?;
    let operator_normalization = 0.5 * (extent as f64 / samples as f64).sqrt();
    Ok(
        (waveform.clone().narrow(2, 1, extent) - waveform.narrow(2, 0, extent))
            .mul_scalar(operator_normalization),
    )
}

fn smoothed_rms_distance(left: Tensor<3>, right: Tensor<3>) -> Tensor<1> {
    let epsilon_squared = f64::from(HAAR_MACRO_PHYSICAL_ENERGY_DISTANCE_EPSILON_SQUARED);
    (left - right)
        .square()
        .mean()
        .add_scalar(epsilon_squared)
        .sqrt()
        .sub_scalar(epsilon_squared.sqrt())
        .reshape([1])
}

pub(in crate::detail::macro_prior) fn waveform_variogram_score(
    first: &BandSignalSet,
    second: &BandSignalSet,
    target: &BandSignalSet,
    normalization: &HaarNormalization,
    waveform_scale: f64,
) -> Result<Tensor<1>> {
    let first = synthesize(first, normalization).div_scalar(waveform_scale);
    let second = synthesize(second, normalization).div_scalar(waveform_scale);
    let target = synthesize(target, normalization).div_scalar(waveform_scale);
    let samples = target.dims()[2];
    let weight_sum = HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_LAGS
        .into_iter()
        .map(|lag| 1.0 / lag.get() as f64)
        .sum::<f64>();
    HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_LAGS
        .into_iter()
        .map(|lag| -> Result<_> {
            let lag = lag.get();
            let extent = samples.checked_sub(lag).ok_or_else(|| {
                Error::validation(format!(
                    "macro prior waveform variogram lag {lag} requires more than {samples} samples"
                ))
            })?;
            let increments = |waveform: &Tensor<3>| {
                (waveform.clone().narrow(2, lag, extent) - waveform.clone().narrow(2, 0, extent))
                    .abs()
            };
            Ok(unbiased_squared_expectation_error(
                increments(&target),
                increments(&first),
                increments(&second),
            )
            .mean()
            .mul_scalar((1.0 / lag as f64) / weight_sum))
        })
        .try_fold(None, |sum, term| {
            let term = term?;
            Ok::<_, Error>(Some(match sum {
                Some(sum) => sum + term,
                None => term,
            }))
        })?
        .ok_or_else(|| Error::validation("macro prior waveform variogram has no lag policy"))
}

pub(in crate::detail::macro_prior) fn unbiased_squared_expectation_error<const D: usize>(
    target: Tensor<D>,
    first: Tensor<D>,
    second: Tensor<D>,
) -> Tensor<D> {
    (target.clone() - first) * (target - second)
}

fn validate_physical_energy_inputs(
    first: &BandSignalSet,
    second: &BandSignalSet,
    target: &BandSignalSet,
    normalization: &HaarNormalization,
) -> Result<()> {
    let fingerprint = normalization.fingerprint();
    if first.normalization() != fingerprint
        || second.normalization() != fingerprint
        || target.normalization() != fingerprint
        || first.original_len() != token_waveform_samples()
        || second.original_len() != first.original_len()
        || target.original_len() != first.original_len()
        || second.batch() != first.batch()
        || target.batch() != first.batch()
        || second.frames() != first.frames()
        || target.frames() != first.frames()
    {
        return Err(Error::validation(
            "macro prior physical energy-score samples and target identities differ",
        ));
    }
    let device = first.device();
    second.validate_device(&device)?;
    target.validate_device(&device)?;
    Ok(())
}
