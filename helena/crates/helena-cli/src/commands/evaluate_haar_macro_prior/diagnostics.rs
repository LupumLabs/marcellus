use helena::{Error, Result};
use helena_infer::{
    HaarMacroPriorEvaluation, HaarMacroPriorPhysicalEvaluation, HaarMacroPriorTokenDiagnostics,
};
use helena_model::HaarMacroPriorCalibrationDiagnostics;

use crate::reports::{
    HaarMacroPriorCalibrationPositionReport, HaarMacroPriorTokenDiagnosticPositionReport,
    HaarMacroPriorTokenDiagnosticSeriesReport,
};

pub(super) fn physical_token_diagnostic_reports(
    evaluated: &[HaarMacroPriorPhysicalEvaluation],
    seeds: &[u64],
    target_tokens: usize,
) -> Result<Vec<HaarMacroPriorTokenDiagnosticSeriesReport>> {
    if evaluated
        .iter()
        .any(|item| item.samples().len() != seeds.len())
    {
        return Err(Error::validation(
            "physical diagnostic sample count does not match the seed policy",
        ));
    }
    let mut reports = Vec::with_capacity(2 * seeds.len());
    for (sample_index, seed) in seeds.iter().enumerate() {
        reports.push(token_diagnostic_series(
            &format!("teacher_forced_seed_{seed}"),
            evaluated
                .iter()
                .map(|item| item.samples()[sample_index].teacher_forced_token_diagnostics()),
            target_tokens,
        )?);
        reports.push(token_diagnostic_series(
            &format!("prior_seed_{seed}"),
            evaluated
                .iter()
                .map(|item| item.samples()[sample_index].autoregressive_token_diagnostics()),
            target_tokens,
        )?);
    }
    Ok(reports)
}

pub(super) fn token_diagnostic_reports(
    evaluated: &[HaarMacroPriorEvaluation],
    seeds: &[u64],
    target_tokens: usize,
) -> Result<Vec<HaarMacroPriorTokenDiagnosticSeriesReport>> {
    if evaluated
        .iter()
        .any(|item| item.samples().len() != seeds.len())
    {
        return Err(Error::validation(
            "macro prior diagnostic sample count does not match the seed policy",
        ));
    }
    let mut reports = Vec::new();
    reports
        .try_reserve_exact(2 + seeds.len())
        .map_err(|error| {
            Error::validation(format!(
                "cannot allocate macro prior diagnostic reports: {error}"
            ))
        })?;
    reports.push(token_diagnostic_series(
        "teacher_forced",
        evaluated
            .iter()
            .map(HaarMacroPriorEvaluation::teacher_forced_token_diagnostics),
        target_tokens,
    )?);
    reports.push(token_diagnostic_series(
        "prior_mean",
        evaluated
            .iter()
            .map(HaarMacroPriorEvaluation::deterministic_mean_token_diagnostics),
        target_tokens,
    )?);
    for (sample_index, seed) in seeds.iter().enumerate() {
        reports.push(token_diagnostic_series(
            &format!("prior_seed_{seed}"),
            evaluated
                .iter()
                .map(|item| item.samples()[sample_index].token_diagnostics()),
            target_tokens,
        )?);
    }
    Ok(reports)
}

fn token_diagnostic_series<'a>(
    control: &str,
    diagnostics: impl Iterator<Item = &'a [HaarMacroPriorTokenDiagnostics]>,
    target_tokens: usize,
) -> Result<HaarMacroPriorTokenDiagnosticSeriesReport> {
    let diagnostics = diagnostics.collect::<Vec<_>>();
    if diagnostics.is_empty() || diagnostics.iter().any(|items| items.len() != target_tokens) {
        return Err(Error::validation(format!(
            "macro prior {control} diagnostics do not match the evaluation denominator"
        )));
    }
    let mean = |values: &[f32]| {
        values.iter().map(|&value| f64::from(value)).sum::<f64>() / values.len() as f64
    };
    let mut positions = Vec::new();
    positions
        .try_reserve_exact(target_tokens)
        .map_err(|error| {
            Error::validation(format!(
                "cannot allocate macro prior diagnostic positions: {error}"
            ))
        })?;
    for offset in 0..target_tokens {
        let items = diagnostics
            .iter()
            .map(|series| series[offset])
            .collect::<Vec<_>>();
        let values = |field: fn(HaarMacroPriorTokenDiagnostics) -> f32| {
            items.iter().copied().map(field).collect::<Vec<_>>()
        };
        positions.push(HaarMacroPriorTokenDiagnosticPositionReport {
            generated_token: offset + 1,
            excerpts: items.len(),
            mean_location_rms_error: mean(&values(
                HaarMacroPriorTokenDiagnostics::location_rms_error,
            )),
            mean_prediction_rms_error: mean(&values(
                HaarMacroPriorTokenDiagnostics::prediction_rms_error,
            )),
            calibration: aggregate_calibration(control, &items)?,
        });
    }
    Ok(HaarMacroPriorTokenDiagnosticSeriesReport {
        control: control.to_owned(),
        positions,
    })
}

fn aggregate_calibration(
    control: &str,
    items: &[HaarMacroPriorTokenDiagnostics],
) -> Result<Option<HaarMacroPriorCalibrationPositionReport>> {
    let calibrations = items
        .iter()
        .map(|item| item.calibration())
        .collect::<Vec<_>>();
    if calibrations.iter().all(Option::is_none) {
        return Ok(None);
    }
    if calibrations.iter().any(Option::is_none) {
        return Err(Error::validation(format!(
            "macro prior {control} mixes calibrated and deterministic diagnostics"
        )));
    }
    let calibrations = calibrations.into_iter().flatten().collect::<Vec<_>>();
    let mean = |field: fn(HaarMacroPriorCalibrationDiagnostics) -> f32| {
        calibrations
            .iter()
            .copied()
            .map(field)
            .map(f64::from)
            .sum::<f64>()
            / calibrations.len() as f64
    };
    Ok(Some(HaarMacroPriorCalibrationPositionReport {
        mean_negative_log_likelihood: mean(|item| item.negative_log_likelihood()),
        mean_standardized_location_rms_error: mean(|item| item.standardized_location_rms_error()),
        mean_scale: mean(|item| item.mean_scale()),
        minimum_scale: calibrations
            .iter()
            .map(|item| f64::from(item.minimum_scale()))
            .fold(f64::INFINITY, f64::min),
        maximum_scale: calibrations
            .iter()
            .map(|item| f64::from(item.maximum_scale()))
            .fold(f64::NEG_INFINITY, f64::max),
    }))
}
