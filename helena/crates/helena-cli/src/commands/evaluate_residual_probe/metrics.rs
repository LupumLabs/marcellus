use helena::{Error, Pcm, Result};

use crate::commands::vae_reconstruct::metrics::reconstruction_responsiveness;
use crate::reports::{
    ResidualProbeAttributedComponentReport, ResidualProbeAttributionReport,
    ResidualProbeControlReport, ResidualProbeFitReport, ResidualProbePairReport,
    ResidualProbeReconstructionSummaryReport, ResidualProbeStreamingReport,
    ResidualProbeWaveformSummaryReport,
};

use super::controls::ResidualProbeControl;

pub(in crate::commands) fn target_residuals(targets: &[Pcm], carriers: &[Pcm]) -> Result<Vec<Pcm>> {
    paired_map(targets, carriers, "target residual", |target, carrier| {
        target - carrier
    })
}

pub(in crate::commands) fn reconstructions(
    carriers: &[Pcm],
    residuals: &[Pcm],
) -> Result<Vec<Pcm>> {
    paired_map(
        carriers,
        residuals,
        "probe reconstruction",
        |carrier, residual| carrier + residual,
    )
}

pub(super) fn control_report(
    control: ResidualProbeControl,
    originals: &[Pcm],
    target_residuals: &[Pcm],
    reconstructions: &[Pcm],
    residuals: &[Pcm],
) -> Result<ResidualProbeControlReport> {
    named_control_report(
        control.as_str(),
        control.definition(),
        originals,
        target_residuals,
        reconstructions,
        residuals,
    )
}

pub(in crate::commands) fn named_control_report(
    control: &str,
    definition: &str,
    originals: &[Pcm],
    target_residuals: &[Pcm],
    reconstructions: &[Pcm],
    residuals: &[Pcm],
) -> Result<ResidualProbeControlReport> {
    ensure_equal_count("control", originals, target_residuals)?;
    ensure_equal_count("control", originals, reconstructions)?;
    ensure_equal_count("control", originals, residuals)?;
    let pairs = originals
        .iter()
        .zip(target_residuals)
        .zip(reconstructions)
        .zip(residuals)
        .enumerate()
        .map(
            |(index, (((original, target_residual), reconstruction), residual))| {
                pair_report(index, original, target_residual, reconstruction, residual)
            },
        )
        .collect::<Result<Vec<_>>>()?;
    Ok(ResidualProbeControlReport {
        control: control.to_owned(),
        definition: definition.to_owned(),
        residual: waveform_summary(residuals)?,
        residual_fit: fit_summary(target_residuals, residuals)?,
        reconstruction: reconstruction_summary(&pairs),
        responsiveness: reconstruction_responsiveness(originals, reconstructions)?,
        pairs,
    })
}

pub(super) fn attribution_report(
    target_residuals: &[Pcm],
    full: &[Pcm],
    bias_only: &[Pcm],
    weight_conditioned_effect: &[Pcm],
) -> Result<ResidualProbeAttributionReport> {
    ensure_equal_count("probe attribution", full, bias_only)?;
    ensure_equal_count("probe attribution", full, weight_conditioned_effect)?;
    ensure_equal_count("probe attribution", full, target_residuals)?;
    Ok(ResidualProbeAttributionReport {
        bias_only: attributed_component(target_residuals, bias_only)?,
        weight_conditioned_effect: attributed_component(
            target_residuals,
            weight_conditioned_effect,
        )?,
    })
}

pub(super) fn streaming_report(
    block_frames: usize,
    full: &[Pcm],
    streamed: &[Pcm],
) -> Result<ResidualProbeStreamingReport> {
    ensure_equal_count("probe streaming", full, streamed)?;
    let mut max_abs = 0.0f64;
    let mut sum_sq = 0.0f64;
    let mut samples = 0usize;
    for (full, streamed) in full.iter().zip(streamed) {
        validate_same_shape(full, streamed, "probe streaming")?;
        for (&full, &streamed) in full.samples().iter().zip(streamed.samples()) {
            let difference = (f64::from(full) - f64::from(streamed)).abs();
            max_abs = max_abs.max(difference);
            sum_sq += difference * difference;
            samples += 1;
        }
    }
    Ok(ResidualProbeStreamingReport {
        block_frames,
        max_abs_difference: max_abs,
        rms_difference: (sum_sq / samples.max(1) as f64).sqrt(),
    })
}

pub(in crate::commands) fn attributed_component(
    targets: &[Pcm],
    candidates: &[Pcm],
) -> Result<ResidualProbeAttributedComponentReport> {
    Ok(ResidualProbeAttributedComponentReport {
        waveform: waveform_summary(candidates)?,
        residual_fit: fit_summary(targets, candidates)?,
        target_residual_responsiveness: reconstruction_responsiveness(targets, candidates)?,
    })
}

pub(in crate::commands) fn waveform_difference(
    references: &[Pcm],
    candidates: &[Pcm],
) -> Result<crate::reports::WaveformDifferenceReport> {
    ensure_equal_count("waveform difference", references, candidates)?;
    let mut max_abs = 0.0f64;
    let mut sum_sq = 0.0f64;
    let mut samples = 0usize;
    for (reference, candidate) in references.iter().zip(candidates) {
        validate_same_shape(reference, candidate, "waveform difference")?;
        for (&reference, &candidate) in reference.samples().iter().zip(candidate.samples()) {
            let difference = f64::from(reference) - f64::from(candidate);
            max_abs = max_abs.max(difference.abs());
            sum_sq += difference * difference;
            samples += 1;
        }
    }
    Ok(crate::reports::WaveformDifferenceReport {
        max_abs_difference: max_abs,
        rms_difference: (sum_sq / samples.max(1) as f64).sqrt(),
    })
}

fn pair_report(
    index: usize,
    original: &Pcm,
    target_residual: &Pcm,
    reconstruction: &Pcm,
    predicted_residual: &Pcm,
) -> Result<ResidualProbePairReport> {
    validate_same_shape(original, reconstruction, "probe reconstruction")?;
    validate_same_shape(target_residual, predicted_residual, "probe residual fit")?;
    let original_rms = rms(original.samples());
    let reconstruction_rms = rms(reconstruction.samples());
    let error_rms = difference_rms(original.samples(), reconstruction.samples());
    let target_residual_rms = rms(target_residual.samples());
    let predicted_residual_rms = rms(predicted_residual.samples());
    let residual_fit_error_rms =
        difference_rms(target_residual.samples(), predicted_residual.samples());
    Ok(ResidualProbePairReport {
        index,
        original_rms,
        reconstruction_rms,
        reconstruction_to_original_rms_ratio: finite_ratio(reconstruction_rms, original_rms),
        error_rms,
        error_to_original_rms_ratio: finite_ratio(error_rms, original_rms),
        target_residual_rms,
        predicted_residual_rms,
        residual_fit_error_rms,
        residual_fit_error_to_target_rms_ratio: finite_ratio(
            residual_fit_error_rms,
            target_residual_rms,
        ),
        residual_zero_lag_correlation: centered_correlation(
            target_residual.samples(),
            predicted_residual.samples(),
        ),
    })
}

fn reconstruction_summary(
    pairs: &[ResidualProbePairReport],
) -> ResidualProbeReconstructionSummaryReport {
    ResidualProbeReconstructionSummaryReport {
        mean_original_rms: mean(pairs.iter().map(|pair| pair.original_rms)),
        mean_reconstruction_rms: mean(pairs.iter().map(|pair| pair.reconstruction_rms)),
        mean_error_rms: mean(pairs.iter().map(|pair| pair.error_rms)),
        mean_reconstruction_to_original_rms_ratio: mean_options(
            pairs
                .iter()
                .map(|pair| pair.reconstruction_to_original_rms_ratio),
        ),
        mean_error_to_original_rms_ratio: mean_options(
            pairs.iter().map(|pair| pair.error_to_original_rms_ratio),
        ),
    }
}

fn waveform_summary(waveforms: &[Pcm]) -> Result<ResidualProbeWaveformSummaryReport> {
    if waveforms.is_empty() {
        return Err(Error::validation(
            "residual-probe waveform summary needs at least one waveform",
        ));
    }
    let values = waveforms
        .iter()
        .map(|waveform| rms(waveform.samples()))
        .collect::<Vec<_>>();
    let mean_rms = mean(values.iter().copied());
    let min_rms = values.iter().copied().fold(f64::INFINITY, f64::min);
    let max_rms = values.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    Ok(ResidualProbeWaveformSummaryReport {
        mean_rms,
        min_rms,
        max_rms,
        relative_range: finite_ratio(max_rms - min_rms, mean_rms),
    })
}

fn fit_summary(targets: &[Pcm], candidates: &[Pcm]) -> Result<ResidualProbeFitReport> {
    ensure_equal_count("residual fit", targets, candidates)?;
    if targets.is_empty() {
        return Err(Error::validation(
            "residual fit needs at least one target and candidate",
        ));
    }
    let mut target_rms = Vec::with_capacity(targets.len());
    let mut error_rms = Vec::with_capacity(targets.len());
    let mut correlations = Vec::with_capacity(targets.len());
    for (target, candidate) in targets.iter().zip(candidates) {
        validate_same_shape(target, candidate, "residual fit")?;
        target_rms.push(rms(target.samples()));
        error_rms.push(difference_rms(target.samples(), candidate.samples()));
        correlations.push(centered_correlation(target.samples(), candidate.samples()));
    }
    let mean_target_residual_rms = mean(target_rms.into_iter());
    let mean_error_rms = mean(error_rms.into_iter());
    Ok(ResidualProbeFitReport {
        mean_target_residual_rms,
        mean_error_rms,
        normalized_error: finite_ratio(mean_error_rms, mean_target_residual_rms),
        mean_zero_lag_correlation: mean(correlations.into_iter()),
    })
}

fn paired_map(
    left: &[Pcm],
    right: &[Pcm],
    label: &str,
    operation: impl Fn(f32, f32) -> f32,
) -> Result<Vec<Pcm>> {
    ensure_equal_count(label, left, right)?;
    left.iter()
        .zip(right)
        .map(|(left, right)| {
            validate_same_shape(left, right, label)?;
            Pcm::new(
                left.rate(),
                left.layout(),
                left.samples()
                    .iter()
                    .zip(right.samples())
                    .map(|(&left, &right)| operation(left, right))
                    .collect(),
            )
        })
        .collect()
}

fn ensure_equal_count(label: &str, left: &[Pcm], right: &[Pcm]) -> Result<()> {
    if left.len() != right.len() {
        return Err(Error::validation(format!(
            "{label} has {} left waveform(s) and {} right waveform(s)",
            left.len(),
            right.len()
        )));
    }
    Ok(())
}

fn validate_same_shape(left: &Pcm, right: &Pcm, label: &str) -> Result<()> {
    if left.rate() != right.rate()
        || left.layout() != right.layout()
        || left.frames() != right.frames()
    {
        return Err(Error::validation(format!(
            "{label} waveforms must share sample rate, layout, and frame count"
        )));
    }
    Ok(())
}

fn rms(samples: &[f32]) -> f64 {
    let sum_sq = samples
        .iter()
        .map(|&value| f64::from(value) * f64::from(value))
        .sum::<f64>();
    (sum_sq / samples.len().max(1) as f64).sqrt()
}

fn difference_rms(left: &[f32], right: &[f32]) -> f64 {
    let sum_sq = left
        .iter()
        .zip(right)
        .map(|(&left, &right)| {
            let difference = f64::from(left) - f64::from(right);
            difference * difference
        })
        .sum::<f64>();
    (sum_sq / left.len().max(1) as f64).sqrt()
}

fn centered_correlation(left: &[f32], right: &[f32]) -> f64 {
    let samples = left.len().min(right.len());
    if samples == 0 {
        return 0.0;
    }
    let left_mean = left
        .iter()
        .take(samples)
        .map(|&v| f64::from(v))
        .sum::<f64>()
        / samples as f64;
    let right_mean = right
        .iter()
        .take(samples)
        .map(|&v| f64::from(v))
        .sum::<f64>()
        / samples as f64;
    let mut dot = 0.0;
    let mut left_energy = 0.0;
    let mut right_energy = 0.0;
    for (&left, &right) in left.iter().zip(right).take(samples) {
        let left = f64::from(left) - left_mean;
        let right = f64::from(right) - right_mean;
        dot += left * right;
        left_energy += left * left;
        right_energy += right * right;
    }
    let denominator = (left_energy * right_energy).sqrt();
    if denominator > 0.0 {
        (dot / denominator).clamp(-1.0, 1.0)
    } else {
        0.0
    }
}

fn finite_ratio(numerator: f64, denominator: f64) -> Option<f64> {
    (denominator > 0.0).then_some(numerator / denominator)
}

fn mean(values: impl Iterator<Item = f64>) -> f64 {
    let (sum, count) = values.fold((0.0, 0usize), |(sum, count), value| {
        (sum + value, count + 1)
    });
    sum / count.max(1) as f64
}

fn mean_options(values: impl Iterator<Item = Option<f64>>) -> Option<f64> {
    let values = values.collect::<Option<Vec<_>>>()?;
    Some(mean(values.into_iter()))
}

#[cfg(test)]
mod tests {
    use helena::{ChannelLayout, SampleRate};

    use super::*;

    fn pcm(samples: Vec<f32>) -> Pcm {
        Pcm::new(
            SampleRate::try_from(48_000).unwrap(),
            ChannelLayout::Mono,
            samples,
        )
        .unwrap()
    }

    #[test]
    fn perfect_residual_fit_has_zero_normalized_error() {
        let target = vec![pcm(vec![1.0, -1.0, 0.5, -0.5])];
        let report = fit_summary(&target, &target).unwrap();

        assert_eq!(report.normalized_error, Some(0.0));
        assert!((report.mean_zero_lag_correlation - 1.0).abs() < 1e-12);
    }

    #[test]
    fn zero_candidate_is_the_normalized_unit_baseline() {
        let target = vec![pcm(vec![1.0, -1.0, 0.5, -0.5])];
        let zero = vec![pcm(vec![0.0; 4])];
        let report = fit_summary(&target, &zero).unwrap();

        assert_eq!(report.normalized_error, Some(1.0));
        assert_eq!(report.mean_zero_lag_correlation, 0.0);
    }

    #[test]
    fn waveform_relative_range_uses_mean_scale() {
        let report = waveform_summary(&[pcm(vec![1.0, -1.0]), pcm(vec![2.0, -2.0])]).unwrap();

        assert!((report.mean_rms - 1.5).abs() < 1e-12);
        assert!((report.relative_range.unwrap() - 2.0 / 3.0).abs() < 1e-12);
    }
}
