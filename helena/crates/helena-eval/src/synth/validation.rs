use helena::{Error, Result};

pub(super) fn checked_matrix_len(rows: usize, cols: usize, label: &str) -> Result<usize> {
    rows.checked_mul(cols)
        .ok_or_else(|| Error::validation(format!("{label} shape {rows}x{cols} overflows usize")))
}

pub(super) fn validate_matrix(values: &[f64], rows: usize, cols: usize, label: &str) -> Result<()> {
    let expected = checked_matrix_len(rows, cols, label)?;
    if values.len() != expected {
        return Err(Error::validation(format!(
            "{label} has {} value(s), expected {rows}x{cols} = {expected}",
            values.len()
        )));
    }
    validate_finite(values, label)
}

pub(super) fn validate_finite(values: &[f64], label: &str) -> Result<()> {
    for (index, value) in values.iter().enumerate() {
        if !value.is_finite() {
            return Err(Error::validation(format!(
                "{label} value {index} must be finite"
            )));
        }
    }
    Ok(())
}

pub(super) fn validate_nonnegative(values: &[f64], label: &str) -> Result<()> {
    validate_finite(values, label)?;
    for (index, value) in values.iter().enumerate() {
        if *value < 0.0 {
            return Err(Error::validation(format!(
                "{label} value {index} must be non-negative"
            )));
        }
    }
    Ok(())
}

pub(super) fn finite_metric(value: f64, label: &str) -> Result<f64> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(Error::validation(format!("{label} must be finite")))
    }
}

pub(super) fn mean(values: &[f64]) -> f64 {
    debug_assert!(!values.is_empty());
    values.iter().sum::<f64>() / values.len() as f64
}

pub(super) fn population_stddev(values: &[f64], mean: f64) -> f64 {
    debug_assert!(!values.is_empty());
    let variance = values
        .iter()
        .map(|value| {
            let centered = *value - mean;
            centered * centered
        })
        .sum::<f64>()
        / values.len() as f64;
    variance.sqrt()
}

pub(super) fn coefficient_of_variation(stddev: f64, mean: f64) -> f64 {
    if mean == 0.0 { 0.0 } else { stddev / mean }
}

pub(super) fn l2_norm(values: &[f64]) -> f64 {
    values.iter().map(|value| value * value).sum::<f64>().sqrt()
}
