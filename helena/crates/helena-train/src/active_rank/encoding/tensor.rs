use burn::tensor::TensorData;
use helena::{Error, Result};

const KL_ROUNDOFF_EPS: f64 = 1e-6;

pub(super) fn tensor_vec(data: TensorData) -> Result<Vec<f32>> {
    data.try_to_vec::<f32>().map_err(|err| {
        Error::validation(format!(
            "expected an f32 tensor while collecting VAE active-rank data: {err}"
        ))
    })
}

pub(super) fn tensor_f64_vec_exact(
    data: TensorData,
    expected_len: usize,
    context: &str,
) -> Result<Vec<f64>> {
    let values = tensor_vec(data)?;
    if values.len() != expected_len {
        return Err(Error::validation(format!(
            "{context} emitted {} value(s), expected {expected_len}",
            values.len()
        )));
    }
    values
        .into_iter()
        .map(|value| {
            let value = value as f64;
            if value.is_finite() {
                Ok(value)
            } else {
                Err(Error::validation(format!("{context} must be finite")))
            }
        })
        .collect()
}

pub(in crate::active_rank) fn tensor_kl_vec_exact(
    data: TensorData,
    expected_len: usize,
    context: &str,
    observation_count: usize,
) -> Result<Vec<f64>> {
    let tolerance = KL_ROUNDOFF_EPS * observation_count.max(1) as f64;
    tensor_f64_vec_exact(data, expected_len, context)?
        .into_iter()
        .map(|value| {
            if !value.is_finite() || value < -tolerance {
                return Err(Error::validation(format!(
                    "{context} must be finite and non-negative"
                )));
            }
            Ok(value.max(0.0))
        })
        .collect()
}
