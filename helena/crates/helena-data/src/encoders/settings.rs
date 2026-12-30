use std::num::NonZeroUsize;

use helena::config::DataEncoderSpec;
use helena::{Error, Metadata, Result};

pub(super) fn finite_f32(extra: &Metadata, key: &str) -> Result<Option<f32>> {
    let Some(value) = extra.get(key) else {
        return Ok(None);
    };
    let f = value
        .as_f64()
        .map(|f| f as f32)
        .ok_or_else(|| Error::validation(format!("data_encoder.{key} must be a number")))?;
    if !f.is_finite() {
        return Err(Error::validation(format!(
            "data_encoder.{key} must be finite, got {f}"
        )));
    }
    Ok(Some(f))
}

pub(super) fn require_latent_dim(config: &DataEncoderSpec, expected: usize) -> Result<()> {
    if config.latent_dim().get() != expected {
        return Err(Error::validation(format!(
            "data_encoder.latent_dim {} does not match the {:?} encoder's output width {expected}",
            config.latent_dim(),
            config.kind()
        )));
    }
    Ok(())
}

pub(super) fn required_nonzero_usize(extra: &Metadata, key: &str) -> Result<NonZeroUsize> {
    let value = extra
        .get(key)
        .ok_or_else(|| Error::validation(format!("data_encoder.{key} is required")))?;
    let n = value
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| {
            Error::validation(format!("data_encoder.{key} must be a non-negative integer"))
        })?;
    NonZeroUsize::new(n)
        .ok_or_else(|| Error::validation(format!("data_encoder.{key} must be greater than zero")))
}
