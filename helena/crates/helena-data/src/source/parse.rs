use helena::{Error, Result, Tensor};

/// Parse a JSON array of numbers into a rank-1 feature tensor.
///
/// Source bytes are untrusted, so the shape and finiteness gates stay here
/// (they are not the core's job): an empty vector and any non-finite value are
/// rejected before the tensor is built.
pub(super) fn parse_vector(bytes: &[u8]) -> Result<Tensor> {
    let values: Vec<f32> = serde_json::from_slice(bytes)?;
    if values.is_empty() {
        return Err(Error::validation("source item has no features"));
    }
    ensure_finite(&values)?;
    Ok(Tensor::vector(values))
}

/// Parse a JSON array-of-arrays into a `[steps, channels]` feature tensor.
///
/// Rejects an empty matrix, a zero-channel matrix, and a ragged matrix (rows of
/// unequal width) — the untrusted-bytes gate the core tensor constructor does
/// not perform for us — then proves finiteness before building the tensor.
pub(super) fn parse_matrix(bytes: &[u8]) -> Result<Tensor> {
    let rows: Vec<Vec<f32>> = serde_json::from_slice(bytes)?;
    let steps = rows.len();
    if steps == 0 {
        return Err(Error::validation("time-series item has no steps"));
    }
    let channels = rows[0].len();
    if channels == 0 {
        return Err(Error::validation("time-series item has zero channels"));
    }
    let mut flat = Vec::with_capacity(steps * channels);
    for (i, row) in rows.iter().enumerate() {
        if row.len() != channels {
            return Err(Error::validation(format!(
                "time-series row {i} has {} channels, expected {channels}",
                row.len()
            )));
        }
        flat.extend_from_slice(row);
    }
    ensure_finite(&flat)?;
    Tensor::new([steps, channels], flat)
}

/// Reject a slice carrying any NaN or infinity, as [`Error::NonFinite`].
fn ensure_finite(values: &[f32]) -> Result<()> {
    if values.iter().all(|x| x.is_finite()) {
        Ok(())
    } else {
        Err(Error::NonFinite {
            context: "source item features",
        })
    }
}
