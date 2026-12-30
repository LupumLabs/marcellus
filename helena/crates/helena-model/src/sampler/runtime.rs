use burn::prelude::*;
use burn::tensor::TensorData;
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use rand_distr::StandardNormal;

use helena::{Error, Result};

/// Build a `[frames, width]` device tensor by repeating `row` per frame.
pub(super) fn broadcast_rows(
    row: &[f32],
    frames: usize,
    width: usize,
    device: &Device,
) -> Tensor<2> {
    let mut data = Vec::with_capacity(frames * width);
    for _ in 0..frames {
        data.extend_from_slice(row);
    }
    Tensor::<2>::from_data(TensorData::new(data, [frames, width]), device)
}

/// Initial standardized noise canvas for one generation call.
pub(super) fn initial_noise(count: usize, temperature: f32, seed: Option<u64>) -> Result<Vec<f32>> {
    if temperature == 0.0 {
        return Ok(vec![0.0; count]);
    }
    let mut rng = match seed {
        Some(seed) => StdRng::seed_from_u64(seed),
        None => StdRng::try_from_os_rng().map_err(|e| {
            Error::Io(std::io::Error::other(format!(
                "OS entropy unavailable for unseeded generation: {e}"
            )))
        })?,
    };
    Ok((0..count)
        .map(|_| temperature * rng.sample::<f32, _>(StandardNormal))
        .collect())
}
