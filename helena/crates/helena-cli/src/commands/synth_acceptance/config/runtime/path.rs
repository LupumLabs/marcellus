use std::num::NonZeroUsize;

use helena::{Error, Result, Tensor};

pub(super) const MAX_RUNTIME_LATENT_FRAMES: usize = 65_536;

pub(super) fn held_control_matrix(
    rows: &[Vec<f32>],
    hold_latent_frames: NonZeroUsize,
    label: &str,
) -> Result<Tensor> {
    let Some(first) = rows.first() else {
        return Err(Error::validation(format!("{label} needs at least one row")));
    };
    let cols = first.len();
    let hold = hold_latent_frames.get();
    let frames = rows
        .len()
        .checked_mul(hold)
        .ok_or_else(|| Error::validation(format!("{label} held frame count overflows usize")))?;
    if frames > MAX_RUNTIME_LATENT_FRAMES {
        return Err(Error::validation(format!(
            "{label} expands to {frames} latent frame(s), limit is {MAX_RUNTIME_LATENT_FRAMES}"
        )));
    }
    let len = frames
        .checked_mul(cols)
        .ok_or_else(|| Error::validation(format!("{label} shape overflows usize")))?;
    let mut data = Vec::with_capacity(len);
    for (row_index, row) in rows.iter().enumerate() {
        if row.len() != cols {
            return Err(Error::validation(format!(
                "{label} row {row_index} has {} value(s), expected {cols}",
                row.len()
            )));
        }
        for _ in 0..hold {
            data.extend_from_slice(row);
        }
    }
    Tensor::new([frames, cols], data)
}
