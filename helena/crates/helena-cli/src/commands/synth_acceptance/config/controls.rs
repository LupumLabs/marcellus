use helena::{Error, Result, Tensor};
use helena_infer::{ControlPath, ControlSweep, SensitivityProbe};
use serde::Deserialize;

use super::nonzero;

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SweepConfig {
    axis: usize,
    low: f32,
    high: f32,
    steps: usize,
    chunk_latent_frames: usize,
}

impl SweepConfig {
    pub(super) fn build(&self, index: usize) -> Result<ControlSweep> {
        ControlSweep::new(
            self.axis,
            self.low,
            self.high,
            nonzero(self.steps, format!("sweep {index} steps").as_str())?,
            nonzero(
                self.chunk_latent_frames,
                format!("sweep {index} chunk_latent_frames").as_str(),
            )?,
        )
    }
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SensitivityConfig {
    control_points: Vec<Vec<f32>>,
    epsilon: f32,
    chunk_latent_frames: usize,
}

impl SensitivityConfig {
    pub(super) fn build(&self) -> Result<SensitivityProbe> {
        SensitivityProbe::new(
            ControlPath::new(control_matrix(
                &self.control_points,
                "sensitivity control_points",
            )?)?,
            self.epsilon,
            nonzero(self.chunk_latent_frames, "sensitivity chunk_latent_frames")?,
        )
    }
}

fn control_matrix(rows: &[Vec<f32>], label: &str) -> Result<Tensor> {
    let Some(first) = rows.first() else {
        return Err(Error::validation(format!("{label} needs at least one row")));
    };
    let cols = first.len();
    let len = rows
        .len()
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
        data.extend_from_slice(row);
    }
    Tensor::new([rows.len(), cols], data)
}
