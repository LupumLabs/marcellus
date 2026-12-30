use helena::{Error, Result};
use helena_model::WaveformFrameCoordinate;

use super::latent::validate_latent_table_shape;

/// Per-frame coordinate context for direct waveform overfit training.
#[derive(Clone, Debug)]
pub struct WaveformMlpFrameContext {
    coordinates: Vec<WaveformFrameCoordinate>,
}

impl WaveformMlpFrameContext {
    /// A validated coordinate context with one coordinate per target frame.
    pub fn new(coordinates: Vec<WaveformFrameCoordinate>) -> Result<Self> {
        if coordinates.is_empty() {
            return Err(Error::validation(
                "waveform_mlp frame context must contain at least one frame",
            ));
        }
        Ok(Self { coordinates })
    }

    /// Context whose local and global timelines are the same full target.
    pub fn global(frames: usize) -> Result<Self> {
        let mut coordinates = Vec::with_capacity(frames);
        for frame in 0..frames {
            coordinates.push(WaveformFrameCoordinate::global(frames, frame)?);
        }
        Self::new(coordinates)
    }

    /// Frame count described by this context.
    pub fn frames(&self) -> usize {
        self.coordinates.len()
    }

    /// Coordinates in target-frame order.
    pub fn coordinates(&self) -> &[WaveformFrameCoordinate] {
        &self.coordinates
    }

    pub(super) fn sampled_coordinates(
        &self,
        frame_indices: &[usize],
    ) -> Result<Vec<WaveformFrameCoordinate>> {
        if frame_indices.is_empty() {
            return Err(Error::validation(
                "waveform_mlp sampled frame context must not be empty",
            ));
        }
        let mut coordinates = Vec::with_capacity(frame_indices.len());
        for &frame in frame_indices {
            let coordinate = self.coordinates.get(frame).ok_or_else(|| {
                Error::validation(format!(
                    "waveform_mlp sampled frame index {frame} exceeds frame context length {}",
                    self.coordinates.len()
                ))
            })?;
            coordinates.push(*coordinate);
        }
        Ok(coordinates)
    }
}

/// Per-frame context for auto-decoder training: coordinates plus a learned
/// latent-row index for each target frame.
#[derive(Clone, Debug)]
pub struct WaveformAutoDecoderFrameContext {
    coordinates: Vec<WaveformFrameCoordinate>,
    latent_indices: Vec<usize>,
    latent_count: usize,
}

impl WaveformAutoDecoderFrameContext {
    /// Validate one coordinate and one latent index per target frame.
    pub fn new(
        coordinates: Vec<WaveformFrameCoordinate>,
        latent_indices: Vec<usize>,
        latent_count: usize,
    ) -> Result<Self> {
        if coordinates.is_empty() {
            return Err(Error::validation(
                "waveform_auto_decoder frame context must contain at least one frame",
            ));
        }
        if coordinates.len() != latent_indices.len() {
            return Err(Error::validation(format!(
                "waveform_auto_decoder has {} coordinate row(s) but {} latent index row(s)",
                coordinates.len(),
                latent_indices.len()
            )));
        }
        validate_latent_table_shape(latent_count, 1)?;
        if let Some((position, &index)) = latent_indices
            .iter()
            .enumerate()
            .find(|&(_, &index)| index >= latent_count)
        {
            return Err(Error::validation(format!(
                "waveform_auto_decoder latent index {index} at frame position {position} \
                 exceeds latent_count {latent_count}"
            )));
        }
        Ok(Self {
            coordinates,
            latent_indices,
            latent_count,
        })
    }

    /// Frame count described by this context.
    pub fn frames(&self) -> usize {
        self.coordinates.len()
    }

    /// Learned latent rows available to this context.
    pub fn latent_count(&self) -> usize {
        self.latent_count
    }

    /// Coordinates in target-frame order.
    pub fn coordinates(&self) -> &[WaveformFrameCoordinate] {
        &self.coordinates
    }

    /// Latent row indices in target-frame order.
    pub fn latent_indices(&self) -> &[usize] {
        &self.latent_indices
    }

    pub(super) fn sampled(
        &self,
        frame_indices: &[usize],
    ) -> Result<(Vec<WaveformFrameCoordinate>, Vec<usize>)> {
        if frame_indices.is_empty() {
            return Err(Error::validation(
                "waveform_auto_decoder sampled frame context must not be empty",
            ));
        }
        let mut coordinates = Vec::with_capacity(frame_indices.len());
        let mut latent_indices = Vec::with_capacity(frame_indices.len());
        for &frame in frame_indices {
            let coordinate = self.coordinates.get(frame).ok_or_else(|| {
                Error::validation(format!(
                    "waveform_auto_decoder sampled frame index {frame} exceeds frame context length {}",
                    self.coordinates.len()
                ))
            })?;
            let latent_index = *self.latent_indices.get(frame).ok_or_else(|| {
                Error::validation(format!(
                    "waveform_auto_decoder sampled frame index {frame} exceeds latent-index length {}",
                    self.latent_indices.len()
                ))
            })?;
            coordinates.push(*coordinate);
            latent_indices.push(latent_index);
        }
        Ok((coordinates, latent_indices))
    }
}
