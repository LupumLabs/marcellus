//! Coordinate-to-waveform networks for overfit-capacity probes.
//!
//! This is intentionally outside the VAE stack: no encoder, posterior, KL term, or
//! fixed synth carrier. A validated coordinate feature grid feeds a concrete MLP
//! and the network emits waveform samples directly.

use burn::nn::{Linear, LinearConfig};
use burn::prelude::*;
use burn::tensor::TensorData;
use burn::tensor::activation::relu;
use helena::{Error, Result};

const MAX_CHANNELS: usize = 16;
const MAX_HIDDEN_LAYERS: usize = 16;
const MAX_FOURIER_BANDS: usize = 64;
const MAX_WAVEFORM_LATENT_DIM: usize = 256;
const MAX_WAVEFORM_MLP_FRAMES: usize = 1 << 20;
const MAX_COORDINATE_FEATURES: usize = 128 << 20;

/// Configuration for a coordinate-conditioned waveform MLP.
#[derive(Config, Debug)]
pub struct WaveformMlpConfig {
    /// Output waveform channels.
    pub channels: usize,
    /// Width of every hidden layer.
    pub hidden_dim: usize,
    /// Number of hidden ReLU layers.
    pub hidden_layers: usize,
    /// Sin/cos frequency bands appended to the normalized time coordinate.
    pub fourier_bands: usize,
    /// Optional slower global sin/cos bands appended after local window features.
    ///
    /// `0` preserves the original single-coordinate model. A positive value makes
    /// `fourier_bands` the local-window basis and appends this many global bands.
    #[config(default = 0)]
    pub global_fourier_bands: usize,
    /// Per-frame learned-latent feature width appended after coordinate features.
    ///
    /// `0` is the original coordinate-only model. Positive values are used by the
    /// auto-decoder probe, which supplies one learned latent row per rendered
    /// frame.
    #[config(default = 0)]
    pub latent_dim: usize,
}

impl WaveformMlpConfig {
    /// Coordinate-only feature width for one frame.
    pub fn coordinate_dim(&self) -> usize {
        coordinate_feature_width(self.fourier_bands, self.global_fourier_bands)
    }

    /// Feature width for one frame coordinate.
    pub fn input_dim(&self) -> usize {
        self.coordinate_dim() + self.latent_dim
    }

    /// Check local resource and shape invariants.
    pub fn validate(&self) -> Result<()> {
        if self.channels == 0 || self.channels > MAX_CHANNELS {
            return Err(Error::validation(format!(
                "waveform_mlp channels must be in 1..={MAX_CHANNELS}"
            )));
        }
        if self.hidden_dim == 0 {
            return Err(Error::validation(
                "waveform_mlp hidden_dim must be positive",
            ));
        }
        if self.hidden_layers == 0 || self.hidden_layers > MAX_HIDDEN_LAYERS {
            return Err(Error::validation(format!(
                "waveform_mlp hidden_layers must be in 1..={MAX_HIDDEN_LAYERS}"
            )));
        }
        if self.fourier_bands == 0 || self.fourier_bands > MAX_FOURIER_BANDS {
            return Err(Error::validation(format!(
                "waveform_mlp fourier_bands must be in 1..={MAX_FOURIER_BANDS}"
            )));
        }
        if self.global_fourier_bands > MAX_FOURIER_BANDS {
            return Err(Error::validation(format!(
                "waveform_mlp global_fourier_bands must be in 0..={MAX_FOURIER_BANDS}"
            )));
        }
        if self.latent_dim > MAX_WAVEFORM_LATENT_DIM {
            return Err(Error::validation(format!(
                "waveform_mlp latent_dim must be in 0..={MAX_WAVEFORM_LATENT_DIM}"
            )));
        }
        Ok(())
    }

    /// Build the model on `device`.
    pub fn try_init(&self, device: &Device) -> Result<WaveformMlp> {
        self.validate()?;
        let mut hidden = Vec::with_capacity(self.hidden_layers);
        let mut in_dim = self.input_dim();
        for _ in 0..self.hidden_layers {
            hidden.push(LinearConfig::new(in_dim, self.hidden_dim).init(device));
            in_dim = self.hidden_dim;
        }
        Ok(WaveformMlp {
            hidden,
            output: LinearConfig::new(in_dim, self.channels).init(device),
            channels: self.channels,
            fourier_bands: self.fourier_bands,
            global_fourier_bands: self.global_fourier_bands,
            latent_dim: self.latent_dim,
        })
    }
}

/// Local and global coordinates for one waveform frame.
///
/// `local_*` describes the frame inside the training/render window. `global_*`
/// describes the same frame on the stitched source timeline. The global-only
/// model reads only the global coordinate; local-global models read both.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WaveformFrameCoordinate {
    local_frame: usize,
    local_frames: usize,
    global_frame: usize,
    global_frames: usize,
}

impl WaveformFrameCoordinate {
    /// A validated frame coordinate pair.
    pub fn new(
        local_frame: usize,
        local_frames: usize,
        global_frame: usize,
        global_frames: usize,
    ) -> Result<Self> {
        validate_coordinate("local", local_frames, local_frame)?;
        validate_coordinate("global", global_frames, global_frame)?;
        Ok(Self {
            local_frame,
            local_frames,
            global_frame,
            global_frames,
        })
    }

    /// A coordinate whose local and global timelines are the same full target.
    pub fn global(total_frames: usize, frame: usize) -> Result<Self> {
        Self::new(frame, total_frames, frame, total_frames)
    }
}

/// A fixed Fourier-feature coordinate MLP: `[frames, features] -> [frames, channels]`.
#[derive(Module, Debug)]
pub struct WaveformMlp {
    hidden: Vec<Linear>,
    output: Linear,
    channels: usize,
    fourier_bands: usize,
    global_fourier_bands: usize,
    latent_dim: usize,
}

impl WaveformMlp {
    /// Output channel count.
    pub fn channels(&self) -> usize {
        self.channels
    }

    /// Number of sin/cos coordinate bands.
    pub fn fourier_bands(&self) -> usize {
        self.fourier_bands
    }

    /// Number of slower global sin/cos coordinate bands, or `0` for global-only.
    pub fn global_fourier_bands(&self) -> usize {
        self.global_fourier_bands
    }

    /// Learned-latent feature width appended after coordinate features.
    pub fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    /// Coordinate-only feature width for one frame.
    pub fn coordinate_dim(&self) -> usize {
        coordinate_feature_width(self.fourier_bands, self.global_fourier_bands)
    }

    /// Feature width for one frame coordinate.
    pub fn input_dim(&self) -> usize {
        self.coordinate_dim() + self.latent_dim
    }

    /// The model parameter device.
    pub fn device(&self) -> Device {
        self.output.weight.lazy_device()
    }

    /// Host-side normalized coordinate features for `frames` samples.
    ///
    /// The first column is `t ∈ [-1, 1]`. Each Fourier band appends
    /// `sin(πkt), cos(πkt)`, giving the MLP direct access to periodic structure
    /// while preserving a bounded, deterministic trust-boundary allocation.
    pub fn coordinate_features(&self, frames: usize) -> Result<Vec<f32>> {
        coordinate_features(frames, self.fourier_bands, self.global_fourier_bands)
    }

    /// Host-side features for selected frame indices on the full target timeline.
    pub fn coordinate_features_for_frames(
        &self,
        total_frames: usize,
        frame_indices: &[usize],
    ) -> Result<Vec<f32>> {
        coordinate_features_for_frames(
            total_frames,
            self.fourier_bands,
            self.global_fourier_bands,
            frame_indices,
        )
    }

    /// Host-side features for explicit local/global frame coordinates.
    pub fn coordinate_features_for_coordinates(
        &self,
        coordinates: &[WaveformFrameCoordinate],
    ) -> Result<Vec<f32>> {
        coordinate_features_for_coordinates(
            coordinates,
            self.fourier_bands,
            self.global_fourier_bands,
        )
    }

    /// Forward precomputed coordinate features.
    pub fn forward(&self, x: Tensor<2>) -> Result<Tensor<2>> {
        let [rows, width] = x.dims();
        if width != self.input_dim() {
            return Err(Error::shape(
                vec![rows, self.input_dim()],
                vec![rows, width],
            ));
        }
        crate::weights::validate_weight_capacity(self)?;
        crate::validate_module_placement(self, &x.device(), x.dtype())?;
        Ok(self.forward_prevalidated(x))
    }

    fn forward_prevalidated(&self, mut x: Tensor<2>) -> Tensor<2> {
        for layer in &self.hidden {
            x = relu(layer.forward(x));
        }
        self.output.forward(x)
    }

    /// Render `frames` samples on the model's device.
    pub fn forward_frames(&self, frames: usize) -> Result<Tensor<2>> {
        self.require_coordinate_only_forward()?;
        let features = self.coordinate_features(frames)?;
        self.render(features, frames, None)
    }

    /// Forward selected frame coordinates on the model's device.
    pub fn forward_frame_indices(
        &self,
        total_frames: usize,
        frame_indices: &[usize],
    ) -> Result<Tensor<2>> {
        self.require_coordinate_only_forward()?;
        let features = self.coordinate_features_for_frames(total_frames, frame_indices)?;
        self.render(features, frame_indices.len(), None)
    }

    /// Forward selected local/global coordinates on the model's device.
    pub fn forward_coordinates(
        &self,
        coordinates: &[WaveformFrameCoordinate],
    ) -> Result<Tensor<2>> {
        self.require_coordinate_only_forward()?;
        let features = self.coordinate_features_for_coordinates(coordinates)?;
        self.render(features, coordinates.len(), None)
    }

    /// Forward local/global coordinates with one learned-latent row per frame.
    pub fn forward_coordinate_latents(
        &self,
        coordinates: &[WaveformFrameCoordinate],
        latents: Tensor<2>,
    ) -> Result<Tensor<2>> {
        if self.latent_dim == 0 {
            return Err(Error::validation(
                "waveform_mlp latent forward requires latent_dim > 0",
            ));
        }
        let [rows, latent_dim] = latents.dims();
        if rows != coordinates.len() || latent_dim != self.latent_dim {
            return Err(Error::shape(
                vec![coordinates.len(), self.latent_dim],
                vec![rows, latent_dim],
            ));
        }
        if !crate::same_execution_device(&latents.device(), &self.device()) {
            return Err(Error::validation(
                "waveform latents have a different device or autodiff mode",
            ));
        }
        let features = self.coordinate_features_for_coordinates(coordinates)?;
        self.render(features, rows, Some(latents))
    }

    fn require_coordinate_only_forward(&self) -> Result<()> {
        if self.latent_dim != 0 {
            return Err(Error::validation(
                "waveform_mlp coordinate-only forward requires latent_dim == 0",
            ));
        }
        Ok(())
    }

    fn render(
        &self,
        features: Vec<f32>,
        frames: usize,
        latents: Option<Tensor<2>>,
    ) -> Result<Tensor<2>> {
        // Resolving a mapped projection's dtype can initialize lazy weights.
        crate::weights::validate_weight_capacity(self)?;
        let device = self.device();
        let dtype = self.output.weight.dtype();
        if let Some(latents) = &latents {
            crate::validate_tensor_placement(latents, &device, dtype, "waveform latents")?;
        }
        crate::validate_module_placement(self, &device, dtype)?;
        let coordinates = Tensor::from_data(
            TensorData::new(features, [frames, self.coordinate_dim()]),
            (&device, dtype),
        );
        let input = match latents {
            Some(latents) => Tensor::cat(vec![coordinates, latents], 1),
            None => coordinates,
        };
        Ok(self.forward_prevalidated(input))
    }
}

fn coordinate_features(
    frames: usize,
    fourier_bands: usize,
    global_fourier_bands: usize,
) -> Result<Vec<f32>> {
    validate_total_frames(frames)?;
    let capacity = coordinate_capacity(frames, fourier_bands, global_fourier_bands)?;
    let mut features = Vec::with_capacity(capacity);
    for frame in 0..frames {
        push_coordinate_features_for_coordinate(
            &mut features,
            WaveformFrameCoordinate::global(frames, frame)?,
            fourier_bands,
            global_fourier_bands,
        );
    }
    Ok(features)
}

fn coordinate_features_for_frames(
    total_frames: usize,
    fourier_bands: usize,
    global_fourier_bands: usize,
    frame_indices: &[usize],
) -> Result<Vec<f32>> {
    validate_total_frames(total_frames)?;
    if frame_indices.is_empty() {
        return Err(Error::validation(
            "waveform_mlp frame index batch must not be empty",
        ));
    }
    if let Some((position, &frame)) = frame_indices
        .iter()
        .enumerate()
        .find(|&(_, &frame)| frame >= total_frames)
    {
        return Err(Error::validation(format!(
            "waveform_mlp frame index {frame} at position {position} exceeds target frame count {total_frames}"
        )));
    }
    let capacity = coordinate_capacity(frame_indices.len(), fourier_bands, global_fourier_bands)?;
    let mut features = Vec::with_capacity(capacity);
    for &frame in frame_indices {
        push_coordinate_features_for_coordinate(
            &mut features,
            WaveformFrameCoordinate::global(total_frames, frame)?,
            fourier_bands,
            global_fourier_bands,
        );
    }
    Ok(features)
}

fn coordinate_features_for_coordinates(
    coordinates: &[WaveformFrameCoordinate],
    fourier_bands: usize,
    global_fourier_bands: usize,
) -> Result<Vec<f32>> {
    if coordinates.is_empty() {
        return Err(Error::validation(
            "waveform_mlp frame coordinate batch must not be empty",
        ));
    }
    validate_fourier_bands(fourier_bands, global_fourier_bands)?;
    let capacity = coordinate_capacity(coordinates.len(), fourier_bands, global_fourier_bands)?;
    let mut features = Vec::with_capacity(capacity);
    for &coordinate in coordinates {
        push_coordinate_features_for_coordinate(
            &mut features,
            coordinate,
            fourier_bands,
            global_fourier_bands,
        );
    }
    Ok(features)
}

fn validate_total_frames(frames: usize) -> Result<()> {
    if frames == 0 || frames > MAX_WAVEFORM_MLP_FRAMES {
        return Err(Error::validation(format!(
            "waveform_mlp frames must be in 1..={MAX_WAVEFORM_MLP_FRAMES}"
        )));
    }
    Ok(())
}

fn validate_coordinate(label: &str, frames: usize, frame: usize) -> Result<()> {
    validate_total_frames(frames)?;
    if frame >= frames {
        return Err(Error::validation(format!(
            "waveform_mlp {label} frame {frame} exceeds frame count {frames}"
        )));
    }
    Ok(())
}

fn validate_fourier_bands(fourier_bands: usize, global_fourier_bands: usize) -> Result<()> {
    if fourier_bands == 0 || fourier_bands > MAX_FOURIER_BANDS {
        return Err(Error::validation(format!(
            "waveform_mlp fourier_bands must be in 1..={MAX_FOURIER_BANDS}"
        )));
    }
    if global_fourier_bands > MAX_FOURIER_BANDS {
        return Err(Error::validation(format!(
            "waveform_mlp global_fourier_bands must be in 0..={MAX_FOURIER_BANDS}"
        )));
    }
    Ok(())
}

fn coordinate_capacity(
    rows: usize,
    fourier_bands: usize,
    global_fourier_bands: usize,
) -> Result<usize> {
    validate_fourier_bands(fourier_bands, global_fourier_bands)?;
    let row = coordinate_feature_width(fourier_bands, global_fourier_bands);
    rows.checked_mul(row)
        .filter(|&n| n <= MAX_COORDINATE_FEATURES)
        .ok_or_else(|| {
            Error::validation(format!(
                "waveform_mlp coordinate grid ({rows} x {row}) exceeds \
                 {MAX_COORDINATE_FEATURES} elements"
            ))
        })
}

fn coordinate_feature_width(fourier_bands: usize, global_fourier_bands: usize) -> usize {
    let primary = 1 + 2 * fourier_bands;
    if global_fourier_bands == 0 {
        primary
    } else {
        primary + 1 + 2 * global_fourier_bands
    }
}

fn normalized_frame_coordinate(total_frames: usize, frame: usize) -> f32 {
    if total_frames == 1 {
        0.0
    } else {
        let denom = total_frames.saturating_sub(1).max(1) as f32;
        -1.0 + 2.0 * frame as f32 / denom
    }
}

fn push_coordinate_features_for_coordinate(
    features: &mut Vec<f32>,
    coordinate: WaveformFrameCoordinate,
    fourier_bands: usize,
    global_fourier_bands: usize,
) {
    let local = normalized_frame_coordinate(coordinate.local_frames, coordinate.local_frame);
    let global = normalized_frame_coordinate(coordinate.global_frames, coordinate.global_frame);
    if global_fourier_bands == 0 {
        push_fourier_features(features, global, fourier_bands);
    } else {
        push_fourier_features(features, local, fourier_bands);
        push_fourier_features(features, global, global_fourier_bands);
    }
}

fn push_fourier_features(features: &mut Vec<f32>, t: f32, fourier_bands: usize) {
    features.push(t);
    for band in 1..=fourier_bands {
        let phase = core::f32::consts::PI * band as f32 * t;
        features.push(phase.sin());
        features.push(phase.cos());
    }
}

#[cfg(test)]
mod tests;
