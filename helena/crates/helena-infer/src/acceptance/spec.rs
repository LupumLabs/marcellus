use std::num::NonZeroUsize;
use std::path::Path;

use helena::{Error, Pcm, RecipeFingerprint, Result, Tensor};
use helena_eval::{ActiveLatentDiagnostic, SweepContinuity};

use super::GeneratedDecodeConditioning;
use crate::control::LatentControlSurface;

/// Validated control matrix shaped `[frames, control_dim]`.
#[derive(Clone, Debug, PartialEq)]
pub struct ControlPath {
    tensor: Tensor,
    frames: NonZeroUsize,
    control_dim: usize,
}

impl ControlPath {
    /// Build a control path from a host tensor.
    pub fn new(tensor: Tensor) -> Result<Self> {
        let (frames, control_dim) = matrix_shape(tensor.shape(), "control path")?;
        let frames = NonZeroUsize::new(frames).ok_or_else(|| {
            Error::validation("control path needs at least one frame before projection")
        })?;
        validate_f32(tensor.data(), "control path")?;
        Ok(Self {
            tensor,
            frames,
            control_dim,
        })
    }

    /// Build a constant path by repeating one control frame.
    pub fn repeat_frame(coordinates: &[f32], frames: NonZeroUsize) -> Result<Self> {
        validate_f32(coordinates, "control frame")?;
        let len = frames
            .get()
            .checked_mul(coordinates.len())
            .ok_or_else(|| Error::validation("repeated control path shape overflows usize"))?;
        let mut data = Vec::with_capacity(len);
        for _ in 0..frames.get() {
            data.extend_from_slice(coordinates);
        }
        Self::new(Tensor::new([frames.get(), coordinates.len()], data)?)
    }

    /// Control frames.
    pub fn frames(&self) -> NonZeroUsize {
        self.frames
    }

    /// Width of each control frame.
    pub fn control_dim(&self) -> usize {
        self.control_dim
    }

    /// Backing tensor.
    pub fn tensor(&self) -> &Tensor {
        &self.tensor
    }
}

/// One linear low-to-high sweep over an exposed control axis.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ControlSweep {
    axis: usize,
    low: f32,
    high: f32,
    steps: NonZeroUsize,
    chunk_latent_frames: NonZeroUsize,
}

impl ControlSweep {
    /// Build a sweep. `steps` must be at least two so endpoints are meaningful.
    pub fn new(
        axis: usize,
        low: f32,
        high: f32,
        steps: NonZeroUsize,
        chunk_latent_frames: NonZeroUsize,
    ) -> Result<Self> {
        if steps.get() < 2 {
            return Err(Error::validation("control sweep needs at least two steps"));
        }
        if !low.is_finite() || !high.is_finite() {
            return Err(Error::validation("control sweep endpoints must be finite"));
        }
        if low == high {
            return Err(Error::validation("control sweep endpoints must differ"));
        }
        Ok(Self {
            axis,
            low,
            high,
            steps,
            chunk_latent_frames,
        })
    }

    /// Swept control axis.
    pub fn axis(&self) -> usize {
        self.axis
    }

    /// First endpoint.
    pub fn low(&self) -> f32 {
        self.low
    }

    /// Last endpoint.
    pub fn high(&self) -> f32 {
        self.high
    }

    /// Number of sweep positions.
    pub fn steps(&self) -> NonZeroUsize {
        self.steps
    }

    /// Latent frames decoded per sweep position.
    pub fn chunk_latent_frames(&self) -> NonZeroUsize {
        self.chunk_latent_frames
    }

    pub(super) fn control_frame(&self, control_dim: usize, step: usize) -> Result<Vec<f32>> {
        if self.axis >= control_dim {
            return Err(Error::validation(format!(
                "control sweep axis {} is out of range for control_dim {control_dim}",
                self.axis
            )));
        }
        let last = self.steps.get() - 1;
        let value = if step == 0 {
            self.low
        } else if step == last {
            self.high
        } else {
            let t = step as f64 / last as f64;
            f64_to_f32(
                self.low as f64 + (self.high as f64 - self.low as f64) * t,
                "control sweep interpolated endpoint",
            )?
        };
        let mut frame = vec![0.0; control_dim];
        frame[self.axis] = value;
        Ok(frame)
    }
}

/// Continuity report for one configured sweep.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ControlSweepDiagnostic {
    pub(super) axis: usize,
    pub(super) low: f32,
    pub(super) high: f32,
    pub(super) continuity: SweepContinuity,
}

impl ControlSweepDiagnostic {
    /// Swept control axis.
    pub fn axis(&self) -> usize {
        self.axis
    }

    /// First endpoint.
    pub fn low(&self) -> f32 {
        self.low
    }

    /// Last endpoint.
    pub fn high(&self) -> f32 {
        self.high
    }

    /// Descriptor continuity summary.
    pub fn continuity(&self) -> SweepContinuity {
        self.continuity
    }
}

/// Local finite-difference probe points in exposed-control space.
#[derive(Clone, Debug, PartialEq)]
pub struct SensitivityProbe {
    control_points: ControlPath,
    epsilon: f32,
    chunk_latent_frames: NonZeroUsize,
}

impl SensitivityProbe {
    /// Build a local-sensitivity probe from `[points, control_dim]` controls.
    pub fn new(
        control_points: ControlPath,
        epsilon: f32,
        chunk_latent_frames: NonZeroUsize,
    ) -> Result<Self> {
        if control_points.control_dim() == 0 {
            return Err(Error::validation(
                "local-sensitivity probe needs at least one control dimension",
            ));
        }
        if !epsilon.is_finite() || epsilon <= 0.0 {
            return Err(Error::validation(format!(
                "local-sensitivity epsilon must be finite and positive, got {epsilon}"
            )));
        }
        Ok(Self {
            control_points,
            epsilon,
            chunk_latent_frames,
        })
    }

    /// Probe points.
    pub fn control_points(&self) -> &ControlPath {
        &self.control_points
    }

    /// Positive finite-difference step.
    pub fn epsilon(&self) -> f32 {
        self.epsilon
    }

    /// Latent frames decoded per point.
    pub fn chunk_latent_frames(&self) -> NonZeroUsize {
        self.chunk_latent_frames
    }
}

/// Decode timing probe over already-shaped control paths.
#[derive(Clone, Debug, PartialEq)]
pub struct RuntimeProbe {
    paths: Vec<ControlPath>,
    control_dim: usize,
}

impl RuntimeProbe {
    /// Build a runtime probe from non-empty control paths with a common width.
    pub fn new(paths: impl Into<Vec<ControlPath>>) -> Result<Self> {
        let paths = paths.into();
        let Some(first) = paths.first() else {
            return Err(Error::validation(
                "runtime probe needs at least one control path",
            ));
        };
        let control_dim = first.control_dim();
        for (index, path) in paths.iter().enumerate() {
            if path.control_dim() != control_dim {
                return Err(Error::validation(format!(
                    "runtime path {index} has control_dim {}, expected {control_dim}",
                    path.control_dim()
                )));
            }
        }
        Ok(Self { paths, control_dim })
    }

    /// Control width common to every runtime path.
    pub fn control_dim(&self) -> usize {
        self.control_dim
    }

    /// Paths to decode and time.
    pub fn paths(&self) -> &[ControlPath] {
        &self.paths
    }
}

/// Active-rank/KL inputs from the post-hoc train-wide analysis.
#[derive(Clone, Debug, PartialEq)]
pub struct ActiveLatentParts {
    observation_count: usize,
    latent_dim: usize,
    active_rank: usize,
    mean_kl: Vec<f64>,
}

impl ActiveLatentParts {
    /// Build the active-latent diagnostic inputs.
    pub fn new(
        observation_count: usize,
        latent_dim: usize,
        active_rank: usize,
        mean_kl: impl Into<Vec<f64>>,
    ) -> Result<Self> {
        let mean_kl = mean_kl.into();
        ActiveLatentDiagnostic::from_parts(
            observation_count,
            latent_dim,
            active_rank,
            mean_kl.clone(),
        )?;
        Ok(Self {
            observation_count,
            latent_dim,
            active_rank,
            mean_kl,
        })
    }

    pub(super) fn report(&self) -> Result<ActiveLatentDiagnostic> {
        ActiveLatentDiagnostic::from_parts(
            self.observation_count,
            self.latent_dim,
            self.active_rank,
            self.mean_kl.clone(),
        )
    }

    pub(super) fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    pub(super) fn active_rank(&self) -> usize {
        self.active_rank
    }
}

/// Inputs for one complete synth acceptance run over an already-loaded codec.
pub struct SynthAcceptanceSpec<'a> {
    /// Post-hoc active-rank and per-coordinate KL summary.
    pub active: ActiveLatentParts,
    /// Decoder-side features to hold fixed for generated control probes.
    pub generated_conditioning: GeneratedDecodeConditioning,
    /// Slow control sweeps to decode and describe.
    pub sweeps: &'a [ControlSweep],
    /// Local finite-difference descriptor probe.
    pub sensitivity: &'a SensitivityProbe,
    /// Runtime decode chunks.
    pub runtime: &'a RuntimeProbe,
    /// In-domain waveforms for encoder KL sampling.
    pub in_domain_pcm: &'a [Pcm],
    /// Probe waveforms for encoder KL sampling.
    pub probe_pcm: &'a [Pcm],
}

/// Inputs for one complete synth acceptance run starting from a VAE checkpoint.
pub struct TrainedVaeSynthAcceptanceSpec<'a> {
    /// Checkpoint directory written by VAE training.
    pub checkpoint_dir: &'a Path,
    /// Expected recipe fingerprint recorded in the checkpoint sidecar (A6).
    pub recipe: &'a RecipeFingerprint,
    /// Exposed control surface.
    pub surface: &'a LatentControlSurface,
    /// Report-producing measurements to run.
    pub diagnostics: SynthAcceptanceSpec<'a>,
}

fn matrix_shape(shape: &[usize], label: &str) -> Result<(usize, usize)> {
    match shape {
        [rows, cols] => Ok((*rows, *cols)),
        _ => Err(Error::validation(format!(
            "{label} must have shape [frames, control_dim], got {shape:?}"
        ))),
    }
}

fn validate_f32(values: &[f32], label: &str) -> Result<()> {
    for (index, value) in values.iter().enumerate() {
        if !value.is_finite() {
            return Err(Error::validation(format!(
                "{label} value {index} must be finite"
            )));
        }
    }
    Ok(())
}

pub(super) fn finite_f64(value: f64, label: &str) -> Result<f64> {
    if !value.is_finite() {
        return Err(Error::validation(format!("{label} must be finite")));
    }
    Ok(value)
}

pub(super) fn f64_to_f32(value: f64, label: &str) -> Result<f32> {
    if !value.is_finite() || value < f32::MIN as f64 || value > f32::MAX as f64 {
        return Err(Error::validation(format!(
            "{label} must be finite and representable as f32"
        )));
    }
    Ok(value as f32)
}
