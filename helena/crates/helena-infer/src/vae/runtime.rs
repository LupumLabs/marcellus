use std::num::NonZeroUsize;
use std::path::Path;

use burn::tensor::{Device, FloatDType};
use helena::{Error, Fingerprint, RecipeFingerprint, Result};
use helena_model::{VaeCheckpointMeta, cpu_device, wgpu_device};

use super::VaeCodec;

pub(super) fn require_inference_device(device: &Device) -> Result<()> {
    if device.is_autodiff() || device.settings().float_dtype != FloatDType::F32 {
        return Err(Error::validation("inference requires a plain f32 device"));
    }
    Ok(())
}

/// Concrete backend used for trained VAE inference.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum VaeInferenceBackend {
    /// Plain CPU ndarray tensors.
    Cpu,
    /// Burn's WGPU backend.
    Wgpu,
}

impl VaeInferenceBackend {
    fn device(self) -> Result<Device> {
        let device = match self {
            Self::Cpu => cpu_device(),
            Self::Wgpu => wgpu_device()?,
        };
        require_inference_device(&device)?;
        Ok(device)
    }

    /// Stable lowercase name for CLI reports and run scripts.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Cpu => "cpu",
            Self::Wgpu => "wgpu",
        }
    }
}

/// Runtime choices for trained VAE inference-only diagnostics.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct VaeInferenceRuntime {
    backend: VaeInferenceBackend,
    batch_size: NonZeroUsize,
}

impl VaeInferenceRuntime {
    pub(super) fn device(self) -> Result<Device> {
        self.backend.device()
    }

    /// CPU default preserving the original one-latent decode path.
    pub fn cpu() -> Self {
        Self {
            backend: VaeInferenceBackend::Cpu,
            batch_size: NonZeroUsize::new(1).expect("1 is non-zero"),
        }
    }

    /// Build a runtime config.
    pub fn new(backend: VaeInferenceBackend, batch_size: NonZeroUsize) -> Self {
        Self {
            backend,
            batch_size,
        }
    }

    /// Backend used to reload the VAE.
    pub fn backend(&self) -> VaeInferenceBackend {
        self.backend
    }

    /// Maximum same-shaped latents per decode call.
    pub fn batch_size(&self) -> NonZeroUsize {
        self.batch_size
    }
}

impl Default for VaeInferenceRuntime {
    fn default() -> Self {
        Self::cpu()
    }
}

/// Validate that the selected inference backend is available.
pub fn validate_vae_inference_backend(backend: VaeInferenceBackend) -> Result<()> {
    backend.device().map(|_| ())
}

/// Reload a trained VAE checkpoint as a CPU codec, gated on the typed recipe
/// fingerprint (A6: reload verifies [`RecipeFingerprint`] equality before any
/// weight loads).
pub fn load_trained_vae_codec(
    checkpoint_dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
) -> Result<(VaeCheckpointMeta, VaeCodec)> {
    let device = VaeInferenceBackend::Cpu.device()?;
    let (meta, vae) = helena_model::load_vae(checkpoint_dir, expected_recipe, &device)?;
    let codec = VaeCodec::new(vae, device)?;
    Ok((meta, codec))
}

/// Reload a trained VAE checkpoint with explicit inference runtime choices.
pub fn load_trained_vae_codec_with_runtime(
    checkpoint_dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    runtime: VaeInferenceRuntime,
) -> Result<(VaeCheckpointMeta, VaeCodec)> {
    let (meta, codec, _) = load_trained_vae_codec_with_runtime_and_weights_fingerprint(
        checkpoint_dir,
        expected_recipe,
        runtime,
    )?;
    Ok((meta, codec))
}

/// Reload a trained VAE and fingerprint the exact weights bytes used by it.
pub fn load_trained_vae_codec_with_runtime_and_weights_fingerprint(
    checkpoint_dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    runtime: VaeInferenceRuntime,
) -> Result<(VaeCheckpointMeta, VaeCodec, Fingerprint)> {
    let device = runtime.device()?;
    let (meta, vae, fingerprint) =
        helena_model::load_vae_with_weights_fingerprint(checkpoint_dir, expected_recipe, &device)?;
    Ok((meta, VaeCodec::new(vae, device)?, fingerprint))
}
