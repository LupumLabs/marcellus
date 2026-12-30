//! Runtime producer for trained continuous-latent synth acceptance reports.
//!
//! `helena-eval::synth` owns the pure reductions ([`ActiveLatentDiagnostic`],
//! [`OodKlProbe`], [`SweepContinuity`](helena_eval::SweepContinuity), [`LocalSensitivity`],
//! [`RuntimePerformance`]). This module owns the inference *effects* around them:
//! projecting control paths, decoding waveforms, extracting descriptors,
//! sampling encoder KL, and timing decode chunks. The codec seam is
//! [`AudioDecoder<Continuous>`](helena::AudioDecoder). The latent kind is a type
//! parameter, so the old runtime `latent_kind()` guard is gone (a token codec
//! cannot reach these functions).
//!
//! The OOD-KL windowing and the threshold policy that used to live in the CLI
//! are absorbed here as the [`windows`] and [`policy`] submodules.

mod codec;
mod descriptor;
mod measurements;
pub mod policy;
mod spec;
pub mod windows;

pub use codec::{
    BatchedAudioCodec, EncoderKlSampler, FrameEnergyConstantConditioning,
    GeneratedDecodeConditioning, SynthAcceptanceRuntime,
};
pub use descriptor::{DescriptorFrame, WaveformDescriptor, WaveformSummaryDescriptor};
pub use measurements::{
    measure_control_sweeps, measure_control_sweeps_with_batch_size, measure_local_sensitivity,
    measure_local_sensitivity_with_batch_size, measure_ood_kl, measure_runtime,
};
pub use spec::{
    ActiveLatentParts, ControlPath, ControlSweep, ControlSweepDiagnostic, RuntimeProbe,
    SensitivityProbe, SynthAcceptanceSpec, TrainedVaeSynthAcceptanceSpec,
};
use spec::{f64_to_f32, finite_f64};

use helena::{Error, Result};
use helena_eval::{ActiveLatentDiagnostic, LocalSensitivity, OodKlProbe, RuntimePerformance};
use helena_model::VaeCheckpointMeta;

use crate::control::LatentControlSurface;
use crate::vae::{
    VaeInferenceRuntime, load_trained_vae_codec, load_trained_vae_codec_with_runtime,
};
/// Full acceptance report over a trained continuous-latent control surface.
#[derive(Clone, Debug, PartialEq)]
pub struct SynthAcceptanceReport {
    active: ActiveLatentDiagnostic,
    sweeps: Vec<ControlSweepDiagnostic>,
    ood_kl: OodKlProbe,
    sensitivity: LocalSensitivity,
    runtime: RuntimePerformance,
}

impl SynthAcceptanceReport {
    /// Compactness read for the trained latent.
    pub fn active(&self) -> &ActiveLatentDiagnostic {
        &self.active
    }

    /// Sweep-continuity reports, one per configured sweep.
    pub fn sweeps(&self) -> &[ControlSweepDiagnostic] {
        &self.sweeps
    }

    /// In-domain vs probe encoder-KL shift.
    pub fn ood_kl(&self) -> OodKlProbe {
        self.ood_kl
    }

    /// Owned local finite-difference descriptor sensitivity.
    ///
    /// Use [`Self::sensitivity_ref`] to inspect without cloning.
    pub fn sensitivity(&self) -> LocalSensitivity {
        self.sensitivity.clone()
    }

    /// Borrowed local finite-difference descriptor sensitivity.
    pub fn sensitivity_ref(&self) -> &LocalSensitivity {
        &self.sensitivity
    }

    /// Decode real-time-factor and jitter report.
    pub fn runtime(&self) -> RuntimePerformance {
        self.runtime
    }
}

/// Reload a trained VAE checkpoint and run the synth acceptance harness.
pub fn measure_trained_vae_synth_acceptance<D>(
    spec: TrainedVaeSynthAcceptanceSpec<'_>,
    descriptor: &D,
) -> Result<(VaeCheckpointMeta, SynthAcceptanceReport)>
where
    D: WaveformDescriptor,
{
    let (meta, codec) = load_trained_vae_codec(spec.checkpoint_dir, spec.recipe)?;
    let report = measure_synth_acceptance(&codec, spec.surface, descriptor, spec.diagnostics)?;
    Ok((meta, report))
}

/// Reload a trained VAE with explicit runtime choices and run acceptance.
pub fn measure_trained_vae_synth_acceptance_with_runtime<D>(
    spec: TrainedVaeSynthAcceptanceSpec<'_>,
    descriptor: &D,
    runtime: VaeInferenceRuntime,
) -> Result<(VaeCheckpointMeta, SynthAcceptanceReport)>
where
    D: WaveformDescriptor,
{
    let acceptance_runtime = SynthAcceptanceRuntime::new(runtime.batch_size());
    let (meta, codec) =
        load_trained_vae_codec_with_runtime(spec.checkpoint_dir, spec.recipe, runtime)?;
    let report = measure_synth_acceptance_with_runtime(
        &codec,
        spec.surface,
        descriptor,
        spec.diagnostics,
        acceptance_runtime,
    )?;
    Ok((meta, report))
}

/// Run the synth acceptance harness over an already-loaded codec.
pub fn measure_synth_acceptance<C, D>(
    codec: &C,
    surface: &LatentControlSurface,
    descriptor: &D,
    spec: SynthAcceptanceSpec<'_>,
) -> Result<SynthAcceptanceReport>
where
    C: BatchedAudioCodec + EncoderKlSampler,
    D: WaveformDescriptor,
{
    measure_synth_acceptance_with_runtime(
        codec,
        surface,
        descriptor,
        spec,
        SynthAcceptanceRuntime::single(),
    )
}

/// Run acceptance over an already-loaded codec with explicit runtime choices.
pub fn measure_synth_acceptance_with_runtime<C, D>(
    codec: &C,
    surface: &LatentControlSurface,
    descriptor: &D,
    spec: SynthAcceptanceSpec<'_>,
    runtime: SynthAcceptanceRuntime,
) -> Result<SynthAcceptanceReport>
where
    C: BatchedAudioCodec + EncoderKlSampler,
    D: WaveformDescriptor,
{
    ensure_active_matches_surface(&spec.active, surface)?;
    Ok(SynthAcceptanceReport {
        active: spec.active.report()?,
        sweeps: measure_control_sweeps_with_batch_size(
            codec,
            surface,
            descriptor,
            spec.generated_conditioning,
            spec.sweeps,
            runtime.decode_batch_size(),
        )?,
        ood_kl: measure_ood_kl(codec, spec.in_domain_pcm, spec.probe_pcm)?,
        sensitivity: measure_local_sensitivity_with_batch_size(
            codec,
            surface,
            descriptor,
            spec.generated_conditioning,
            spec.sensitivity,
            runtime.decode_batch_size(),
        )?,
        runtime: measure_runtime(codec, surface, spec.generated_conditioning, spec.runtime)?,
    })
}

fn ensure_active_matches_surface(
    active: &ActiveLatentParts,
    surface: &LatentControlSurface,
) -> Result<()> {
    if active.latent_dim() != surface.latent_dim() {
        return Err(Error::validation(format!(
            "active-latent latent_dim {} does not match control surface latent_dim {}",
            active.latent_dim(),
            surface.latent_dim()
        )));
    }
    if active.active_rank() != surface.control_dim() {
        return Err(Error::validation(format!(
            "active rank {} does not match control surface control_dim {}",
            active.active_rank(),
            surface.control_dim()
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
