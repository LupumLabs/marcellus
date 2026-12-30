//! Closed validation of a concrete cached VAE control composition.

use helena::{Frames, StreamSpec};

use super::{ControlRuntimeError, ControlRuntimeLimits, ControlRuntimeResource};
use crate::control::{
    ControlTrajectory, ControlTrajectoryError, ControlTrajectoryResource, LatentControlSurface,
    PcmPosition,
};
use crate::vae::VaeCodec;

#[derive(Clone, Copy)]
pub(super) struct PcmGeometry {
    pub(super) block_frames: usize,
    pub(super) held_frames: usize,
}

impl PcmGeometry {
    pub(super) fn finalized_after(self, blocks: u64) -> PcmPosition {
        // Admission bounds the product over the whole run. With zero blocks
        // accepted there is also no held frame.
        PcmPosition::new(
            (blocks * self.block_frames as u64).saturating_sub(self.held_frames as u64),
        )
    }
}

pub(super) fn admit(
    codec: &VaeCodec,
    surface: &LatentControlSurface,
    trajectory: &ControlTrajectory,
    limits: ControlRuntimeLimits,
    spec: StreamSpec,
) -> Result<PcmGeometry, ControlRuntimeError> {
    let model = codec.vae();
    let decoder = model.decoder();
    if !model.conditioning().is_disabled() {
        return Err(ControlRuntimeError::UnsupportedModel {
            feature: "frame conditioning",
        });
    }
    if let Some(feature) = codec.incremental_streaming_refusal() {
        return Err(ControlRuntimeError::UnsupportedModel { feature });
    }
    // Keep this runtime's exact identity-gain requirement explicit. Validated
    // VAE gains are in [0, 1], so the shared cached gate already implies it.
    if decoder.noise_band_gain() != 1.0 {
        return Err(ControlRuntimeError::UnsupportedModel {
            feature: "non-unit noise-band gain",
        });
    }
    let span = trajectory.span();
    if span.time_base() != spec.time_base() {
        return Err(ControlRuntimeError::ClockMismatch {
            trajectory: span.time_base(),
            decoder: spec.time_base(),
        });
    }
    if span.start().get() != 0 {
        return Err(ControlRuntimeError::Origin {
            actual: span.start(),
        });
    }
    if surface.control_dim() != trajectory.control_dim() {
        return Err(ControlRuntimeError::ControlWidth {
            trajectory: trajectory.control_dim(),
            surface: surface.control_dim(),
        });
    }
    if surface.latent_dim() != codec.latent_dim() {
        return Err(ControlRuntimeError::LatentWidth {
            surface: surface.latent_dim(),
            model: codec.latent_dim(),
        });
    }
    if !span.frames().get().is_multiple_of(spec.block().get()) {
        return Err(ControlRuntimeError::PartialBlock {
            frames: span.frames(),
            block: spec.block(),
        });
    }
    require_limit(
        ControlRuntimeResource::BlockFrames,
        spec.block().get(),
        limits.max_block_frames().get(),
    )?;
    require_limit(
        ControlRuntimeResource::HorizonFrames,
        span.frames().get(),
        limits.max_horizon_frames().get(),
    )?;
    let block = as_usize(spec.block(), ControlRuntimeResource::BlockFrames)?;
    let horizon = as_usize(span.frames(), ControlRuntimeResource::HorizonFrames)?;
    let controls = checked_product(
        block,
        surface.control_dim(),
        ControlRuntimeResource::ControlScalars,
    )?;
    let latents = checked_product(
        block,
        surface.latent_dim(),
        ControlRuntimeResource::LatentScalars,
    )?;
    require_limit(
        ControlRuntimeResource::ControlScalars,
        controls as u64,
        limits.max_control_scalars() as u64,
    )?;
    require_limit(
        ControlRuntimeResource::LatentScalars,
        latents as u64,
        limits.max_latent_scalars() as u64,
    )?;
    let trajectory_limits = trajectory.limits();
    for (resource, actual, maximum) in [
        (
            ControlTrajectoryResource::RenderFrames,
            spec.block().get(),
            trajectory_limits.max_render_frames().get(),
        ),
        (
            ControlTrajectoryResource::RenderedScalars,
            controls as u64,
            trajectory_limits.max_rendered_scalars() as u64,
        ),
    ] {
        if actual > maximum {
            return Err(ControlTrajectoryError::ResourceLimit {
                resource,
                actual,
                maximum,
            }
            .into());
        }
    }
    let latency_frames = spec
        .block()
        .get()
        .checked_add(spec.lookahead().get())
        .ok_or(ControlRuntimeError::ResourceOverflow {
            resource: ControlRuntimeResource::DecoderCounter,
        })?;
    let latency_samples = spec.time_base().samples(Frames(latency_frames)).ok_or(
        ControlRuntimeError::ResourceOverflow {
            resource: ControlRuntimeResource::DecoderCounter,
        },
    )?;
    // Duration's u64 seconds and the clock's u32 rate make both u128 products exact.
    if u128::from(latency_samples.get()) * 1_000_000_000
        > limits.max_algorithmic_latency().as_nanos()
            * u128::from(spec.time_base().sample_rate().get())
    {
        return Err(ControlRuntimeError::LatencyLimit {
            samples: latency_samples,
            sample_rate: spec.time_base().sample_rate(),
            maximum: limits.max_algorithmic_latency(),
        });
    }
    let upsample = decoder.total_upsample();
    let synth = model.synth();
    let hop = synth.hop();
    let block_amplitudes =
        checked_product(block, upsample, ControlRuntimeResource::DecoderCounter)?;
    let total_amplitudes =
        checked_product(horizon, upsample, ControlRuntimeResource::DecoderCounter)?;
    let total_pcm_frames = checked_product(
        total_amplitudes,
        hop,
        ControlRuntimeResource::DecoderCounter,
    )?;
    checked_product(
        total_pcm_frames,
        codec.layout().channels(),
        ControlRuntimeResource::DecoderCounter,
    )?;
    // Only a subsequent push adds the held amplitude to a full block.
    let held_amplitudes = usize::from(horizon > block);
    let render_amplitudes = block_amplitudes.checked_add(held_amplitudes).ok_or(
        ControlRuntimeError::ResourceOverflow {
            resource: ControlRuntimeResource::OutputSamples,
        },
    )?;
    let render_pcm_frames = checked_product(
        render_amplitudes,
        hop,
        ControlRuntimeResource::OutputSamples,
    )?;
    let output_samples = checked_product(
        render_pcm_frames,
        codec.layout().channels(),
        ControlRuntimeResource::OutputSamples,
    )?;
    require_limit(
        ControlRuntimeResource::OutputSamples,
        output_samples as u64,
        limits.max_output_samples() as u64,
    )?;
    if !synth.carrier_workspace_is_addressable(render_pcm_frames)
        || !decoder.carrier_streaming_block_is_addressable(block)
    {
        return Err(ControlRuntimeError::ResourceOverflow {
            resource: ControlRuntimeResource::DecoderCounter,
        });
    }
    Ok(PcmGeometry {
        block_frames: checked_product(
            block_amplitudes,
            hop,
            ControlRuntimeResource::OutputSamples,
        )?,
        held_frames: hop,
    })
}

fn as_usize(
    frames: Frames,
    resource: ControlRuntimeResource,
) -> Result<usize, ControlRuntimeError> {
    usize::try_from(frames.get()).map_err(|_| ControlRuntimeError::ResourceOverflow { resource })
}

fn checked_product(
    a: usize,
    b: usize,
    resource: ControlRuntimeResource,
) -> Result<usize, ControlRuntimeError> {
    a.checked_mul(b)
        .ok_or(ControlRuntimeError::ResourceOverflow { resource })
}

fn require_limit(
    resource: ControlRuntimeResource,
    actual: u64,
    maximum: u64,
) -> Result<(), ControlRuntimeError> {
    if actual > maximum {
        return Err(ControlRuntimeError::ResourceLimit {
            resource,
            actual,
            maximum,
        });
    }
    Ok(())
}
