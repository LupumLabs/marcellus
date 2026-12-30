//! Bounded descriptor observations of one continuing control performance.
//!
//! Windows use absolute PCM positions, independently of accepted latent input.
//! Admission precedes opening one fresh runtime; successful measurement includes
//! its complete finish tail. Reports describe decoded completion, not audio
//! delivery, and retain the actual borrowed sources without durable identity claims.

use helena::{Clocked, FramePosition, Samples};

use super::{
    ControlPushOutcome, ControlRuntime, ControlRuntimeLimits, ControlTrajectory,
    LatentControlSurface,
};
use crate::acceptance::WaveformDescriptor;
use crate::vae::VaeCodec;

mod capture;
mod error;
mod report;
mod spec;
mod window;

use capture::{WindowCapture, signed_responses};
pub use error::{ControlObservationError, ControlObservationResource, ControlObservationStage};
use report::ObservationSources;
pub use report::{
    ControlObservationReport, DescriptorChange, SignedDescriptorResponse, WindowObservation,
};
pub use spec::{ControlObservationLimits, ControlObservationSpec};
pub use window::{ObservationWindow, PcmPosition};

/// Measure declared waveform windows through one continuing cached runtime.
///
/// Windows are ordered, nonoverlapping, and measured relative to the first
/// baseline. Their duration, coverage, shape, and retained-buffer bounds are
/// admitted before `ControlRuntime::new`. No descriptor callback runs on a short
/// or partial window. Every accepted input block and the finish tail are decoded,
/// even when the final requested window ends earlier.
///
/// The harness bounds its retained buffers, callback input sizes, and callback
/// count. The polymorphic descriptor's internal allocation, work, and meaning
/// remain the caller's responsibility. Its declared width is checked before
/// copying values into bounded report storage. Deltas are signed observations of
/// this history; they do not establish causality, responsiveness, or settling.
///
/// Any runtime or callback error retires the run and returns no partial success.
pub fn measure_control_response<'a, D>(
    codec: &'a VaeCodec,
    surface: &'a LatentControlSurface,
    trajectory: &'a ControlTrajectory,
    runtime_limits: ControlRuntimeLimits,
    spec: &'a ControlObservationSpec,
    descriptor: &'a D,
) -> Result<ControlObservationReport<'a, D>, ControlObservationError>
where
    D: WaveformDescriptor + ?Sized,
{
    let horizon = admit(codec, trajectory, spec)?;
    let mut runtime = ControlRuntime::new(codec, surface, trajectory, runtime_limits)
        .map_err(ControlObservationError::RuntimeAdmission)?;
    let mut capture = WindowCapture::new(spec, codec.layout(), horizon);
    let mut expected_start = trajectory.span().start();
    while runtime.remaining().get() > 0 {
        match runtime.push() {
            ControlPushOutcome::Emitted {
                session,
                consumed,
                pcm,
            } => {
                if consumed.start() != expected_start
                    || consumed.time_base() != spec.source_clock()
                    || consumed.frames() != session.spec().block()
                    || consumed.end() != session.position()
                {
                    return Err(ControlObservationError::InputReceipt {
                        expected_start,
                        consumed,
                        next_position: session.position(),
                    });
                }
                expected_start = consumed.end();
                capture.feed(pcm.pcm(), descriptor)?;
                runtime = session;
            }
            ControlPushOutcome::Refused { reason, session } => {
                return Err(ControlObservationError::RuntimeRefused {
                    position: session.position(),
                    reason,
                });
            }
            ControlPushOutcome::Failed { cause } => {
                return Err(ControlObservationError::Execution {
                    stage: ControlObservationStage::Push,
                    cause,
                });
            }
        }
    }
    let tail = runtime
        .finish()
        .map_err(|cause| ControlObservationError::Execution {
            stage: ControlObservationStage::Finish,
            cause,
        })?;
    capture.feed(tail.pcm(), descriptor)?;
    let observations = capture.finish()?;
    let responses = signed_responses(&observations)?;
    Ok(ControlObservationReport::new(
        ObservationSources {
            codec,
            surface,
            trajectory,
            spec,
            descriptor,
            runtime_limits,
        },
        horizon,
        observations,
        responses,
    ))
}

fn admit(
    codec: &VaeCodec,
    trajectory: &ControlTrajectory,
    spec: &ControlObservationSpec,
) -> Result<Samples, ControlObservationError> {
    for actual in [codec.time_base(), trajectory.span().time_base()] {
        if spec.source_clock() != actual {
            return Err(ControlObservationError::ClockMismatch {
                expected: spec.source_clock(),
                actual,
            });
        }
    }
    if trajectory.span().start() != FramePosition::new(0) {
        return Err(ControlObservationError::Origin {
            actual: trajectory.span().start(),
        });
    }
    let horizon = spec
        .source_clock()
        .samples(trajectory.span().frames())
        .ok_or(ControlObservationError::ResourceOverflow {
            resource: ControlObservationResource::DecodedSamples,
        })?;
    for (index, window) in spec.windows().iter().enumerate() {
        if window.end().get() > horizon.get() {
            return Err(ControlObservationError::OutsideHorizon {
                index,
                window: *window,
                horizon,
            });
        }
        let frames = usize::try_from(window.frames().get()).map_err(|_| {
            ControlObservationError::ResourceOverflow {
                resource: ControlObservationResource::WindowPcmScalars,
            }
        })?;
        let scalars = frames.checked_mul(codec.layout().channels()).ok_or(
            ControlObservationError::ResourceOverflow {
                resource: ControlObservationResource::WindowPcmScalars,
            },
        )?;
        spec::require_limit(
            ControlObservationResource::WindowPcmScalars,
            scalars,
            spec.limits().max_window_pcm_scalars(),
        )?;
    }
    Ok(horizon)
}

#[cfg(test)]
mod tests;
