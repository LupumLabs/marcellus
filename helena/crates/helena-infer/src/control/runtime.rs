//! Checked composition of finite control, affine projection, and cached VAE.

use helena::{
    FrameCursor, FramePosition, FrameSpan, Frames, LatentBlock, PcmBlock, PushOutcome,
    StreamSession, StreamSpec, StreamingDecoder,
};

use super::{ControlCueStatus, ControlTrajectory, LatentControlSurface, PcmPosition};
use crate::vae::{VaeCodec, VaeStreamSession};

mod admission;
mod error;
mod guarded;
mod limits;

use admission::{PcmGeometry, admit};
pub use error::{ControlPushRefusal, ControlRuntimeError, GuardedControlError};
use guarded::GuardedContinuation;
pub use limits::{ControlRuntimeLimits, ControlRuntimeResource};

/// Continuation ownership and consumed input, independently of PCM emission.
///
/// Dropping an emitted or refused outcome abandons the decoder's pending tail.
#[must_use = "continue, finish, or explicitly abandon the returned control runtime"]
pub enum ControlPushOutcome<'a> {
    /// Exactly one input block was consumed. PCM can be empty.
    Emitted {
        /// The advanced exclusive owner.
        session: ControlRuntime<'a>,
        /// The committed input extent, on the trajectory's latent clock.
        consumed: FrameSpan,
        /// Acoustic output finalized by this push.
        pcm: PcmBlock,
    },
    /// Preflight returned unchanged ownership and no consumed receipt.
    Refused {
        /// The unchanged exclusive owner.
        session: ControlRuntime<'a>,
        /// The preflight diagnostic.
        reason: ControlPushRefusal,
    },
    /// Execution failed; state may have advanced and no owner or tail survives.
    Failed {
        /// The execution error.
        cause: helena::Error,
    },
}

impl<'a> ControlPushOutcome<'a> {
    /// Abort on any diagnostic, abandoning refused ownership like `PushOutcome`.
    pub fn into_result(self) -> helena::Result<(ControlRuntime<'a>, FrameSpan, PcmBlock)> {
        match self {
            Self::Emitted {
                session,
                consumed,
                pcm,
            } => Ok((session, consumed, pcm)),
            Self::Refused { reason, .. } => Err(reason.into()),
            Self::Failed { cause } => Err(cause),
        }
    }
}

/// One finite, cached VAE control run with exclusive progress and acoustic state.
///
/// Construction fixes immutable trajectory and surface references and shares
/// immutable model weights. Only this owner can advance its cursor and decoder
/// and, in a guarded run, select the continuation from finalized PCM.
/// Every push consumes the next configured whole block; an emitted receipt
/// describes input consumption, not PCM timing or delivery. A fresh decoder's
/// acoustic state begins at zero, so this first runtime accepts only origin zero.
///
/// Preflight render, projection, and decoder refusals return the cursor and
/// session unchanged. Execution failure retires both. Numeric preparation does
/// not provide GPU rollback. `finish` drains the already accepted prefix by value,
/// even before the trajectory is exhausted; drop releases state without a tail.
/// Calls are synchronous: cancellation between calls means dropping the owner.
///
/// Choose ceilings for the actual model and trajectory, then explicitly transfer
/// ownership after each accepted block. This example aborts on any refusal:
///
/// ```no_run
/// use std::time::Duration;
/// use helena::{Frames, PcmBlock};
/// use helena_infer::{
///     ControlRuntime, ControlRuntimeLimits, ControlTrajectory, VaeCodec,
///     LatentControlSurface,
/// };
///
/// fn render(
///     codec: &VaeCodec,
///     surface: &LatentControlSurface,
///     trajectory: &ControlTrajectory,
///     mut emit: impl FnMut(PcmBlock),
/// ) -> helena::Result<()> {
///     let limits = ControlRuntimeLimits::new(
///         Frames(4), Frames(256), 16, 1024, 32_768, Duration::from_millis(60),
///     )?;
///     let mut session = ControlRuntime::new(codec, surface, trajectory, limits)?;
///     while session.remaining().get() > 0 {
///         let (next, consumed, pcm) = session.push().into_result()?;
///         assert_eq!(consumed.end(), next.position());
///         emit(pcm); // The input receipt can accompany empty PCM.
///         session = next;
///     }
///     emit(session.finish()?);
///     Ok(())
/// }
/// ```
///
/// A consumed runtime cannot be replayed after failure or finish:
///
/// ```compile_fail,E0382
/// use helena_infer::ControlRuntime;
/// fn reuse(session: ControlRuntime<'_>) {
///     let _ = session.finish();
///     let _ = session.push();
/// }
/// ```
pub struct ControlRuntime<'a> {
    surface: &'a LatentControlSurface,
    trajectory: &'a ControlTrajectory,
    cursor: FrameCursor,
    decoder: VaeStreamSession,
    spec: StreamSpec,
    limits: ControlRuntimeLimits,
    pcm_geometry: PcmGeometry,
    guarded: Option<GuardedContinuation<'a>>,
}

impl<'a> ControlRuntime<'a> {
    /// Admit a bounded, cached-only unconditioned run before creating its cache.
    pub fn new(
        codec: &VaeCodec,
        surface: &'a LatentControlSurface,
        trajectory: &'a ControlTrajectory,
        limits: ControlRuntimeLimits,
    ) -> Result<Self, ControlRuntimeError> {
        let spec = codec.spec();
        let pcm_geometry = admit(codec, surface, trajectory, limits, spec)?;
        Ok(Self::open_admitted(
            codec,
            surface,
            trajectory,
            limits,
            spec,
            pcm_geometry,
            None,
        ))
    }

    fn open_admitted(
        codec: &VaeCodec,
        surface: &'a LatentControlSurface,
        trajectory: &'a ControlTrajectory,
        limits: ControlRuntimeLimits,
        spec: StreamSpec,
        pcm_geometry: PcmGeometry,
        guarded: Option<GuardedContinuation<'a>>,
    ) -> Self {
        Self {
            surface,
            trajectory,
            cursor: FrameCursor::new(trajectory.span()),
            decoder: codec.open(),
            spec,
            limits,
            pcm_geometry,
            guarded,
        }
    }

    /// Complete admitted input extent, independent of output buffering.
    pub fn span(&self) -> FrameSpan {
        self.cursor.span()
    }

    /// Next unconsumed input frame, or the exclusive end after exhaustion.
    pub fn position(&self) -> FramePosition {
        self.cursor.position()
    }

    /// Exclusive end of PCM returned by successful pushes, in frames per channel.
    ///
    /// After the first accepted block, one synthesis hop is still held pending
    /// its interpolation successor or finish.
    pub fn finalized_pcm_position(&self) -> PcmPosition {
        let blocks = self.position().get() / self.spec.block().get();
        self.pcm_geometry.finalized_after(blocks)
    }

    /// Cue state for a guarded run, or `None` for a fixed trajectory.
    pub fn cue_status(&self) -> Option<ControlCueStatus> {
        self.guarded.as_ref().map(|guarded| guarded.cue.status())
    }

    /// Admitted input frames still available to consume.
    pub fn remaining(&self) -> Frames {
        self.cursor.remaining()
    }

    /// Fixed decoder block, lookahead, and exact clock.
    pub fn spec(&self) -> StreamSpec {
        self.spec
    }

    /// Resource and latency ceilings checked when this owner was opened.
    pub fn limits(&self) -> ControlRuntimeLimits {
        self.limits
    }

    /// Consume the next control block or return unchanged refusal.
    ///
    /// A guarded run observes the successful emission before choosing the input
    /// for a later push.
    pub fn push(self) -> ControlPushOutcome<'a> {
        if self.cursor.remaining().get() == 0 {
            let position = self.cursor.position();
            return ControlPushOutcome::Refused {
                session: self,
                reason: ControlPushRefusal::Exhausted { position },
            };
        }
        let position = self.position();
        let (trajectory, source_start) = self
            .guarded
            .as_ref()
            .and_then(|guarded| guarded.source(position))
            .unwrap_or((self.trajectory, position));
        let controls = match trajectory.render(source_start, self.spec.block()) {
            Ok(controls) => controls,
            Err(reason) => {
                return ControlPushOutcome::Refused {
                    session: self,
                    reason: ControlPushRefusal::Trajectory(reason),
                };
            }
        };
        let latent = match self.surface.project_path(&controls) {
            Ok(latent) => LatentBlock::new(latent),
            Err(reason) => {
                return ControlPushOutcome::Refused {
                    session: self,
                    reason: ControlPushRefusal::Projection(reason),
                };
            }
        };
        let Self {
            surface,
            trajectory,
            mut cursor,
            decoder,
            spec,
            limits,
            pcm_geometry,
            guarded,
        } = self;
        let expected_pcm_frames = pcm_geometry.block_frames
            - if cursor.position() == cursor.span().start() {
                pcm_geometry.held_frames
            } else {
                0
            };
        let (decoder, result) = match cursor.prepare(spec.block()) {
            Ok(prepared) => match decoder.push(&latent) {
                PushOutcome::Emitted { session, pcm } => {
                    if let Err(cause) = check_pcm_frames(&pcm, expected_pcm_frames) {
                        return ControlPushOutcome::Failed { cause };
                    }
                    (session, Ok((prepared.commit(), pcm)))
                }
                PushOutcome::Refused { session, reason } => {
                    (session, Err(ControlPushRefusal::Decoder(reason)))
                }
                PushOutcome::Failed { cause } => return ControlPushOutcome::Failed { cause },
            },
            Err(reason) => (decoder, Err(ControlPushRefusal::FrameSpan(reason))),
        };
        let mut session = Self {
            surface,
            trajectory,
            cursor,
            decoder,
            spec,
            limits,
            pcm_geometry,
            guarded,
        };
        match result {
            Ok((consumed, pcm)) => {
                if let Some(guarded) = &mut session.guarded {
                    let blocks_before = consumed.start().get() / spec.block().get();
                    let pcm_start = pcm_geometry.finalized_after(blocks_before);
                    guarded.cue.observe(pcm.pcm(), pcm_start, consumed.end());
                }
                ControlPushOutcome::Emitted {
                    session,
                    consumed,
                    pcm,
                }
            }
            Err(reason) => ControlPushOutcome::Refused { session, reason },
        }
    }

    /// Drain the accepted acoustic prefix and consume the entire owner.
    ///
    /// A never-pushed owner returns an empty tail. Remaining trajectory frames
    /// are not evaluated or decoded. The tail cannot select a guarded
    /// continuation. Failure returns no owner or recovery tail.
    pub fn finish(self) -> helena::Result<PcmBlock> {
        let expected = if self.cursor.position() == self.cursor.span().start() {
            0
        } else {
            self.pcm_geometry.held_frames
        };
        let tail = self.decoder.finish()?;
        check_pcm_frames(&tail, expected)?;
        Ok(tail)
    }
}

fn check_pcm_frames(pcm: &PcmBlock, expected: usize) -> helena::Result<()> {
    if pcm.pcm().frames() != expected {
        return Err(helena::Error::validation(format!(
            "cached control decoder emitted {} PCM frames, expected {expected}",
            pcm.pcm().frames()
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
