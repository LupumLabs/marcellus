use helena::{FramePosition, Frames, StreamingDecoder};

use super::{ControlRuntime, ControlRuntimeLimits, GuardedControlError, admit};
use crate::control::guard::CueTracker;
use crate::control::{ControlCueSpec, ControlCueStatus, ControlTrajectory, LatentControlSurface};
use crate::vae::VaeCodec;

pub(super) struct GuardedContinuation<'a> {
    edit: &'a ControlTrajectory,
    pub(super) cue: CueTracker,
}

impl<'a> GuardedContinuation<'a> {
    pub(super) fn source(
        &self,
        position: FramePosition,
    ) -> Option<(&'a ControlTrajectory, FramePosition)> {
        let ControlCueStatus::Selected(cue) = self.cue.status() else {
            return None;
        };
        // The choice is set at the committed cursor and that cursor only advances.
        let relative = FramePosition::new(position.get() - cue.input_cut().get());
        Some((self.edit, relative))
    }
}

impl<'a> ControlRuntime<'a> {
    /// Open one cached run whose release can be edited once by a live PCM cue.
    ///
    /// The release fixes the run horizon. The edit uses the same clock and
    /// starts at its frame zero at the first unaccepted block after selection.
    /// It must cover the remaining release duration at the earliest possible
    /// selection. The horizon limit applies to each full trajectory, including
    /// unused edit frames.
    ///
    /// Every monitored window must fit in the finalized PCM prefix that still
    /// leaves at least one unaccepted block. The cue records both the observed
    /// window and the actual decoder cut, which can be later than the window.
    /// The first edited block supplies the successor of the held synthesis hop.
    /// Previously returned PCM stays fixed.
    ///
    /// Preflight refusal returns the same owner and selection. Projection
    /// refusal repeats at that cut because the edit and surface are fixed.
    /// The returned owner can still finish its accepted prefix. Execution
    /// failure retires the owner and its pending edit.
    pub fn new_guarded(
        codec: &VaeCodec,
        surface: &'a LatentControlSurface,
        release: &'a ControlTrajectory,
        edit: &'a ControlTrajectory,
        cue: ControlCueSpec,
        limits: ControlRuntimeLimits,
    ) -> Result<Self, GuardedControlError> {
        let spec = codec.spec();
        let geometry =
            admit(codec, surface, release, limits, spec).map_err(GuardedControlError::Release)?;
        let frames = release.span().frames().get();
        let block = spec.block().get();
        let editable_blocks = frames / block - 1;
        let cue = cue.bind(
            spec.time_base().sample_rate(),
            codec.layout(),
            geometry.finalized_after(editable_blocks),
        )?;

        admit(codec, surface, edit, limits, spec).map_err(GuardedControlError::Edit)?;
        // Restore the held hop before rounding the first window endpoint up to
        // the block that completes it. The admitted horizon bounds the sum.
        let first_cue_blocks = (cue.first_window_end().get() + geometry.held_frames as u64)
            .div_ceil(geometry.block_frames as u64);
        let required = Frames(frames - first_cue_blocks * block);
        let actual = edit.span().frames();
        if actual < required {
            return Err(GuardedControlError::EditTooShort { required, actual });
        }
        Ok(Self::open_admitted(
            codec,
            surface,
            release,
            limits,
            spec,
            geometry,
            Some(GuardedContinuation { edit, cue }),
        ))
    }
}
