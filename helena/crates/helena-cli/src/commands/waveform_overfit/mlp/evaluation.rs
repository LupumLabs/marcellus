use helena::{Error, Result};
use helena_train::{WaveformBatch, WaveformMlpEvaluationSpec, WaveformMlpFrameContext};

use super::super::coordinates::{
    WaveformMlpCoordinateMode, WaveformMlpCoordinatePlan, WaveformSourceTimeline,
    local_global_frame_context,
};
use super::super::targets::WaveformOverfitTargets;

pub(super) struct MlpEvaluationPlan<'a> {
    frame_context: Option<WaveformMlpFrameContext>,
    heldout: Option<MlpHeldoutEvaluation<'a>>,
}

impl<'a> MlpEvaluationPlan<'a> {
    pub(super) fn new(
        coordinate_plan: WaveformMlpCoordinatePlan,
        targets: &'a WaveformOverfitTargets,
        timeline: Option<&WaveformSourceTimeline>,
    ) -> Result<Self> {
        let mode = coordinate_plan.mode();
        let frame_context = match mode {
            WaveformMlpCoordinateMode::Global => None,
            WaveformMlpCoordinateMode::LocalGlobal => Some(local_global_frame_context(
                targets.train_windows(),
                require_timeline(timeline)?,
            )?),
        };
        let heldout = match (mode, targets.heldout_target_batch()) {
            (_, None) => None,
            (WaveformMlpCoordinateMode::Global, Some(target)) => Some(MlpHeldoutEvaluation {
                target,
                frame_context: None,
            }),
            (WaveformMlpCoordinateMode::LocalGlobal, Some(target)) => Some(MlpHeldoutEvaluation {
                target,
                frame_context: Some(local_global_frame_context(
                    targets.heldout_windows(),
                    require_timeline(timeline)?,
                )?),
            }),
        };

        Ok(Self {
            frame_context,
            heldout,
        })
    }

    pub(super) fn frame_context(&self) -> Option<&WaveformMlpFrameContext> {
        self.frame_context.as_ref()
    }

    pub(super) fn evaluation_specs(&self) -> Vec<WaveformMlpEvaluationSpec<'_>> {
        self.heldout
            .as_ref()
            .map(|heldout| WaveformMlpEvaluationSpec {
                target: heldout.target,
                frame_context: heldout.frame_context.as_ref(),
            })
            .into_iter()
            .collect()
    }
}

struct MlpHeldoutEvaluation<'a> {
    target: &'a WaveformBatch,
    frame_context: Option<WaveformMlpFrameContext>,
}

fn require_timeline(timeline: Option<&WaveformSourceTimeline>) -> Result<&WaveformSourceTimeline> {
    timeline.ok_or_else(|| {
        Error::validation("waveform-overfit local-global MLP requires a source timeline")
    })
}
