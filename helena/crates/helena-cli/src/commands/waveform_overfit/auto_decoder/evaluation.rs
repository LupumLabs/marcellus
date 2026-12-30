use helena::Result;
use helena_train::{
    WaveformAutoDecoderEvaluationSpec, WaveformAutoDecoderFrameContext, WaveformBatch,
};

use super::super::coordinates::{
    WaveformAutoDecoderCoordinatePlan, WaveformSourceTimeline, auto_decoder_frame_context,
};
use super::super::targets::WaveformOverfitTargets;

pub(super) struct AutoDecoderEvaluationPlan<'a> {
    train_frame_context: WaveformAutoDecoderFrameContext,
    heldout: Option<AutoDecoderHeldoutEvaluation<'a>>,
}

impl<'a> AutoDecoderEvaluationPlan<'a> {
    pub(super) fn new(
        coordinate_plan: WaveformAutoDecoderCoordinatePlan,
        targets: &'a WaveformOverfitTargets,
        timeline: Option<&WaveformSourceTimeline>,
    ) -> Result<Self> {
        let mode = coordinate_plan.mode();
        let train_frame_context =
            auto_decoder_frame_context(mode, targets.train_windows(), timeline)?;
        let heldout = if let Some(target) = targets.heldout_target_batch() {
            let frame_context =
                auto_decoder_frame_context(mode, targets.heldout_windows(), timeline)?;
            Some(AutoDecoderHeldoutEvaluation {
                target,
                frame_context,
            })
        } else {
            None
        };

        Ok(Self {
            train_frame_context,
            heldout,
        })
    }

    pub(super) fn train_frame_context(&self) -> &WaveformAutoDecoderFrameContext {
        &self.train_frame_context
    }

    pub(super) fn evaluation_specs(&self) -> Vec<WaveformAutoDecoderEvaluationSpec<'_>> {
        self.heldout
            .as_ref()
            .map(|heldout| WaveformAutoDecoderEvaluationSpec {
                target: heldout.target,
                frame_context: &heldout.frame_context,
            })
            .into_iter()
            .collect()
    }
}

struct AutoDecoderHeldoutEvaluation<'a> {
    target: &'a WaveformBatch,
    frame_context: WaveformAutoDecoderFrameContext,
}
