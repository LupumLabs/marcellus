use helena::{Error, Pcm, Result, SampleRate, SourceBatch};
use helena_data::source::read_source_batch;
use helena_infer::EvalBaselineSystem;

use crate::commands::shared::ResolvedContext;

use targets::{codec_roundtrip_targets, target_audio_frame_counts};

mod targets;

pub(super) struct BaselineInputs {
    sources: Option<SourceBatch>,
    targets: Option<Vec<Pcm>>,
    target_frames: Option<Vec<usize>>,
}

impl BaselineInputs {
    pub(super) fn load(ctx: &ResolvedContext, systems: &[EvalBaselineSystem]) -> Result<Self> {
        let needs_source_data = systems.iter().any(|system| system.uses_source_data());
        let needs_rule_based = systems.contains(&EvalBaselineSystem::RuleBasedSonification);
        let needs_target_audio = systems.iter().any(|system| system.uses_target_audio());
        let has_complete_target_audio = ctx
            .manifest
            .items()
            .iter()
            .all(|item| item.audio_path().is_some());
        let targets = if needs_target_audio {
            Some(codec_roundtrip_targets(ctx)?)
        } else {
            None
        };
        let target_frames = if needs_rule_based {
            if let Some(targets) = targets.as_ref() {
                Some(targets.iter().map(Pcm::frames).collect())
            } else if has_complete_target_audio {
                Some(target_audio_frame_counts(ctx)?)
            } else {
                None
            }
        } else {
            None
        };
        let sources = if needs_source_data {
            Some(read_source_batch(&ctx.manifest, &ctx.root)?)
        } else {
            None
        };
        Ok(Self {
            sources,
            targets,
            target_frames,
        })
    }

    pub(super) fn sources(&self) -> Option<&SourceBatch> {
        self.sources.as_ref()
    }

    pub(super) fn target(&self, index: usize) -> Option<&Pcm> {
        self.targets.as_ref().and_then(|targets| targets.get(index))
    }

    pub(super) fn rule_based_frames(
        &self,
        source_index: usize,
        sample_rate: SampleRate,
        clip_duration_seconds: f32,
        item_duration_seconds: Option<f32>,
    ) -> Result<usize> {
        if let Some(frames) = self
            .target_frames
            .as_ref()
            .and_then(|target_frames| target_frames.get(source_index))
        {
            return Ok(*frames);
        }
        let seconds = item_duration_seconds.unwrap_or(clip_duration_seconds);
        let frames = f64::from(seconds) * f64::from(sample_rate.get());
        if !frames.is_finite() || frames <= 0.0 || frames > usize::MAX as f64 {
            return Err(Error::validation(format!(
                "rule-based sonification duration {seconds} at {} Hz is not representable",
                sample_rate.get()
            )));
        }
        Ok(frames.round() as usize)
    }
}
