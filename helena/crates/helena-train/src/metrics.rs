//! Per-run training metrics (PRD §11.6, FR-050, FR-051).

use std::collections::BTreeMap;

use helena::diffusion::GuidanceSchedule;
use helena::{Conditioning, Continuous, GenerationParams, GenerationRecord, Latent, Result};
use serde::{Deserialize, Serialize};

use crate::inspect::{AudioLatentStats, ConditioningStats};
use crate::trainer::{
    RunCheckpointSelection, TrainStepEvent, TrainStepMetrics, TrainingBatchSource,
};

/// Summary metrics for a single training run.
///
/// Captures the FR-051 run observability surface: loss samples, input-latent
/// statistics, output latent/token statistics, and generation parameters. A
/// `scalars` bag holds final or aggregate metrics that are not tied to one step.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct RunMetrics {
    pub run_id: String,
    pub steps: u64,
    /// `(step, loss)` samples recorded during training.
    pub loss_curve: Vec<(u64, f32)>,
    /// Structured loss samples with batch/source coordinates and auxiliary scalars.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub loss_samples: Vec<RunLossSample>,
    /// Named final / auxiliary scalar metrics.
    pub scalars: BTreeMap<String, f64>,
    /// Best checkpoint selected by the training loop.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub best_checkpoint: Option<RunCheckpointSelection>,
    /// Synchronized training-step timing requested by the caller.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub step_timing: Option<RunStepTiming>,
    /// Input-latent statistics: a summary of the conditioning fed to the
    /// generator (FR-051). Absent until [`set_input_latents`](Self::set_input_latents).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub input_latents: Option<ConditioningStats>,
    /// Output latent/token statistics (FR-051): a summary of the run's audio
    /// latent — the training target during a training run, or the generated
    /// output during a generation run. Absent until
    /// [`set_output_latents`](Self::set_output_latents).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub output_latents: Option<AudioLatentStats>,
    /// Generation parameters used (FR-051). Absent until
    /// [`set_generation`](Self::set_generation).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub generation: Option<GenerationRecord>,
}

/// Training-step latency measured between explicit backend synchronization points.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct RunStepTiming {
    warmup_steps: u64,
    steady_steps: u64,
    cold_step_seconds: f64,
    warmup_seconds: f64,
    steady_seconds: f64,
}

impl RunStepTiming {
    pub(crate) fn new(
        warmup_steps: u64,
        steady_steps: u64,
        cold_step_seconds: f64,
        warmup_seconds: f64,
        steady_seconds: f64,
    ) -> Result<Self> {
        let timing = Self {
            warmup_steps,
            steady_steps,
            cold_step_seconds,
            warmup_seconds,
            steady_seconds,
        };
        timing.validate()?;
        Ok(timing)
    }

    /// Steps completed before the measured steady interval.
    pub fn warmup_steps(self) -> u64 {
        self.warmup_steps
    }

    /// Steps in the measured steady interval.
    pub fn steady_steps(self) -> u64 {
        self.steady_steps
    }

    /// Synchronized duration of the first training step.
    pub fn cold_step_seconds(self) -> f64 {
        self.cold_step_seconds
    }

    /// Sum of synchronized warmup-step durations.
    pub fn warmup_seconds(self) -> f64 {
        self.warmup_seconds
    }

    /// Sum of synchronized steady-step durations.
    pub fn steady_seconds(self) -> f64 {
        self.steady_seconds
    }

    /// Mean synchronized duration per steady training step.
    pub fn steady_seconds_per_step(self) -> f64 {
        self.steady_seconds / self.steady_steps as f64
    }

    /// Sum of all synchronized training-step durations.
    pub fn training_seconds(self) -> f64 {
        self.warmup_seconds + self.steady_seconds
    }

    fn validate(self) -> Result<()> {
        let valid = self.warmup_steps > 0
            && self.steady_steps > 0
            && self.cold_step_seconds.is_finite()
            && self.cold_step_seconds >= 0.0
            && self.warmup_seconds.is_finite()
            && self.warmup_seconds >= 0.0
            && self.steady_seconds.is_finite()
            && self.steady_seconds > 0.0;
        if !valid {
            return Err(helena::Error::validation(
                "step timing requires non-zero intervals and finite non-negative durations",
            ));
        }
        Ok(())
    }
}

#[derive(Deserialize)]
struct RunStepTimingWire {
    warmup_steps: u64,
    steady_steps: u64,
    cold_step_seconds: f64,
    warmup_seconds: f64,
    steady_seconds: f64,
}

impl<'de> Deserialize<'de> for RunStepTiming {
    fn deserialize<D>(deserializer: D) -> std::result::Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let wire = RunStepTimingWire::deserialize(deserializer)?;
        Self::new(
            wire.warmup_steps,
            wire.steady_steps,
            wire.cold_step_seconds,
            wire.warmup_seconds,
            wire.steady_seconds,
        )
        .map_err(serde::de::Error::custom)
    }
}

impl RunMetrics {
    /// A fresh metrics record for `run_id`.
    pub fn new(run_id: impl Into<String>) -> Self {
        Self {
            run_id: run_id.into(),
            ..Default::default()
        }
    }

    /// Record a loss sample and advance the step counter.
    pub fn record_loss(&mut self, step: u64, loss: f32) {
        self.loss_curve.push((step, loss));
        self.steps = self.steps.max(step + 1);
    }

    /// Record a structured loss sample for one completed step.
    pub fn record_step_metrics(&mut self, event: TrainStepEvent, metrics: &TrainStepMetrics) {
        let step = event.completed_steps().saturating_sub(1);
        self.record_loss(step, metrics.loss());
        self.loss_samples
            .push(RunLossSample::from_step(event, metrics));
    }

    /// Set a named scalar metric.
    pub fn set_scalar(&mut self, name: impl Into<String>, value: f64) {
        self.scalars.insert(name.into(), value);
    }

    /// Record the checkpoint selected by the loop's best-checkpoint policy.
    pub fn set_best_checkpoint(&mut self, selection: RunCheckpointSelection) {
        self.best_checkpoint = Some(selection);
    }

    /// Record input-latent statistics from the encoder output (FR-051).
    pub fn set_input_latents(&mut self, conditioning: &Conditioning) {
        self.input_latents = Some(ConditioningStats::from(conditioning));
    }

    /// Record input-latent statistics pooled across a whole dataset's
    /// conditioning sets (FR-051), so a later example's pathology is not hidden
    /// behind the representative first one.
    pub fn set_input_latents_pooled<'a>(
        &mut self,
        sets: impl IntoIterator<Item = &'a Conditioning>,
    ) {
        self.input_latents = Some(ConditioningStats::pooled(sets));
    }

    /// Record output latent statistics (FR-051) from a run's continuous target.
    pub fn set_output_latents(&mut self, latent: &Latent<Continuous>) {
        self.output_latents = Some(AudioLatentStats::from_continuous(latent));
    }

    /// Record output-latent statistics pooled across a whole dataset's continuous
    /// targets (FR-051). Targets are continuous by type, so no kind-mixing case can
    /// arise; an empty set is still an error (nothing to summarize). On error
    /// nothing is recorded; the caller decides whether a missing summary is fatal.
    /// `Trainer::run` treats it as best-effort observability and proceeds — the
    /// two-tier policy is preserved.
    pub fn set_output_latents_pooled<'a>(
        &mut self,
        latents: impl IntoIterator<Item = &'a Latent<Continuous>>,
    ) -> Result<()> {
        self.output_latents = Some(AudioLatentStats::pooled_continuous(latents)?);
        Ok(())
    }

    /// Record the generation parameters used (FR-051), as the serializable
    /// [`GenerationRecord`] mirror so the logged knobs cannot drift from a replay.
    /// Training-side inspection samples apply no guidance schedule, so the record
    /// pins [`GuidanceSchedule::Constant`].
    pub fn set_generation(&mut self, params: &GenerationParams) {
        self.generation = Some(GenerationRecord::new(params, GuidanceSchedule::Constant));
    }

    /// Serialize the metrics to pretty JSON for the run report.
    pub fn to_json_string(&self) -> Result<String> {
        Ok(serde_json::to_string_pretty(self)?)
    }
}

/// One structured loss sample from a successful training step.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RunLossSample {
    pub completed_steps: u64,
    pub epoch: u64,
    pub epoch_step: usize,
    pub batch_index: usize,
    pub batches: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<TrainingBatchSource>,
    pub loss: f32,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub scalars: BTreeMap<String, f64>,
}

impl RunLossSample {
    fn from_step(event: TrainStepEvent, metrics: &TrainStepMetrics) -> Self {
        Self {
            completed_steps: event.completed_steps(),
            epoch: event.epoch(),
            epoch_step: event.epoch_step(),
            batch_index: event.batch_index(),
            batches: event.batches(),
            source: event.source(),
            loss: metrics.loss(),
            scalars: metrics.scalars().clone(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn records_loss_and_tracks_steps() {
        let mut m = RunMetrics::new("run_0");
        m.record_loss(0, 1.5);
        m.record_loss(10, 0.5);
        assert_eq!(m.loss_curve.len(), 2);
        assert_eq!(m.steps, 11);
    }

    #[test]
    fn records_structured_step_metrics() {
        let mut m = RunMetrics::new("run_0");
        let event = TrainStepEvent::new(
            7,
            20,
            2,
            5,
            Some(TrainingBatchSource::waveform_window(1, 9, 1440)),
        );
        let metrics = TrainStepMetrics::new(3.0)
            .unwrap()
            .with_scalar("vae.kl_loss", 0.25)
            .unwrap();

        m.record_step_metrics(event, &metrics);

        assert_eq!(m.loss_curve, vec![(6, 3.0)]);
        assert_eq!(m.steps, 7);
        let sample = &m.loss_samples[0];
        assert_eq!(sample.completed_steps, 7);
        assert_eq!(sample.epoch, 2);
        assert_eq!(sample.epoch_step, 3);
        assert_eq!(sample.source.unwrap().window_index, 9);
        assert_eq!(sample.scalars["vae.kl_loss"], 0.25);
    }

    #[test]
    fn records_fr051_inspection_quantities() {
        use helena::{
            ClipDuration, Conditioning, Continuous, FrameSeq, GlobalLatent, GuidanceScale, Latent,
            SampleRate, Seed, SeedPolicy, Temperature, Tensor, TimeBase,
        };
        use std::num::NonZeroU32;

        fn tb() -> TimeBase {
            TimeBase::new(
                SampleRate::try_from(48_000).unwrap(),
                NonZeroU32::new(480).unwrap(),
            )
        }

        let mut m = RunMetrics::new("run_0");
        let global = GlobalLatent::new(Tensor::new([1, 2], vec![1.0, -1.0]).unwrap()).unwrap();
        m.set_input_latents(&Conditioning::new().with_global(global));
        // Targets are continuous by type now (the token target enum is gone).
        let target =
            Latent::<Continuous>::new(FrameSeq::new(2, 2, vec![0.1, 0.2, 0.3, 0.4]).unwrap(), tb());
        m.set_output_latents(&target);
        m.set_generation(&GenerationParams {
            duration: ClipDuration::new(1.0).unwrap(),
            seed: SeedPolicy::Seeded {
                seed: Seed(7),
                temperature: Temperature::new(0.8).unwrap(),
            },
            guidance: GuidanceScale::NEUTRAL,
        });

        // The three FR-051 quantities are present and structurally faithful.
        assert!(m.input_latents.as_ref().unwrap().z_global.is_some());
        assert!(matches!(
            m.output_latents.as_ref().unwrap(),
            AudioLatentStats::Continuous(s) if s.count == 4
        ));
        assert_eq!(
            m.generation.as_ref().unwrap().params().seed.seed(),
            Some(Seed(7))
        );

        // Unset quantities stay out of the serialized report.
        let bare = RunMetrics::new("bare").to_json_string().unwrap();
        assert!(
            !bare.contains("input_latents"),
            "absent stats omitted: {bare}"
        );
    }
}
