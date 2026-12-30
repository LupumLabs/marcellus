use std::fmt;
use std::io::{self, IsTerminal, Write};
use std::time::Instant;

use helena_train::{
    CheckpointKind, CheckpointSaveEvent, TrainProgress, TrainStepEvent, TrainStepMetrics,
};

use cadence::StepProgressCadence;
use spikes::LossSpikeDetector;
use step_line::TrainVaeStepLine;

mod cadence;
mod scalars;
mod spikes;
mod step_line;

const TRAIN_PROGRESS_ENV: &str = "HELENA_TRAIN_PROGRESS";
const LOSS_SPIKE_FACTOR: f64 = 10.0;

pub(super) struct StderrTrainVaeProgress {
    enabled: bool,
    backend: &'static str,
    cadence: StepProgressCadence,
    loss_spikes: LossSpikeDetector,
    started: Instant,
}

impl StderrTrainVaeProgress {
    pub(super) fn new(total_steps: u64, backend: &'static str) -> Self {
        Self {
            enabled: io::stderr().is_terminal() || std::env::var_os(TRAIN_PROGRESS_ENV).is_some(),
            backend,
            cadence: StepProgressCadence::for_total_steps(total_steps),
            loss_spikes: LossSpikeDetector::new(),
            started: Instant::now(),
        }
    }

    fn emit(&self, args: fmt::Arguments<'_>) {
        if self.enabled {
            emit_train_vae_progress(args);
        }
    }

    fn emit_step(&self, event: TrainStepEvent, metrics: &TrainStepMetrics, anomaly: bool) {
        let line = TrainVaeStepLine::new(event, metrics, anomaly, self.started.elapsed());
        self.emit(format_args!("{line}"));
    }
}

impl TrainProgress for StderrTrainVaeProgress {
    fn started(&self, total_steps: u64, batches: usize) {
        self.emit(format_args!(
            "train-vae: training {total_steps} step(s) over {batches} waveform window(s) on {}",
            self.backend
        ));
    }

    fn checkpoint_saved(&self, event: CheckpointSaveEvent) {
        match event.kind() {
            CheckpointKind::Latest => {
                let suffix = if event.final_step() { " final" } else { "" };
                self.emit(format_args!(
                    "train-vae: saved{suffix} checkpoint at step {}",
                    event.completed_steps()
                ));
            }
            CheckpointKind::BestEpochMeanLoss => {
                if let Some(score) = event.score() {
                    self.emit(format_args!(
                        "train-vae: saved best checkpoint at step {} ({} {:.6} over {} window(s))",
                        event.completed_steps(),
                        score.name(),
                        score.value(),
                        score.samples().get()
                    ));
                }
            }
        }
    }

    fn step_completed(&self, event: TrainStepEvent, metrics: &TrainStepMetrics) {
        let spike = self.loss_spikes.observe(metrics.loss());
        if self
            .cadence
            .should_emit(event.completed_steps(), event.total_steps())
            || spike
        {
            self.emit_step(event, metrics, spike);
        }
    }

    fn finished(&self, total_steps: u64) {
        self.emit(format_args!(
            "train-vae: finished {total_steps} step(s) in {:.1}s",
            self.started.elapsed().as_secs_f64()
        ));
    }
}

fn emit_train_vae_progress(args: fmt::Arguments<'_>) {
    let mut stderr = io::stderr().lock();
    let _ = stderr.write_fmt(args);
    let _ = stderr.write_all(b"\n");
}
