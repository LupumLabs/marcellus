use std::fmt;
use std::io::{self, IsTerminal, Write};
use std::time::Instant;

use helena_train::{TrainProgress, TrainStepEvent, TrainStepMetrics};

use step_gate::StepProgressGate;

mod step_gate;

const TRAIN_PROGRESS_ENV: &str = "HELENA_TRAIN_PROGRESS";
const TRAIN_PROGRESS_EVERY_ENV: &str = "HELENA_TRAIN_PROGRESS_EVERY";

pub(super) struct StderrWaveformProgress {
    enabled: bool,
    backend: &'static str,
    train_sampling: &'static str,
    train_frames_per_step: usize,
    target_frames: usize,
    step_gate: StepProgressGate,
    started: Instant,
}

impl StderrWaveformProgress {
    pub(super) fn new(
        total_steps: u64,
        backend: &'static str,
        train_sampling: &'static str,
        train_frames_per_step: usize,
        target_frames: usize,
    ) -> Self {
        let requested_interval = std::env::var(TRAIN_PROGRESS_EVERY_ENV)
            .ok()
            .and_then(|value| value.parse::<u64>().ok())
            .filter(|&value| value > 0);
        Self {
            enabled: io::stderr().is_terminal() || std::env::var_os(TRAIN_PROGRESS_ENV).is_some(),
            backend,
            train_sampling,
            train_frames_per_step,
            target_frames,
            step_gate: StepProgressGate::for_total_steps(total_steps, requested_interval),
            started: Instant::now(),
        }
    }

    fn should_emit_step(&self, completed_steps: u64, total_steps: u64) -> bool {
        self.step_gate.should_emit(completed_steps, total_steps)
    }

    fn emit(&self, args: fmt::Arguments<'_>) {
        if self.enabled {
            emit_waveform_progress(args);
        }
    }
}

impl TrainProgress for StderrWaveformProgress {
    fn started(&self, total_steps: u64, batches: usize) {
        self.step_gate.reset();
        self.emit(format_args!(
            "waveform-overfit: training {total_steps} step(s) over {batches} concatenated target(s) on {} ({}: {}/{} frame(s)/step)",
            self.backend,
            self.train_sampling,
            self.train_frames_per_step,
            self.target_frames
        ));
    }

    fn step_completed(&self, event: TrainStepEvent, metrics: &TrainStepMetrics) {
        if self.should_emit_step(event.completed_steps(), event.total_steps()) {
            self.emit(format_args!(
                "waveform-overfit: step {}/{} ({:.1}%) loss {:.6}",
                event.completed_steps(),
                event.total_steps(),
                event.completed_steps() as f64 * 100.0 / event.total_steps().max(1) as f64,
                metrics.loss()
            ));
        }
    }

    fn finished(&self, total_steps: u64) {
        self.emit(format_args!(
            "waveform-overfit: finished {total_steps} step(s) in {:.1}s",
            self.started.elapsed().as_secs_f64()
        ));
    }
}

fn emit_waveform_progress(args: fmt::Arguments<'_>) {
    let mut stderr = io::stderr().lock();
    let _ = stderr.write_fmt(args);
    let _ = stderr.write_all(b"\n");
}
