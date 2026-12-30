use std::fmt;
use std::io::{self, IsTerminal, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use helena_train::{
    CheckpointKind, CheckpointSaveEvent, ResidualProbeCorpusProgress, ResidualProbeCorpusRuntime,
    TrainProgress, TrainStepEvent, TrainStepMetrics,
};

const TRAIN_PROGRESS_ENV: &str = "HELENA_TRAIN_PROGRESS";

pub(in crate::commands) struct StderrResidualProbeCorpusProgress {
    enabled: bool,
    command: &'static str,
    runtime: ResidualProbeCorpusRuntime,
    started: Instant,
    last_emitted: AtomicUsize,
}

impl StderrResidualProbeCorpusProgress {
    pub(in crate::commands) fn new(runtime: ResidualProbeCorpusRuntime) -> Self {
        Self::for_command("train-residual-probe", runtime)
    }

    pub(in crate::commands) fn for_command(
        command: &'static str,
        runtime: ResidualProbeCorpusRuntime,
    ) -> Self {
        Self {
            enabled: io::stderr().is_terminal() || std::env::var_os(TRAIN_PROGRESS_ENV).is_some(),
            command,
            runtime,
            started: Instant::now(),
            last_emitted: AtomicUsize::new(0),
        }
    }

    fn emit(&self, args: fmt::Arguments<'_>) {
        if !self.enabled {
            return;
        }
        let mut stderr = io::stderr().lock();
        let _ = stderr.write_fmt(args);
        let _ = stderr.write_all(b"\n");
    }
}

impl ResidualProbeCorpusProgress for StderrResidualProbeCorpusProgress {
    fn started(&self, total_batches: usize) {
        match self.runtime {
            ResidualProbeCorpusRuntime::CpuParallel => self.emit(format_args!(
                "{}: freezing {total_batches} window(s) on cpu with Rayon",
                self.command
            )),
            ResidualProbeCorpusRuntime::Wgpu { batch_size } => self.emit(format_args!(
                "{}: freezing {total_batches} window(s) on wgpu (batch size {batch_size})",
                self.command
            )),
        }
    }

    fn batches_frozen(&self, completed_batches: usize, total_batches: usize) {
        let interval = (total_batches / 100).max(1);
        let last_emitted = self.last_emitted.load(Ordering::Relaxed);
        if last_emitted != 0
            && completed_batches != total_batches
            && completed_batches.saturating_sub(last_emitted) < interval
        {
            return;
        }
        if completed_batches
            <= self
                .last_emitted
                .fetch_max(completed_batches, Ordering::Relaxed)
        {
            return;
        }
        let percent = completed_batches as f64 * 100.0 / total_batches as f64;
        self.emit(format_args!(
            "{}: froze {completed_batches}/{total_batches} windows ({percent:.0}%), elapsed {:.1}s",
            self.command,
            self.started.elapsed().as_secs_f64()
        ));
    }

    fn finished(&self, total_batches: usize) {
        self.emit(format_args!(
            "{}: froze {total_batches} window(s) in {:.1}s",
            self.command,
            self.started.elapsed().as_secs_f64()
        ));
    }
}

pub(in crate::commands) struct StderrResidualProbeProgress {
    enabled: bool,
    backend: &'static str,
    command: &'static str,
    started: Instant,
}

impl StderrResidualProbeProgress {
    pub(in crate::commands) fn new(backend: &'static str) -> Self {
        Self::for_command("train-residual-probe", backend)
    }

    pub(in crate::commands) fn for_command(command: &'static str, backend: &'static str) -> Self {
        Self {
            enabled: io::stderr().is_terminal() || std::env::var_os(TRAIN_PROGRESS_ENV).is_some(),
            backend,
            command,
            started: Instant::now(),
        }
    }

    fn emit(&self, args: fmt::Arguments<'_>) {
        if !self.enabled {
            return;
        }
        let mut stderr = io::stderr().lock();
        let _ = stderr.write_fmt(args);
        let _ = stderr.write_all(b"\n");
    }
}

impl TrainProgress for StderrResidualProbeProgress {
    fn started(&self, total_steps: u64, batches: usize) {
        self.emit(format_args!(
            "{}: training {total_steps} step(s) over {batches} frozen window(s) on {}",
            self.command, self.backend
        ));
    }

    fn checkpoint_saved(&self, event: CheckpointSaveEvent) {
        let label = match event.kind() {
            CheckpointKind::Latest => "checkpoint",
            CheckpointKind::BestEpochMeanLoss => "best checkpoint",
        };
        self.emit(format_args!(
            "{}: saved {label} at step {}",
            self.command,
            event.completed_steps()
        ));
    }

    fn step_completed(&self, event: TrainStepEvent, metrics: &TrainStepMetrics) {
        let interval = (event.total_steps() / 100).max(1);
        if event.completed_steps() == 1
            || event.completed_steps() == event.total_steps()
            || event.completed_steps().is_multiple_of(interval)
        {
            self.emit(format_args!(
                "{}: step {}/{} loss {:.6}, elapsed {:.1}s",
                self.command,
                event.completed_steps(),
                event.total_steps(),
                metrics.loss(),
                self.started.elapsed().as_secs_f64()
            ));
        }
    }

    fn finished(&self, total_steps: u64) {
        self.emit(format_args!(
            "{}: finished {total_steps} step(s) in {:.1}s",
            self.command,
            self.started.elapsed().as_secs_f64()
        ));
    }
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroUsize;

    use super::*;

    #[test]
    fn wgpu_groups_are_observable_off_the_scalar_cadence() {
        let progress = StderrResidualProbeCorpusProgress::new(ResidualProbeCorpusRuntime::wgpu(
            NonZeroUsize::new(16).unwrap(),
        ));

        progress.batches_frozen(16, 384);
        progress.batches_frozen(32, 384);

        assert_eq!(progress.last_emitted.load(Ordering::Relaxed), 32);
    }
}
