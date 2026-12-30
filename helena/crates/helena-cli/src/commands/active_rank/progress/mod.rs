use std::io::{self, IsTerminal};
use std::sync::Mutex;
use std::time::Instant;

use helena::{Error, Result};
use helena_train::ActiveRankProgress;

mod batch;
mod timing;

use batch::BatchProgressGate;
use timing::ActiveRankProgressTimingState;
pub(super) use timing::CompletedActiveRankTimings;

pub(super) struct StderrActiveRankProgress {
    enabled: bool,
    backend: &'static str,
    batch_size: usize,
    batch_gate: BatchProgressGate,
    started: Instant,
    timings: Mutex<ActiveRankProgressTimingState>,
}

impl StderrActiveRankProgress {
    pub(super) fn new(total_batches: usize, backend: &'static str, batch_size: usize) -> Self {
        Self {
            enabled: io::stderr().is_terminal(),
            backend,
            batch_size,
            batch_gate: BatchProgressGate::for_total_batches(total_batches),
            started: Instant::now(),
            timings: Mutex::new(ActiveRankProgressTimingState::default()),
        }
    }

    pub(super) fn completed_timings(&self) -> Result<CompletedActiveRankTimings> {
        let timings = self
            .timings
            .lock()
            .map_err(|_| Error::validation("active-rank timing state was poisoned"))?;
        timings.completed()
    }
}

impl ActiveRankProgress for StderrActiveRankProgress {
    fn encoding_started(&self, total_batches: usize) {
        let now = Instant::now();
        if let Ok(mut timings) = self.timings.lock() {
            timings.encoding_started(self.started, now);
        }
        if self.enabled {
            eprintln!(
                "active-rank: encoding {total_batches} waveform window(s) on {} \
                 (batch size {})",
                self.backend, self.batch_size
            );
        }
    }

    fn batch_encoded(&self, completed_batches: usize, total_batches: usize) {
        if self.enabled
            && self
                .batch_gate
                .should_emit(completed_batches, total_batches)
        {
            let percent = completed_batches as f64 * 100.0 / total_batches as f64;
            eprintln!(
                "active-rank: encoded {completed_batches}/{total_batches} windows ({percent:.0}%)"
            );
        }
    }

    fn spectrum_started(&self, observation_count: usize, latent_dim: usize) {
        let now = Instant::now();
        if let Ok(mut timings) = self.timings.lock() {
            timings.spectrum_started(now);
        }
        if self.enabled {
            eprintln!(
                "active-rank: computing spectrum from {observation_count} latent frame(s), \
                 latent_dim {latent_dim}"
            );
        }
    }

    fn finished(&self, active_rank: usize, latent_dim: usize) {
        let now = Instant::now();
        if let Ok(mut timings) = self.timings.lock() {
            timings.finished(self.started, now);
        }
        if self.enabled {
            eprintln!(
                "active-rank: finished in {:.1}s; active_rank {active_rank}/{latent_dim}",
                self.started.elapsed().as_secs_f64()
            );
        }
    }
}
