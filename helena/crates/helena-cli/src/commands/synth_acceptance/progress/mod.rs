use std::io::{self, IsTerminal};
use std::time::Instant;

use ood_kl::OodKlProgress;

mod codec;
mod ood_kl;

pub(super) use codec::ProgressCodec;

pub(super) struct StderrSynthAcceptanceProgress {
    enabled: bool,
    backend: &'static str,
    ood_kl: OodKlProgress,
    started: Instant,
}

impl StderrSynthAcceptanceProgress {
    pub(super) fn new(total_kl_samples: usize, backend: &'static str) -> Self {
        Self {
            enabled: io::stderr().is_terminal(),
            backend,
            ood_kl: OodKlProgress::new(total_kl_samples),
            started: Instant::now(),
        }
    }

    pub(super) fn started(
        &self,
        sweeps: usize,
        sensitivity_points: usize,
        runtime_paths: usize,
        runtime_latent_frames: usize,
        in_domain_kl_samples: usize,
        probe_kl_samples: usize,
    ) {
        if self.enabled {
            eprintln!(
                "synth-acceptance: measuring {sweeps} sweep(s), {sensitivity_points} sensitivity \
                 point(s), {runtime_paths} runtime path(s) over {runtime_latent_frames} latent \
                 frame(s), and {in_domain_kl_samples}+{probe_kl_samples} OOD-KL sample(s) on {}",
                self.backend
            );
        }
    }

    fn ood_kl_sample_encoded(&self) {
        let completed = self.ood_kl.next_completed_sample();
        if self.enabled && self.ood_kl.should_emit_sample(completed) {
            let total = self.ood_kl.total_samples();
            let percent = completed as f64 * 100.0 / total as f64;
            eprintln!(
                "synth-acceptance: encoded OOD-KL sample {completed}/{total} ({percent:.0}%)"
            );
        }
    }

    pub(super) fn finished(&self) {
        if self.enabled {
            eprintln!(
                "synth-acceptance: finished in {:.1}s",
                self.started.elapsed().as_secs_f64()
            );
        }
    }
}
