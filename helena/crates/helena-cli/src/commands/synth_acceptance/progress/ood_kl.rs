use std::sync::atomic::{AtomicUsize, Ordering};

pub(super) struct OodKlProgress {
    total_samples: usize,
    completed_samples: AtomicUsize,
    next_sample: AtomicUsize,
    sample_step: usize,
}

impl OodKlProgress {
    pub(super) fn new(total_samples: usize) -> Self {
        let sample_step = (total_samples / 20).max(1);
        Self {
            total_samples,
            completed_samples: AtomicUsize::new(0),
            next_sample: AtomicUsize::new(sample_step),
            sample_step,
        }
    }

    pub(super) fn total_samples(&self) -> usize {
        self.total_samples
    }

    pub(super) fn next_completed_sample(&self) -> usize {
        self.completed_samples.fetch_add(1, Ordering::Relaxed) + 1
    }

    pub(super) fn should_emit_sample(&self, completed: usize) -> bool {
        if completed == self.total_samples {
            return true;
        }
        loop {
            let next = self.next_sample.load(Ordering::Relaxed);
            if completed < next {
                return false;
            }
            let new_next = next.saturating_add(self.sample_step);
            if self
                .next_sample
                .compare_exchange(next, new_next, Ordering::Relaxed, Ordering::Relaxed)
                .is_ok()
            {
                return true;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::OodKlProgress;

    #[test]
    fn sample_progress_emits_at_twentieths_and_completion() {
        let progress = OodKlProgress::new(40);

        assert_eq!(progress.next_completed_sample(), 1);
        assert!(!progress.should_emit_sample(1));
        assert_eq!(progress.next_completed_sample(), 2);
        assert!(progress.should_emit_sample(2));
        assert!(progress.should_emit_sample(40));
    }
}
