use std::sync::atomic::{AtomicUsize, Ordering};

pub(super) struct BatchProgressGate {
    next_batch: AtomicUsize,
    batch_step: usize,
}

impl BatchProgressGate {
    pub(super) fn for_total_batches(total_batches: usize) -> Self {
        let batch_step = (total_batches / 20).max(1);
        Self {
            next_batch: AtomicUsize::new(batch_step),
            batch_step,
        }
    }

    pub(super) fn should_emit(&self, completed: usize, total: usize) -> bool {
        if completed == total {
            return true;
        }
        loop {
            let next = self.next_batch.load(Ordering::Relaxed);
            if completed < next {
                return false;
            }
            let new_next = next.saturating_add(self.batch_step);
            if self
                .next_batch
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
    use super::BatchProgressGate;

    #[test]
    fn emits_at_twentieths_once() {
        let gate = BatchProgressGate::for_total_batches(100);

        assert!(!gate.should_emit(4, 100));
        assert!(gate.should_emit(5, 100));
        assert!(!gate.should_emit(5, 100));
        assert!(!gate.should_emit(9, 100));
        assert!(gate.should_emit(10, 100));
    }

    #[test]
    fn always_emits_completion() {
        let gate = BatchProgressGate::for_total_batches(100);

        assert!(gate.should_emit(100, 100));
    }
}
