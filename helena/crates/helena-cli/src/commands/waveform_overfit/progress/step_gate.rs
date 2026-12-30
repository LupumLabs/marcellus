use std::cell::Cell;

pub(super) struct StepProgressGate {
    next_step: Cell<u64>,
    interval: u64,
}

impl StepProgressGate {
    pub(super) fn for_total_steps(total_steps: u64, requested_interval: Option<u64>) -> Self {
        let interval = requested_interval.unwrap_or_else(|| (total_steps / 20).max(1));
        Self {
            next_step: Cell::new(interval),
            interval,
        }
    }

    pub(super) fn reset(&self) {
        self.next_step.set(self.interval);
    }

    pub(super) fn should_emit(&self, completed_steps: u64, total_steps: u64) -> bool {
        if completed_steps == total_steps {
            return true;
        }
        let next = self.next_step.get();
        if completed_steps < next {
            return false;
        }
        self.next_step.set(next.saturating_add(self.interval));
        true
    }
}

#[cfg(test)]
mod tests {
    use super::StepProgressGate;

    #[test]
    fn emits_at_requested_interval_once() {
        let gate = StepProgressGate::for_total_steps(100, Some(7));

        assert!(!gate.should_emit(6, 100));
        assert!(gate.should_emit(7, 100));
        assert!(!gate.should_emit(7, 100));
        assert!(!gate.should_emit(13, 100));
        assert!(gate.should_emit(14, 100));
    }

    #[test]
    fn reset_restarts_the_interval() {
        let gate = StepProgressGate::for_total_steps(100, Some(7));

        assert!(gate.should_emit(7, 100));
        gate.reset();
        assert!(gate.should_emit(7, 100));
    }

    #[test]
    fn always_emits_completion() {
        let gate = StepProgressGate::for_total_steps(100, Some(7));

        assert!(gate.should_emit(100, 100));
    }
}
