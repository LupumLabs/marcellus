use std::cell::Cell;

const TRAIN_PROGRESS_EVERY_ENV: &str = "HELENA_TRAIN_PROGRESS_EVERY";

pub(super) struct StepProgressCadence {
    next_step: Cell<u64>,
    step_interval: u64,
}

impl StepProgressCadence {
    pub(super) fn for_total_steps(total_steps: u64) -> Self {
        let step_interval = std::env::var(TRAIN_PROGRESS_EVERY_ENV)
            .ok()
            .and_then(|value| value.parse::<u64>().ok())
            .filter(|&value| value > 0)
            .unwrap_or_else(|| (total_steps / 20).max(1));
        Self::with_interval(step_interval)
    }

    fn with_interval(step_interval: u64) -> Self {
        debug_assert!(step_interval > 0);
        Self {
            next_step: Cell::new(step_interval),
            step_interval,
        }
    }

    pub(super) fn should_emit(&self, completed_steps: u64, total_steps: u64) -> bool {
        if completed_steps == total_steps {
            return true;
        }
        let next = self.next_step.get();
        if completed_steps < next {
            return false;
        }
        self.next_step.set(next.saturating_add(self.step_interval));
        true
    }
}

#[cfg(test)]
mod tests {
    use super::StepProgressCadence;

    #[test]
    fn cadence_emits_on_interval_and_final_step() {
        let cadence = StepProgressCadence::with_interval(5);

        assert!(!cadence.should_emit(4, 12));
        assert!(cadence.should_emit(5, 12));
        assert!(!cadence.should_emit(9, 12));
        assert!(cadence.should_emit(10, 12));
        assert!(cadence.should_emit(12, 12));
    }
}
