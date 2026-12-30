use std::cell::Cell;

use super::LOSS_SPIKE_FACTOR;

pub(super) struct LossSpikeDetector {
    ema: Cell<Option<f64>>,
}

impl LossSpikeDetector {
    pub(super) const fn new() -> Self {
        Self {
            ema: Cell::new(None),
        }
    }

    pub(super) fn observe(&self, loss: f32) -> bool {
        let loss = f64::from(loss);
        let previous = self.ema.get();
        let next = previous.map_or(loss, |ema| 0.99 * ema + 0.01 * loss);
        self.ema.set(Some(next));
        previous.is_some_and(|ema| ema > 0.0 && loss >= ema * LOSS_SPIKE_FACTOR)
    }
}

#[cfg(test)]
mod tests {
    use super::LossSpikeDetector;

    #[test]
    fn first_loss_observation_seeds_the_detector() {
        let detector = LossSpikeDetector::new();

        assert!(!detector.observe(10.0));
    }

    #[test]
    fn zero_baseline_does_not_emit_spikes() {
        let detector = LossSpikeDetector::new();

        assert!(!detector.observe(0.0));
        assert!(!detector.observe(1.0));
    }

    #[test]
    fn spike_detection_uses_previous_ema() {
        let detector = LossSpikeDetector::new();

        assert!(!detector.observe(1.0));
        assert!(detector.observe(11.0));
    }
}
