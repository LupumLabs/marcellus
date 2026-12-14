use super::{Horizon, HybridError, horizon::INFINITY_BITS};

fn duration_between(source_time: f64, target_time: f64) -> f64 {
    target_time - source_time
}

/// An admitted finite target and positive finite duration.
pub(super) struct DelayInterval {
    target_time: f64,
    duration: f64,
}

impl DelayInterval {
    pub(super) fn new(source_time: f64, target_time: f64) -> Result<Self, HybridError> {
        let duration = duration_between(source_time, target_time);
        Self::admit(target_time, duration)
    }

    fn admit(target_time: f64, duration: f64) -> Result<Self, HybridError> {
        let Some(target) = Horizon::new(target_time) else {
            return Err(HybridError::Time);
        };
        let duration_bits = duration.to_bits();
        // Positive finite binary64 words lie strictly between +0 and +infinity.
        if duration_bits == 0 || duration_bits >= INFINITY_BITS {
            return Err(HybridError::Time);
        }
        Ok(Self {
            target_time: target.value(),
            duration,
        })
    }

    pub(super) fn target_time(&self) -> f64 {
        self.target_time
    }

    pub(super) fn duration(&self) -> f64 {
        self.duration
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    proptest! {
        #[test]
        fn construction_admits_the_computed_duration(
            source_bits in any::<u64>(), target_bits in any::<u64>(),
        ) {
            let source = f64::from_bits(source_bits);
            let target = f64::from_bits(target_bits);
            let duration = target - source;
            let admitted = target.is_finite() && duration.is_finite() && duration > 0.0;
            match DelayInterval::new(source, target) {
                Ok(interval) => {
                    prop_assert!(admitted);
                    prop_assert_eq!(interval.target_time().to_bits(), target_bits);
                    prop_assert_eq!(interval.duration().to_bits(), duration.to_bits());
                }
                Err(error) => {
                    prop_assert!(!admitted);
                    prop_assert!(matches!(error, HybridError::Time));
                }
            }
        }

        #[test]
        fn admission_matches_native_float_classification(
            target_bits in any::<u64>(), duration_bits in any::<u64>(),
        ) {
            let target = f64::from_bits(target_bits);
            let duration = f64::from_bits(duration_bits);
            let admitted = target.is_finite() && duration.is_finite() && duration > 0.0;
            match DelayInterval::admit(target, duration) {
                Ok(interval) => {
                    prop_assert!(admitted);
                    prop_assert_eq!(interval.target_time().to_bits(), target_bits);
                    prop_assert_eq!(interval.duration().to_bits(), duration_bits);
                }
                Err(error) => {
                    prop_assert!(!admitted);
                    prop_assert!(matches!(error, HybridError::Time));
                }
            }
        }
    }

    #[test]
    fn source_subtraction_and_admission_preserve_boundary_words() {
        let tiny = f64::from_bits(1);
        for (source, target, expected) in [
            (0.0, tiny, Some(tiny)),
            (-tiny, -0.0, Some(tiny)),
            (-2.0, -1.0, Some(1.0)),
            (0.0, f64::MAX, Some(f64::MAX)),
            (0.0, 0.0, None),
            (0.0, -0.0, None),
            (1.0, 1.0, None),
            (1.0, 0.0, None),
            (-f64::MAX, f64::MAX, None),
            (f64::INFINITY, 1.0, None),
            (f64::NEG_INFINITY, 1.0, None),
            (0.0, f64::INFINITY, None),
            (0.0, f64::NEG_INFINITY, None),
            (f64::NAN, 1.0, None),
            (0.0, f64::NAN, None),
        ] {
            match (DelayInterval::new(source, target), expected) {
                (Ok(interval), Some(duration)) => {
                    assert_eq!(interval.target_time().to_bits(), target.to_bits());
                    assert_eq!(interval.duration().to_bits(), duration.to_bits());
                }
                (Err(HybridError::Time), None) => {}
                _ => panic!("unexpected interval admission for {source:?} -> {target:?}"),
            }
        }
    }
}
