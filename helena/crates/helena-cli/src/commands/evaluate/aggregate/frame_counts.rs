use std::num::NonZeroUsize;

use helena::{Error, Result};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::commands::evaluate) struct EvaluatedFrameCounts {
    generated: NonZeroUsize,
    reference: NonZeroUsize,
    compared: NonZeroUsize,
}

impl EvaluatedFrameCounts {
    pub(in crate::commands::evaluate) fn new(generated: usize, reference: usize) -> Result<Self> {
        let generated = NonZeroUsize::new(generated).ok_or_else(|| {
            Error::validation("generated clip has no frames after waveform validation")
        })?;
        let reference = NonZeroUsize::new(reference).ok_or_else(|| {
            Error::validation("reference clip has no frames after waveform validation")
        })?;
        let compared = NonZeroUsize::new(generated.get().min(reference.get()))
            .expect("minimum of non-zero frame counts is non-zero");
        Ok(Self {
            generated,
            reference,
            compared,
        })
    }

    pub(in crate::commands::evaluate) fn compared(self) -> usize {
        self.compared.get()
    }

    pub(super) fn reference_coverage(self) -> f64 {
        self.compared.get() as f64 / self.reference.get() as f64
    }

    pub(super) fn generated_coverage(self) -> f64 {
        self.compared.get() as f64 / self.generated.get() as f64
    }
}

#[cfg(test)]
mod tests {
    use super::EvaluatedFrameCounts;

    #[test]
    fn frame_counts_reject_empty_clips() {
        assert!(EvaluatedFrameCounts::new(0, 4).is_err());
        assert!(EvaluatedFrameCounts::new(4, 0).is_err());
    }

    #[test]
    fn frame_counts_use_common_prefix_for_coverage() {
        let counts = EvaluatedFrameCounts::new(2, 4).unwrap();

        assert_eq!(counts.compared(), 2);
        assert_eq!(counts.generated_coverage(), 1.0);
        assert_eq!(counts.reference_coverage(), 0.5);
    }
}
