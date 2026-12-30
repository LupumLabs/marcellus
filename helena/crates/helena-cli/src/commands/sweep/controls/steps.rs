use std::num::NonZeroUsize;

use helena::{Error, Result};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::commands::sweep) struct SweepStepCount {
    count: NonZeroUsize,
}

impl SweepStepCount {
    pub(in crate::commands::sweep::controls) fn new(count: NonZeroUsize) -> Result<Self> {
        if count.get() < 2 {
            return Err(Error::validation(
                "a response curve needs at least two sweep steps (--sweep-steps >= 2)",
            ));
        }
        Ok(Self { count })
    }

    pub(in crate::commands::sweep) fn get(self) -> usize {
        self.count.get()
    }

    pub(in crate::commands::sweep::controls) fn last_index(self) -> usize {
        self.count.get() - 1
    }
}
