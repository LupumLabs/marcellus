use helena::{Error, Result};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::commands::sweep) struct SweepAxis {
    index: usize,
}

impl SweepAxis {
    pub(in crate::commands::sweep::controls) fn new(index: usize, cond_dim: usize) -> Result<Self> {
        if index >= cond_dim {
            return Err(Error::validation(format!(
                "--control-dim {index} is out of range for cond_dim {cond_dim} (valid 0..{cond_dim})"
            )));
        }
        Ok(Self { index })
    }

    pub(in crate::commands::sweep) fn get(self) -> usize {
        self.index
    }
}
