use std::num::NonZeroUsize;

use helena::{Error, Result};

const DEFAULT_NEIGHBORS: usize = 5;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct PreserveItemCount(usize);

impl PreserveItemCount {
    pub(super) fn new(items: usize) -> Result<Self> {
        if items < 2 {
            return Err(Error::validation(format!(
                "preserve needs at least two manifest items to measure structure across, got {items}"
            )));
        }
        Ok(Self(items))
    }

    pub(super) fn get(self) -> usize {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct PreserveNeighbors(usize);

impl PreserveNeighbors {
    pub(super) fn resolve(
        requested: Option<NonZeroUsize>,
        item_count: PreserveItemCount,
    ) -> Result<Self> {
        let items = item_count.get();
        let neighbors = requested
            .map(NonZeroUsize::get)
            .unwrap_or_else(|| DEFAULT_NEIGHBORS.min(items - 1));
        if neighbors >= items {
            return Err(Error::validation(format!(
                "--neighbors {neighbors} must be less than the item count {items}"
            )));
        }
        Ok(Self(neighbors))
    }

    pub(super) fn get(self) -> usize {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct PreserveControlDim(usize);

impl PreserveControlDim {
    pub(super) fn new(index: usize, cond_dim: usize) -> Result<Self> {
        if index >= cond_dim {
            return Err(Error::validation(format!(
                "--control-dim {index} is out of range for cond_dim {cond_dim} (valid 0..{cond_dim})"
            )));
        }
        Ok(Self(index))
    }

    pub(super) fn get(self) -> usize {
        self.0
    }
}

#[cfg(test)]
mod tests;
