use std::num::NonZeroUsize;

use helena::{Conditioning, Error, GlobalLatent, Result, SourceBatch, SourceEncoder, Tensor};

/// One-hot encodes a per-item class index into clip-level `z_global`.
#[derive(Clone, Copy, Debug)]
pub struct CategoricalEncoder {
    /// Fixed category cardinality.
    num_classes: NonZeroUsize,
}

impl CategoricalEncoder {
    /// An encoder over `num_classes` distinct values.
    ///
    /// `num_classes` is [`NonZeroUsize`], so a zero-width one-hot output is
    /// unrepresentable.
    pub fn new(num_classes: NonZeroUsize) -> Self {
        Self { num_classes }
    }

    /// The fixed category cardinality (the one-hot width).
    pub fn num_classes(&self) -> NonZeroUsize {
        self.num_classes
    }
}

impl SourceEncoder for CategoricalEncoder {
    fn encode(&self, batch: &SourceBatch) -> Result<Conditioning> {
        let conditioning = Conditioning::new().with_metadata(batch.metadata().clone());
        if batch.is_empty() {
            return Ok(conditioning);
        }

        let num_classes = self.num_classes.get();
        let mut data = vec![0.0f32; batch.len() * num_classes];
        for (i, item) in batch.items().iter().enumerate() {
            let &x = item
                .data()
                .first()
                .ok_or_else(|| Error::validation(format!("item {i} has no class index")))?;
            if !x.is_finite() || x < 0.0 || x.fract() != 0.0 {
                return Err(Error::validation(format!(
                    "CategoricalEncoder expects a non-negative whole class index, item {i} has {x}"
                )));
            }
            let class = x as usize;
            if class >= num_classes {
                return Err(Error::validation(format!(
                    "class index {class} out of range for {num_classes} classes (item {i})"
                )));
            }
            data[i * num_classes + class] = 1.0;
        }
        let global = GlobalLatent::new(Tensor::new([batch.len(), num_classes], data)?)?;
        Ok(conditioning.with_global(global))
    }
}
