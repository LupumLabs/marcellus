use helena::{Conditioning, Error, GlobalLatent, Result, SourceBatch, SourceEncoder, Tensor};

/// Passes each item's feature vector through as a row of `z_global`.
#[derive(Clone, Debug, Default)]
pub struct VectorEncoder;

impl SourceEncoder for VectorEncoder {
    fn encode(&self, batch: &SourceBatch) -> Result<Conditioning> {
        let conditioning = Conditioning::new().with_metadata(batch.metadata().clone());
        if batch.is_empty() {
            // An empty batch has no width to give `z_global` a `[items, dim]`
            // shape, so it produces empty conditioning (metadata only).
            return Ok(conditioning);
        }

        let dim = batch.items()[0].len();
        let mut data = Vec::with_capacity(batch.len() * dim);
        for (i, item) in batch.items().iter().enumerate() {
            if item.shape().len() != 1 {
                return Err(Error::validation(format!(
                    "VectorEncoder expects 1-D items, item {i} has shape {:?}",
                    item.shape()
                )));
            }
            if item.len() != dim {
                return Err(Error::validation(format!(
                    "VectorEncoder expects uniform dim {dim}, item {i} has {}",
                    item.len()
                )));
            }
            data.extend_from_slice(item.data());
        }
        let global = GlobalLatent::new(Tensor::new([batch.len(), dim], data)?)?;
        Ok(conditioning.with_global(global))
    }
}

/// Standardizes the first feature of each item into scalar `z_global`.
///
/// The standardization statistics are private and validated at construction:
/// [`new`](Self::new) proves `std` is finite and non-zero, so the per-encode
/// re-check the old public-field struct performed is gone — a `ScalarEncoder`
/// value is proof its divisor is safe.
#[derive(Clone, Copy, Debug)]
pub struct ScalarEncoder {
    mean: f32,
    std: f32,
}

impl ScalarEncoder {
    /// Build a standardizer. Returns [`Error::Validation`] unless `mean` is
    /// finite and `std` is finite and non-zero.
    pub fn new(mean: f32, std: f32) -> Result<Self> {
        if !mean.is_finite() {
            return Err(Error::validation(format!(
                "ScalarEncoder mean must be finite, got {mean}"
            )));
        }
        if !std.is_finite() || std == 0.0 {
            return Err(Error::validation(format!(
                "ScalarEncoder std must be finite and non-zero, got {std}"
            )));
        }
        Ok(Self { mean, std })
    }

    /// The subtracted mean.
    pub fn mean(&self) -> f32 {
        self.mean
    }

    /// The dividing standard deviation (finite, non-zero).
    pub fn std(&self) -> f32 {
        self.std
    }
}

impl Default for ScalarEncoder {
    /// The identity standardizer (`mean = 0`, `std = 1`).
    fn default() -> Self {
        Self {
            mean: 0.0,
            std: 1.0,
        }
    }
}

impl SourceEncoder for ScalarEncoder {
    fn encode(&self, batch: &SourceBatch) -> Result<Conditioning> {
        let conditioning = Conditioning::new().with_metadata(batch.metadata().clone());
        // Unlike the width-dependent encoders, a scalar's output width is a
        // fixed `1`, so an empty batch has a well-defined `[0, 1]` `z_global`
        // and is not special-cased.
        let mut data = Vec::with_capacity(batch.len());
        for (i, item) in batch.items().iter().enumerate() {
            let &x = item
                .data()
                .first()
                .ok_or_else(|| Error::validation(format!("item {i} has no features")))?;
            data.push((x - self.mean) / self.std);
        }
        let n = data.len();
        let global = GlobalLatent::new(Tensor::new([n, 1], data)?)?;
        Ok(conditioning.with_global(global))
    }
}
