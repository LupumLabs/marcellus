use helena::{Conditioning, Error, Result, SourceBatch, SourceEncoder, TemporalLatent, Tensor};

/// Emits one item's fixed-shape `[steps, channels]` sequence as `z_temporal`.
///
/// The old encoder stacked a whole uniform batch into a rank-3
/// `[batch, steps, channels]` `z_temporal`. The refounded [`TemporalLatent`]
/// slot is deliberately rank-2 `[steps, channels]` — a single clip's
/// time-varying conditioning (PRD §10.1), with its mask length tied to `steps`
/// — so the batched rank-3 stack is **unrepresentable**. This encoder therefore
/// carries a single sequence per call: exactly one item, kept at its `[steps,
/// channels]` shape. Batching temporal conditioning across items is the
/// separate temporal-pairing boundary (`ENCODE-4`), not a shape this slot can
/// hold.
#[derive(Clone, Copy, Debug, Default)]
pub struct TemporalEncoder;

impl SourceEncoder for TemporalEncoder {
    fn encode(&self, batch: &SourceBatch) -> Result<Conditioning> {
        let conditioning = Conditioning::new().with_metadata(batch.metadata().clone());
        if batch.is_empty() {
            return Ok(conditioning);
        }
        if batch.len() != 1 {
            return Err(Error::validation(format!(
                "TemporalEncoder emits one [steps, channels] z_temporal sequence, \
                 but the batch has {} items; batching temporal conditioning across \
                 items is unrepresentable in the rank-2 z_temporal slot",
                batch.len()
            )));
        }
        let item = &batch.items()[0];
        let &[steps, channels] = item.shape() else {
            return Err(Error::validation(format!(
                "TemporalEncoder expects a 2-D [steps, channels] item, got shape {:?}",
                item.shape()
            )));
        };
        // Rebuild through the raw carrier so the slot proves its own invariants
        // (rank-2, channels >= 1, finite).
        let features = Tensor::new([steps, channels], item.data().to_vec())?;
        let temporal = TemporalLatent::new(features)?;
        Ok(conditioning.with_temporal(temporal))
    }
}
