use helena::{Conditioning, Continuous, Error, GlobalLatent, Latent, Result, Tensor};

use crate::TrainBatch;

/// A windowed target latent tagged with the manifest item it was segmented from.
///
/// `item_index` is the manifest-order index `encode-audio` writes into the
/// `{item:06}_{window:04}.latent.json` sidecar name; it selects the conditioning
/// row in [`assemble_batches`]. `window_index` is carried for stable ordering and
/// diagnostics only. The latent is a [`Latent<Continuous>`]: continuous *by type*,
/// so the token-target case the old `AudioLatent` enum admitted (and the trainer
/// then rejected) is unrepresentable here. The sidecar's kind is checked once, at
/// the sidecar-load boundary, before it becomes a `TargetWindow`.
#[derive(Clone, Debug)]
pub struct TargetWindow {
    pub item_index: usize,
    pub window_index: usize,
    pub latent: Latent<Continuous>,
}

impl TargetWindow {
    /// A target window segmented from manifest item `item_index`.
    pub fn new(item_index: usize, window_index: usize, latent: Latent<Continuous>) -> Self {
        Self {
            item_index,
            window_index,
            latent,
        }
    }
}

/// Pair each windowed target with its source item's clip-level conditioning.
///
/// `conditioning` is the batched encoder output: one `z_global` row per manifest
/// item, in manifest order (the order `encode-audio` indexes when it names
/// sidecars). Each [`TargetWindow::item_index`] selects its row, which becomes a
/// single-item [`Conditioning`] (a `[1, cond_dim]` `z_global`) of the shape the
/// diffusion and MLP trainers consume one item at a time.
///
/// `targets` order is preserved verbatim: the caller (the `train` command) sorts
/// sidecars for a deterministic loop order (REPRO), and re-sorting here would mask
/// that. This is a pure transform, so empty `targets` yields an empty batch list;
/// the [`Trainer`](crate::Trainer) rejects an empty dataset at run time.
///
/// Only the clip-level (`z_global`) path is paired here, the continuous-diffusion
/// default (target-arch: `z_global` -> FiLM). Any *other* populated slot is rejected
/// ([`Error::Unsupported`]) rather than silently erased when projecting to a
/// per-item [`Conditioning`]: `z_temporal` is consumable by the cross-attention
/// backbone (per-item slicing is a separate slice), and `z_acoustic` / `z_event` /
/// `z_noise` are consumed by no current backbone, so their presence signals an
/// expectation this pairing cannot meet. Dataset-level `metadata` is provenance, not
/// a per-item conditioning channel the trainers read, so it is not propagated. Value
/// finiteness is a [`GlobalLatent`] invariant, so it is not re-checked here.
pub fn assemble_batches(
    conditioning: &Conditioning,
    targets: impl IntoIterator<Item = TargetWindow>,
) -> Result<Vec<TrainBatch>> {
    let targets: Vec<TargetWindow> = targets.into_iter().collect();
    if targets.is_empty() {
        return Ok(Vec::new());
    }

    let unsupported = [
        ("z_temporal", conditioning.temporal().is_some()),
        ("z_acoustic", conditioning.acoustic().is_some()),
        ("z_event", conditioning.event().is_some()),
        ("z_noise", conditioning.noise().is_some()),
    ];
    if let Some((slot, _)) = unsupported.iter().find(|&&(_, present)| present) {
        return Err(Error::Unsupported(format!(
            "conditioning slot `{slot}` is populated but assemble pairs only clip-level z_global"
        )));
    }

    let z_global = conditioning
        .global()
        .ok_or_else(|| Error::validation("conditioning requires z_global to pair with targets"))?;
    let num_items = z_global.items();
    let cond_dim = z_global.dim();
    let rows = z_global.tensor().data();

    let mut batches = Vec::with_capacity(targets.len());
    for target in targets {
        if target.item_index >= num_items {
            return Err(Error::validation(format!(
                "target window references item {} but conditioning has {num_items} item(s)",
                target.item_index
            )));
        }
        let start = target.item_index * cond_dim;
        let row = rows[start..start + cond_dim].to_vec();
        let global = GlobalLatent::new(Tensor::new([1, cond_dim], row)?)?;
        batches.push(TrainBatch {
            conditioning: Conditioning::new().with_global(global),
            target: target.latent,
        });
    }
    Ok(batches)
}
