use helena::{Conditioning, Tensor};
use serde::{Deserialize, Serialize};

use super::continuous::{LatentAccumulator, LatentStats};

/// Per-slot statistics of encoder conditioning latents.
///
/// One field per PRD §10.1 slot, read through the typed [`Conditioning`] slot
/// accessors rather than public fields. The `z_temporal` mask is a per-step
/// `Vec<bool>` on the core type (its length tied to the sequence at construction),
/// so it is summarized as a validity mask (`1.0`/`0.0`) when present.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct ConditioningStats {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub z_global: Option<LatentStats>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub z_temporal: Option<LatentStats>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub z_acoustic: Option<LatentStats>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub z_event: Option<LatentStats>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub z_noise: Option<LatentStats>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mask: Option<LatentStats>,
}

/// Summarize the temporal mask (per-step bools) as a validity indicator.
fn mask_stats(mask: &[bool]) -> LatentStats {
    let values: Vec<f32> = mask.iter().map(|&v| if v { 1.0 } else { 0.0 }).collect();
    LatentStats::of_values(&values)
}

impl From<&Conditioning> for ConditioningStats {
    fn from(c: &Conditioning) -> Self {
        let raw = |t: Option<&Tensor>| t.map(LatentStats::of_tensor);
        Self {
            z_global: c.global().map(|g| LatentStats::of_tensor(g.tensor())),
            z_temporal: c.temporal().map(|t| LatentStats::of_tensor(t.features())),
            z_acoustic: raw(c.acoustic()),
            z_event: raw(c.event()),
            z_noise: raw(c.noise()),
            mask: c
                .temporal()
                .and_then(|t| t.mask())
                .map(|m| mask_stats(m.steps())),
        }
    }
}

#[derive(Debug, Default)]
struct ConditioningAccumulator {
    z_global: Option<LatentAccumulator>,
    z_temporal: Option<LatentAccumulator>,
    z_acoustic: Option<LatentAccumulator>,
    z_event: Option<LatentAccumulator>,
    z_noise: Option<LatentAccumulator>,
    mask: Option<LatentAccumulator>,
}

impl ConditioningAccumulator {
    fn push(&mut self, c: &Conditioning) {
        if let Some(g) = c.global() {
            self.z_global
                .get_or_insert_with(LatentAccumulator::default)
                .push_values(g.tensor().data());
        }
        if let Some(t) = c.temporal() {
            self.z_temporal
                .get_or_insert_with(LatentAccumulator::default)
                .push_values(t.features().data());
            if let Some(m) = t.mask() {
                let acc = self.mask.get_or_insert_with(LatentAccumulator::default);
                for &valid in m.steps() {
                    acc.push_values(&[if valid { 1.0 } else { 0.0 }]);
                }
            }
        }
        push_raw(&mut self.z_acoustic, c.acoustic());
        push_raw(&mut self.z_event, c.event());
        push_raw(&mut self.z_noise, c.noise());
    }

    fn finish(self) -> ConditioningStats {
        let stat = |acc: Option<LatentAccumulator>| acc.map(|a| a.finish());
        ConditioningStats {
            z_global: stat(self.z_global),
            z_temporal: stat(self.z_temporal),
            z_acoustic: stat(self.z_acoustic),
            z_event: stat(self.z_event),
            z_noise: stat(self.z_noise),
            mask: stat(self.mask),
        }
    }
}

fn push_raw(acc: &mut Option<LatentAccumulator>, field: Option<&Tensor>) {
    if let Some(tensor) = field {
        acc.get_or_insert_with(LatentAccumulator::default)
            .push_values(tensor.data());
    }
}

impl ConditioningStats {
    /// Pool per-slot statistics across a dataset.
    pub fn pooled<'a>(sets: impl IntoIterator<Item = &'a Conditioning>) -> Self {
        let mut acc = ConditioningAccumulator::default();
        for set in sets {
            acc.push(set);
        }
        acc.finish()
    }
}
