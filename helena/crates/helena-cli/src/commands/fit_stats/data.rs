use std::path::Path;

use helena::{Continuous, Error, Latent, Result};
use helena_infer::read_latent;

use crate::commands::shared::latent_sidecars;

pub(super) struct FitStatsData {
    pub(super) latents: Vec<Latent<Continuous>>,
    pub(super) sidecar_count: usize,
}

pub(super) fn load_fit_stats_latents(dir: &Path) -> Result<FitStatsData> {
    let sidecars = latent_sidecars(dir)?;
    if sidecars.is_empty() {
        return Err(Error::validation(format!(
            "no .latent.json sidecars found in {}; run `encode-audio` first",
            dir.display()
        )));
    }

    let mut latents = Vec::with_capacity(sidecars.len());
    for path in &sidecars {
        latents.push(read_latent(path)?.downcast::<Continuous>()?);
    }

    Ok(FitStatsData {
        latents,
        sidecar_count: sidecars.len(),
    })
}
