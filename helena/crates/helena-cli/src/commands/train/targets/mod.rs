use std::collections::HashSet;
use std::path::Path;

use helena::{Continuous, Error, Result};
use helena_infer::read_latent;
use helena_train::dataset::TargetWindow;

use crate::commands::shared::{latent_sidecars, sidecar_key_from_path};

pub(super) fn read_target_windows(dir: &Path) -> Result<Vec<TargetWindow>> {
    let sidecars = latent_sidecars(dir)?;
    if sidecars.is_empty() {
        return Err(Error::validation(format!(
            "no .latent.json sidecars found in {}; run `encode-audio` first",
            dir.display()
        )));
    }
    let mut targets = Vec::with_capacity(sidecars.len());
    let mut seen = HashSet::with_capacity(sidecars.len());
    for path in &sidecars {
        let key = sidecar_key_from_path(path)?;
        if !seen.insert((key.item_index, key.window_index)) {
            return Err(Error::validation(format!(
                "duplicate target window {key} in the latent directory"
            )));
        }
        let latent = read_latent(path)?.downcast::<Continuous>()?;
        targets.push(TargetWindow::new(key.item_index, key.window_index, latent));
    }
    Ok(targets)
}

pub(super) fn target_latent_dim(targets: &[TargetWindow]) -> Result<usize> {
    let mut latent_dim: Option<usize> = None;
    for target in targets {
        let seq = target.latent.repr();
        let (frames, width) = (seq.frames(), seq.dim());
        if frames == 0 || width == 0 {
            return Err(Error::validation(format!(
                "target {:06}_{:04} is empty (shape [{frames}, {width}]); nothing to train on",
                target.item_index, target.window_index
            )));
        }
        match latent_dim {
            None => latent_dim = Some(width),
            Some(expected) if expected != width => {
                return Err(Error::shape(vec![expected], vec![width]));
            }
            Some(_) => {}
        }
    }
    latent_dim.ok_or_else(|| Error::validation("no target latents to train on"))
}

#[cfg(test)]
mod tests;
