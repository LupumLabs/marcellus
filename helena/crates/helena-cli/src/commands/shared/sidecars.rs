use std::fs;
use std::path::{Path, PathBuf};

use helena::{Error, Result};
use helena_data::cache::SidecarKey;

/// Collect `.latent.json` sidecars in deterministic filesystem-independent order.
pub(in crate::commands) fn latent_sidecars(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut sidecars = Vec::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let is_sidecar = path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.ends_with(".latent.json"));
        if is_sidecar && entry.file_type()?.is_file() {
            sidecars.push(path);
        }
    }
    sidecars.sort();
    Ok(sidecars)
}

pub(in crate::commands) fn sidecar_filename(key: SidecarKey) -> String {
    format!("{key}.latent.json")
}

pub(in crate::commands) fn sidecar_key_from_path(path: &Path) -> Result<SidecarKey> {
    let stem = path
        .file_name()
        .and_then(|n| n.to_str())
        .and_then(|n| n.strip_suffix(".latent.json"))
        .ok_or_else(|| Error::validation(format!("not a latent sidecar: {}", path.display())))?;
    stem.parse()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sidecar_key_round_trips_through_the_filename() {
        let key = SidecarKey::new(3, 7);
        let name = sidecar_filename(key);
        assert_eq!(name, "item3_win7.latent.json");
        let path = PathBuf::from(name);
        assert_eq!(sidecar_key_from_path(&path).unwrap(), key);
    }
}
