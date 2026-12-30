use std::path::{Path, PathBuf};

pub(in crate::commands) fn path_string(path: &Path) -> String {
    path.display().to_string()
}

pub(in crate::commands) fn resolve_config_relative(config_path: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() {
        return path.to_path_buf();
    }
    config_path.parent().unwrap_or(Path::new(".")).join(path)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relative_paths_resolve_from_config_directory() {
        let resolved = resolve_config_relative(
            Path::new("experiments/harmonic/config.toml"),
            Path::new("data/manifest.toml"),
        );

        assert_eq!(
            resolved,
            Path::new("experiments/harmonic/data/manifest.toml")
        );
    }

    #[test]
    fn config_without_parent_resolves_from_current_directory() {
        let resolved =
            resolve_config_relative(Path::new("config.toml"), Path::new("manifest.toml"));

        assert_eq!(resolved, Path::new("manifest.toml"));
    }

    #[test]
    fn absolute_paths_pass_through_unchanged() {
        let dir = tempfile::tempdir().unwrap();
        let absolute = dir.path().join("manifest.toml");

        let resolved = resolve_config_relative(Path::new("config.toml"), &absolute);

        assert_eq!(resolved, absolute);
    }
}
