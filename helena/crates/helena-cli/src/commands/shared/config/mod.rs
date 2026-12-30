use std::fs;
use std::path::Path;

use helena::{Error, ExperimentSpec, RawExperimentConfig, Result};
use serde::de::DeserializeOwned;

/// Load and validate an experiment config into an [`ExperimentSpec`].
pub(in crate::commands) fn load_spec(path: &Path) -> Result<ExperimentSpec> {
    let text = fs::read_to_string(path)?;
    let raw = match path.extension().and_then(|e| e.to_str()) {
        Some("json") => RawExperimentConfig::from_json_str(&text)?,
        Some("toml") | None => RawExperimentConfig::from_toml_str(&text)?,
        Some(ext) => {
            return Err(Error::Unsupported(format!(
                "config extension {ext:?}; expected .toml or .json"
            )));
        }
    };
    raw.resolve()
}

pub(in crate::commands) fn parse_config_bytes<T: DeserializeOwned>(
    path: &Path,
    bytes: &[u8],
    label: &str,
) -> Result<T> {
    let text = std::str::from_utf8(bytes).map_err(|err| {
        Error::validation(format!(
            "{label} {} is not valid UTF-8: {err}",
            path.display()
        ))
    })?;
    match path.extension().and_then(|e| e.to_str()) {
        Some("json") => Ok(serde_json::from_str(text)?),
        Some("toml") | None => Ok(toml::from_str(text)?),
        Some(ext) => Err(Error::Unsupported(format!(
            "{label} extension {ext:?}; expected .toml or .json"
        ))),
    }
}

#[cfg(test)]
mod tests;
