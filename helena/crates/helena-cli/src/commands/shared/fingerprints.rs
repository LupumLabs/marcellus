use helena::{Error, Fingerprint, RecipeFingerprint, Result};
use serde::Serialize;

/// Parse a CLI recipe hash into the type that gates checkpoint reload.
pub(in crate::commands) fn parse_recipe_fingerprint(value: &str) -> Result<RecipeFingerprint> {
    serde_json::from_value(serde_json::Value::String(value.to_owned()))
        .map_err(|err| Error::validation(format!("invalid recipe hash {value:?}: {err}")))
}

/// Fingerprint a CLI-local recipe projection through the canonical provenance path.
pub(in crate::commands) fn recipe_fingerprint_of<T: Serialize>(
    value: &T,
) -> Result<RecipeFingerprint> {
    let fingerprint = Fingerprint::of(value)?;
    serde_json::from_value(serde_json::to_value(fingerprint)?)
        .map_err(|err| Error::validation(format!("recipe fingerprint round-trip failed: {err}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_canonical_recipe_fingerprint() {
        let value = "sha256:0000000000000000000000000000000000000000000000000000000000000000";

        let fingerprint = parse_recipe_fingerprint(value).unwrap();

        assert_eq!(fingerprint.to_string(), value);
    }

    #[test]
    fn rejects_malformed_recipe_fingerprint() {
        let err = parse_recipe_fingerprint("sha256:short").unwrap_err();

        assert!(matches!(err, Error::Validation(_)));
        assert!(err.to_string().contains("invalid recipe hash"));
    }

    #[test]
    fn projected_recipe_fingerprint_round_trips_through_the_cli_parser() {
        let recipe = serde_json::json!({
            "architecture": "harmonic-source-vae",
            "latent_dim": 8,
        });

        let fingerprint = recipe_fingerprint_of(&recipe).unwrap();
        let reparsed = parse_recipe_fingerprint(&fingerprint.to_string()).unwrap();

        assert_eq!(reparsed, fingerprint);
    }
}
