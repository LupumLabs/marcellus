use std::collections::BTreeSet;

use helena::{Error, Result};

const SYNTH_OPTIONAL_KEYS: &[&str] = &["excitation"];

pub(super) fn reject_unknown_keys(
    vae: &serde_json::Value,
    reference_vae: &serde_json::Value,
    encoder_stage: &serde_json::Value,
    decoder_stage: &serde_json::Value,
) -> Result<()> {
    check_known_keys("vae", vae, reference_vae, &[])?;
    for section in ["encoder", "decoder", "synth"] {
        if let (Some(actual), Some(allowed)) = (vae.get(section), reference_vae.get(section)) {
            let extra = if section == "synth" {
                SYNTH_OPTIONAL_KEYS
            } else {
                &[]
            };
            check_known_keys(&format!("vae.{section}"), actual, allowed, extra)?;
        }
    }
    for (section, allowed) in [("encoder", encoder_stage), ("decoder", decoder_stage)] {
        if let Some(stages) = vae
            .get(section)
            .and_then(|s| s.get("stages"))
            .and_then(|s| s.as_array())
        {
            for (index, stage) in stages.iter().enumerate() {
                check_known_keys(
                    &format!("vae.{section}.stages[{index}]"),
                    stage,
                    allowed,
                    &[],
                )?;
            }
        }
    }
    Ok(())
}

fn check_known_keys(
    context: &str,
    actual: &serde_json::Value,
    allowed: &serde_json::Value,
    extra: &[&str],
) -> Result<()> {
    let (Some(actual), Some(allowed)) = (actual.as_object(), allowed.as_object()) else {
        return Ok(());
    };
    let mut allowed: BTreeSet<&str> = allowed.keys().map(String::as_str).collect();
    allowed.extend(extra.iter().copied());
    for key in actual.keys() {
        if !allowed.contains(key.as_str()) {
            return Err(Error::validation(format!(
                "unknown field `{key}` in {context}; recognized fields: {}",
                allowed.iter().copied().collect::<Vec<_>>().join(", ")
            )));
        }
    }
    Ok(())
}
