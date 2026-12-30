const VAE_REQUIRED: &[&str] = &["encoder", "decoder", "synth"];
const ENCODER_REQUIRED: &[&str] = &["latent_dim", "stages"];
const DECODER_REQUIRED: &[&str] = &["latent_dim", "stages", "bands"];
const SYNTH_REQUIRED: &[&str] = &["sample_rate"];
const STAGE_REQUIRED: &[&str] = &["out_channels", "ratio"];

pub(super) fn fill_defaults(
    vae: &mut serde_json::Value,
    reference_vae: &serde_json::Value,
    encoder_stage: &serde_json::Value,
    decoder_stage: &serde_json::Value,
) {
    fill_object_defaults(vae, reference_vae, VAE_REQUIRED);
    for (section, required) in [
        ("encoder", ENCODER_REQUIRED),
        ("decoder", DECODER_REQUIRED),
        ("synth", SYNTH_REQUIRED),
    ] {
        let Some(reference) = reference_vae.get(section) else {
            continue;
        };
        let entry = vae
            .as_object_mut()
            .and_then(|obj| obj.get_mut(section))
            .filter(|v| v.is_object());
        if let Some(entry) = entry {
            fill_object_defaults(entry, reference, required);
        }
    }
    for (section, reference) in [("encoder", encoder_stage), ("decoder", decoder_stage)] {
        if let Some(stages) = vae
            .get_mut(section)
            .and_then(|s| s.get_mut("stages"))
            .and_then(|s| s.as_array_mut())
        {
            for stage in stages.iter_mut().filter(|s| s.is_object()) {
                fill_object_defaults(stage, reference, STAGE_REQUIRED);
            }
        }
    }
    normalize_synth_excitation(vae);
}

/// Normalize flat user-config `vae.synth.excitation` into `NoiseBandSynthConfig`'s
/// canonical wire representation: `"shared"` strips the key (matching legacy 8-field
/// serialization), `"independent_per_band"` wraps the 8-field object in the tagged
/// `{ excitation, synth }` wire form, and any invalid value is left untouched so typed
/// deserialization fails closed.
fn normalize_synth_excitation(vae: &mut serde_json::Value) {
    let Some(synth_slot) = vae.as_object_mut().and_then(|obj| obj.get_mut("synth")) else {
        return;
    };
    let Some(synth_obj) = synth_slot.as_object_mut() else {
        return;
    };
    match synth_obj
        .get("excitation")
        .and_then(serde_json::Value::as_str)
    {
        Some("shared") => {
            synth_obj.remove("excitation");
        }
        Some("independent_per_band") => {
            synth_obj.remove("excitation");
            let params = synth_slot.take();
            *synth_slot = serde_json::json!({
                "excitation": "independent_per_band",
                "synth": params,
            });
        }
        _ => {}
    }
}

fn fill_object_defaults(
    target: &mut serde_json::Value,
    reference: &serde_json::Value,
    required: &[&str],
) {
    let (Some(target), Some(reference)) = (target.as_object_mut(), reference.as_object()) else {
        return;
    };
    for (key, value) in reference {
        if required.contains(&key.as_str()) || target.contains_key(key) {
            continue;
        }
        target.insert(key.clone(), value.clone());
    }
}
