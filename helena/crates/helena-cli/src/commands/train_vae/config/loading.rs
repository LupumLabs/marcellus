use std::fs;
use std::path::Path;

use helena::{Error, Result};

use super::VaeRunConfig;
use super::model_defaults::VaeConfigModel;

/// Load the VAE run config and fail closed on unknown VAE keys.
///
/// Burn's generated `Config` serde path neither fills constructor defaults nor rejects
/// unknown fields, so the VAE subtree is normalized before typed deserialization.
pub(in crate::commands::train_vae) fn load_vae_run_config(path: &Path) -> Result<VaeRunConfig> {
    let bytes = fs::read(path)?;
    load_vae_run_config_bytes(path, &bytes)
}

pub(in crate::commands) fn load_vae_run_config_bytes(
    path: &Path,
    bytes: &[u8],
) -> Result<VaeRunConfig> {
    let text = std::str::from_utf8(bytes).map_err(|error| {
        Error::validation(format!(
            "invalid UTF-8 in VAE config {}: {error}",
            path.display()
        ))
    })?;
    let mut raw = raw_config_from_text(path, text)?;
    if let Some(vae) = raw.get_mut("vae").filter(|v| v.is_object()) {
        let model = VaeConfigModel::reference()?;
        model.reject_unknown_keys(vae)?;
        model.fill_defaults(vae);
    }
    serde_json::from_value(raw)
        .map_err(|err| Error::validation(format!("invalid VAE config {}: {err}", path.display())))
}

fn raw_config_from_text(path: &Path, text: &str) -> Result<serde_json::Value> {
    match path.extension().and_then(|e| e.to_str()) {
        Some("json") => Ok(serde_json::from_str::<StrictJsonValue>(text)?.0),
        Some("toml") | None => {
            let toml_value: toml::Value = toml::from_str(text)?;
            Ok(serde_json::to_value(toml_value)?)
        }
        Some(ext) => Err(Error::Unsupported(format!(
            "VAE config extension {ext:?}; expected .toml or .json"
        ))),
    }
}

/// Deserialize JSON into `serde_json::Value` while failing closed on duplicate object
/// keys so flat config normalization cannot silently collapse conflicting declarations.
struct StrictJsonValue(serde_json::Value);

impl<'de> serde::Deserialize<'de> for StrictJsonValue {
    fn deserialize<D>(deserializer: D) -> std::result::Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct StrictVisitor;

        impl<'de> serde::de::Visitor<'de> for StrictVisitor {
            type Value = serde_json::Value;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a JSON value without duplicate object keys")
            }

            fn visit_bool<E>(self, v: bool) -> std::result::Result<Self::Value, E> {
                Ok(serde_json::Value::Bool(v))
            }

            fn visit_i64<E>(self, v: i64) -> std::result::Result<Self::Value, E> {
                Ok(serde_json::Value::Number(v.into()))
            }

            fn visit_u64<E>(self, v: u64) -> std::result::Result<Self::Value, E> {
                Ok(serde_json::Value::Number(v.into()))
            }

            fn visit_f64<E: serde::de::Error>(self, v: f64) -> std::result::Result<Self::Value, E> {
                serde_json::Number::from_f64(v)
                    .map(serde_json::Value::Number)
                    .ok_or_else(|| E::custom("non-finite JSON number"))
            }

            fn visit_str<E>(self, v: &str) -> std::result::Result<Self::Value, E> {
                Ok(serde_json::Value::String(v.to_owned()))
            }

            fn visit_string<E>(self, v: String) -> std::result::Result<Self::Value, E> {
                Ok(serde_json::Value::String(v))
            }

            fn visit_none<E>(self) -> std::result::Result<Self::Value, E> {
                Ok(serde_json::Value::Null)
            }

            fn visit_unit<E>(self) -> std::result::Result<Self::Value, E> {
                Ok(serde_json::Value::Null)
            }

            fn visit_seq<A: serde::de::SeqAccess<'de>>(
                self,
                mut seq: A,
            ) -> std::result::Result<Self::Value, A::Error> {
                let mut vec = Vec::new();
                while let Some(elem) = seq.next_element::<StrictJsonValue>()? {
                    vec.push(elem.0);
                }
                Ok(serde_json::Value::Array(vec))
            }

            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut map: A,
            ) -> std::result::Result<Self::Value, A::Error> {
                use serde::de::Error as _;

                let mut obj = serde_json::Map::new();
                while let Some(key) = map.next_key::<String>()? {
                    let val = map.next_value::<StrictJsonValue>()?.0;
                    if obj.insert(key, val).is_some() {
                        return Err(A::Error::custom("duplicate JSON object key"));
                    }
                }
                Ok(serde_json::Value::Object(obj))
            }
        }

        deserializer
            .deserialize_any(StrictVisitor)
            .map(StrictJsonValue)
    }
}
