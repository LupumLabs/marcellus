//! Resolve `conditional_generator.type` to a first-party training architecture.
//!
//! This is the generator arm of the `PLAT-3` config-driven component selection,
//! completing the trio alongside the `helena-data` builtin encoder and codec
//! resolvers. It deliberately differs from those two: an encoder or codec resolves
//! to a *frozen, ready* component, but a generator is a *trained* artifact, so this
//! resolver yields a backend-free **trainer recipe** (the [`MlpTrainerConfig`] /
//! [`DiffusionTrainerConfig`] / [`UNetDenoiserConfig`] a [`crate::TrainStep`] is
//! built from), not a ready generator. The objective and backbone are one decision
//! (target-arch: a better token mixer cannot fix the wrong objective), so each
//! `kind` pins both.
//!
//! Resolution is a *parse*, mirroring the core `RawExperimentConfig`→`ExperimentSpec`
//! parse/validate split: architecture hyperparameters are read from the flattened
//! `extra` map onto the typed `#[derive(burn::config::Config)]` structs, which
//! type-check fields and supply documented defaults. Semantic checks that need more
//! than the config (the fitted normalization width, a schedule-aware `time_dim`)
//! stay at trainer construction, where [`DiffusionTrainerConfig`] already enforces
//! them.
//!
//! An `extra` key that no resolved config base exposes is a typo or a setting
//! for a different `kind`; it is rejected at the trust boundary
//! ([`helena::config::reject_unknown_extra`]) rather than silently falling back to a
//! default, matching the encoder and codec resolvers. The recognized set is the
//! union of the serialized field names of the bases this `kind` builds, which is
//! exactly the key set `overlay` can apply.

use serde::Serialize;
use serde::de::DeserializeOwned;
use serde_json::Value;

use helena::config::{GeneratorSpec, TrainingSpec, reject_unknown_extra};
use helena::{Error, Metadata, Result};
use helena_model::UNetDenoiserConfig;

use crate::{DiffusionTrainerConfig, MlpTrainerConfig};

/// Hidden width of the default MLP when the config omits `hidden_dim`.
const DEFAULT_HIDDEN_DIM: usize = 256;
/// Noise-level embedding width when the config omits `time_dim`.
const DEFAULT_TIME_DIM: usize = 128;

/// Config-field names resolved upstream (codec/encoder widths, training knobs),
/// not settable under `conditional_generator.extra`.
///
/// They name real fields of the trainer/backbone configs, but the resolver fixes
/// them last (the `overrides` in [`from_config`](BuiltinGenerator::from_config)),
/// so a value placed here would be silently overwritten. They are rejected rather
/// than left recognized-but-ignored, so every accepted `extra` key takes effect.
/// `time_dim` is *not* reserved: it is read from `extra` and honored.
const RESERVED_EXTRA: &[&str] = &["latent_dim", "cond_dim", "learning_rate", "seed"];

/// The first-party training architectures selectable by
/// `conditional_generator.type`.
///
/// A closed enum for first-party generators, mirroring [`helena_data::BuiltinCodec`]:
/// an unknown `kind` is a typed [`Error::Unsupported`] and a new built-in is a
/// compiler-checked variant. Unlike that resolver the variants carry *trainer
/// recipes* rather than ready components (see the module docs); the
/// [`crate::TrainStep`] trait stays the open seam for user-authored objectives.
#[derive(Clone, Debug)]
pub enum BuiltinGenerator {
    /// `"mlp"`: the sanctioned L2 baseline (`GEN-2`/`GEN-3`), the PRD §16.4
    /// reconstruction/regression floor. Trained by [`MlpTrainer`](crate::MlpTrainer).
    Mlp(MlpTrainerConfig),
    /// `"diffusion"`: standardized latent diffusion (v-prediction + CFG) on the
    /// conv-dominant 1D U-Net (`GEN-7`), the recommended continuous-path default.
    /// The trainer is built `from_denoiser` over a [`UNetDenoiser`](helena_model::UNetDenoiser),
    /// so [`DiffusionTrainerConfig::hidden_dim`] (its default-MLP width) is inert
    /// here; the backbone width comes from [`UNetDenoiserConfig`].
    Diffusion {
        /// Objective-level knobs (learning rate, condition dropout, seed, dims).
        trainer: DiffusionTrainerConfig,
        /// The conv-dominant U-Net backbone.
        backbone: UNetDenoiserConfig,
    },
    /// `"diffusion_mlp"`: the same diffusion objective on the minimal MLP
    /// denoiser. The objective-bakeoff arm that shares `"mlp"`'s backbone, so a
    /// comparison isolates the objective. Trained by
    /// [`DiffusionTrainerConfig::init`] (which builds the default MLP denoiser).
    DiffusionMlp(DiffusionTrainerConfig),
}

impl BuiltinGenerator {
    const KINDS: &'static [&'static str] = &["mlp", "diffusion", "diffusion_mlp"];

    /// Resolve the training architecture from config.
    ///
    /// `latent_dim` is the codec's continuous target-frame width and `cond_dim`
    /// the encoder's `z_global` width (`data_encoder.latent_dim`); `learning_rate`
    /// and `seed` come from the [`TrainingSpec`]. These are resolved upstream and
    /// fixed last, so they are reserved: setting them under
    /// `conditional_generator.extra` is rejected rather than silently overwritten.
    /// Every other architecture hyperparameter is read from the generator's `extra`.
    pub fn from_config(
        config: &GeneratorSpec,
        latent_dim: usize,
        cond_dim: usize,
        training: &TrainingSpec,
    ) -> Result<Self> {
        let extra = config.extra();
        let kind = config.kind();
        let lr = json(training.learning_rate());
        let seed = json(training.seed());
        let dims = [
            ("latent_dim", json(latent_dim)),
            ("cond_dim", json(cond_dim)),
        ];

        match kind {
            "mlp" => {
                let hidden_dim = optional_usize(extra, "hidden_dim")?.unwrap_or(DEFAULT_HIDDEN_DIM);
                let base = MlpTrainerConfig::new(cond_dim, hidden_dim, latent_dim);
                reject_extra(kind, extra, &field_names(&base), &[])?;
                let trainer = overlay(
                    kind,
                    base,
                    extra,
                    &[dims[0].clone(), dims[1].clone(), ("learning_rate", lr)],
                )?;
                Ok(Self::Mlp(trainer))
            }
            "diffusion" => {
                // The backbone fixes the resolved `time_dim`; the trainer then
                // inherits it so the two never disagree.
                let time_dim = optional_usize(extra, "time_dim")?.unwrap_or(DEFAULT_TIME_DIM);
                // `hidden_dim` shapes only the default MLP denoiser; this path
                // builds the U-Net backbone and trains it via `from_denoiser`, so
                // the trainer's `hidden_dim` is inert and never read from `extra`.
                let backbone_base = UNetDenoiserConfig::new(latent_dim, cond_dim, time_dim);
                // One `extra` map feeds both overlays, so a key is recognized if
                // either the backbone or the trainer exposes it.
                let mut recognized = field_names(&backbone_base);
                recognized.extend(field_names(&DiffusionTrainerConfig::new(
                    latent_dim,
                    cond_dim,
                    time_dim,
                    DEFAULT_HIDDEN_DIM,
                )));
                reject_extra(kind, extra, &recognized, &["hidden_dim"])?;

                let backbone: UNetDenoiserConfig = overlay(kind, backbone_base, extra, &dims)?;
                // Fail closed here: the backbone's construction invariants are
                // otherwise enforced by `UNetDenoiser::init` with a panic.
                backbone.validate()?;
                let trainer = overlay(
                    kind,
                    DiffusionTrainerConfig::new(
                        latent_dim,
                        cond_dim,
                        backbone.time_dim,
                        DEFAULT_HIDDEN_DIM,
                    ),
                    extra,
                    &[
                        dims[0].clone(),
                        dims[1].clone(),
                        ("time_dim", json(backbone.time_dim)),
                        ("learning_rate", lr),
                        ("seed", seed),
                    ],
                )?;
                Ok(Self::Diffusion { trainer, backbone })
            }
            "diffusion_mlp" => {
                let time_dim = optional_usize(extra, "time_dim")?.unwrap_or(DEFAULT_TIME_DIM);
                let hidden_dim = optional_usize(extra, "hidden_dim")?.unwrap_or(DEFAULT_HIDDEN_DIM);
                let base = DiffusionTrainerConfig::new(latent_dim, cond_dim, time_dim, hidden_dim);
                reject_extra(kind, extra, &field_names(&base), &[])?;
                let trainer = overlay(
                    kind,
                    base,
                    extra,
                    &[
                        dims[0].clone(),
                        dims[1].clone(),
                        ("learning_rate", lr),
                        ("seed", seed),
                    ],
                )?;
                Ok(Self::DiffusionMlp(trainer))
            }
            other => Err(Error::Unsupported(format!(
                "conditional_generator.type {other:?} (known: {:?})",
                Self::KINDS
            ))),
        }
    }

    /// The canonical config `kind` string for this architecture.
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Mlp(_) => "mlp",
            Self::Diffusion { .. } => "diffusion",
            Self::DiffusionMlp(_) => "diffusion_mlp",
        }
    }
}

/// Serialize a scalar into a JSON value for injection.
fn json<T: Serialize>(value: T) -> Value {
    serde_json::to_value(value).expect("scalar config values always serialize")
}

/// The serialized field names of config `base`.
///
/// A `#[derive(Config)]` struct serializes to a complete object (every field,
/// since `::new` fills defaults), so these are exactly the `extra` keys
/// `overlay` can apply and therefore the recognized settings for this `kind`.
fn field_names<T: Serialize>(base: &T) -> Vec<String> {
    match serde_json::to_value(base) {
        Ok(Value::Object(map)) => map.into_iter().map(|(key, _)| key).collect(),
        _ => Vec::new(),
    }
}

/// Reject any `extra` key that does not take effect: keys outside `recognized`
/// (the union of the resolved bases' field names), the [`RESERVED_EXTRA`] keys
/// the resolver fixes from upstream, and any `inert` keys a field exposes but
/// this `kind` does not consume (e.g. the default-MLP `hidden_dim` on the U-Net
/// path). Filtering them out of the recognized set means a misplaced or ignored
/// key under `conditional_generator.extra` fails closed instead of being silently
/// dropped. The shared [`reject_unknown_extra`](helena::config::reject_unknown_extra) keeps the message and the
/// `conditional_generator` framing identical to the encoder and codec resolvers.
fn reject_extra(kind: &str, extra: &Metadata, recognized: &[String], inert: &[&str]) -> Result<()> {
    let recognized: Vec<&str> = recognized
        .iter()
        .map(String::as_str)
        .filter(|key| !RESERVED_EXTRA.contains(key) && !inert.contains(key))
        .collect();
    reject_unknown_extra("conditional_generator", kind, extra, &recognized)
}

/// Read an optional unsigned-integer hyperparameter from `extra`.
fn optional_usize(extra: &Metadata, key: &str) -> Result<Option<usize>> {
    let Some(value) = extra.get(key) else {
        return Ok(None);
    };
    value
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .map(Some)
        .ok_or_else(|| {
            Error::validation(format!(
                "conditional_generator.{key} must be a non-negative integer"
            ))
        })
}

/// Apply `extra` and `overrides` onto a fully-defaulted config `base`.
///
/// `base` is constructed via the config's `::new`, so every `#[config(default)]`
/// field already holds its default. Serializing it yields a *complete* object
/// (Burn's `Config` deserialize has no per-field serde default, so a partial map
/// would be rejected); user-supplied `extra` keys that name a real field then
/// overlay their defaults, and `overrides` (resolved dims, training knobs) win
/// last. Keys not naming a field of `base` are ignored here, so one map can feed
/// both the trainer and the backbone overlays; a key naming *neither* base is a
/// typo and was already rejected upstream by `reject_extra`.
fn overlay<T: Serialize + DeserializeOwned>(
    kind: &str,
    base: T,
    extra: &Metadata,
    overrides: &[(&str, Value)],
) -> Result<T> {
    let Ok(Value::Object(mut map)) = serde_json::to_value(&base) else {
        unreachable!("a Config struct always serializes to a JSON object");
    };
    for (key, value) in extra {
        if map.contains_key(key) {
            map.insert(key.clone(), value.clone());
        }
    }
    for (key, value) in overrides {
        map.insert((*key).to_string(), value.clone());
    }
    serde_json::from_value(Value::Object(map))
        .map_err(|e| Error::validation(format!("conditional_generator.type {kind:?}: {e}")))
}

#[cfg(test)]
mod tests;
