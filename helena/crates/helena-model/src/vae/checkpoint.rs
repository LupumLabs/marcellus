use std::io::Write as _;
use std::num::NonZeroU64;
use std::path::Path;
#[cfg(not(any(target_os = "macos", target_os = "android", target_os = "linux")))]
use std::path::PathBuf;

use burn::tensor::Device;
use helena::{Error, Fingerprint, RecipeFingerprint, Result, SchemaVersion, SidecarEnvelope};
#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
use helena_io::AnchoredDir;
use serde::{Deserialize, Serialize};

use crate::checkpoint::{CheckpointMeta, MAX_SIDECAR_BYTES, io_err};
use crate::weights::{WeightParseLimits, load_parsed_weights, parse_weights};

use super::{
    Vae, VaeConfig, VaeFreeBits, VaeLatentSpread, VaeLogvarClamp, VaeParams,
    deserialize_present_logvar_clamp,
};

/// Filename of the VAE metadata sidecar inside a checkpoint directory.
pub const VAE_META_FILE: &str = "vae-checkpoint.json";

/// Schema version stamped on VAE checkpoint sidecars. `2` under the refoundation;
/// pre-refoundation sidecars (no version, and written before the keyed weights /
/// typed-recipe changes) are explicitly **not** loadable - a sanctioned break.
/// [`SidecarEnvelope::decode_slice`] names a version mismatch as an error rather
/// than back-filling the old hand-written JSON defaults. Schema-2 sidecars written
/// before later additive architecture fields (frame conditioning, the carrier
/// representation, the energy envelope, the dedicated fine-detail head, the
/// encoder latent layout) are migrated explicitly at the VAE sidecar
/// boundary.
pub const VAE_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(2);

/// Upper bound for keyed-record metadata beyond the raw learned `f32` payload.
///
/// The bounded VAE topology has fewer than four thousand rank-at-most-three
/// tensors. Sixteen MiB leaves orders of magnitude of envelope headroom while
/// preventing a sparse multi-GiB file from driving reload allocation.
const MAX_VAE_WEIGHTS_ENVELOPE_BYTES: usize = 16 << 20;
const MAX_VAE_WEIGHT_TENSORS: usize = 4_096;
const MAX_VAE_WEIGHT_RANK: usize = 3;

#[derive(Debug)]
struct CheckpointDirectory {
    #[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
    anchored: AnchoredDir,
    #[cfg(not(any(target_os = "macos", target_os = "android", target_os = "linux")))]
    path: PathBuf,
}

impl CheckpointDirectory {
    fn open(path: impl AsRef<Path>) -> Result<Self> {
        #[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
        {
            Ok(Self {
                anchored: AnchoredDir::open(path).map_err(io_err)?,
            })
        }
        #[cfg(not(any(target_os = "macos", target_os = "android", target_os = "linux")))]
        {
            Ok(Self {
                path: path.as_ref().to_owned(),
            })
        }
    }

    fn read_bounded(&self, name: &str, maximum: u64) -> Result<Vec<u8>> {
        #[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
        {
            self.anchored.read_bounded(name, maximum).map_err(io_err)
        }
        #[cfg(not(any(target_os = "macos", target_os = "android", target_os = "linux")))]
        {
            let path = helena_io::resolve_no_symlink(&self.path, name).map_err(io_err)?;
            helena_io::read_bounded(path, maximum).map_err(io_err)
        }
    }
}

/// Metadata describing one saved causal-VAE checkpoint.
///
/// The sidecar carries the full [`VaeConfig`] because the VAE has one concrete
/// serializable architecture type. Reload therefore needs no caller-supplied
/// config: it rebuilds the encoder/decoder skeleton and deterministic synth from
/// the sidecar, loads the learned encoder/decoder weights, then re-checks the
/// composition invariants through [`Vae::from_conditioned_parts`]. The sidecar travels
/// in a versioned [`SidecarEnvelope`] ([`VAE_SIDECAR_SCHEMA`]).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VaeCheckpointMeta {
    /// Run/step/recipe-fingerprint provenance and the weights-blob filename.
    pub provenance: CheckpointMeta,
    /// Full backbone config used to rebuild the skeleton and synth.
    pub config: VaeConfig,
    /// KL weight used during training. Informational provenance only.
    pub beta: f64,
    /// How `beta` was applied over training. Informational provenance only.
    #[serde(default)]
    pub beta_schedule: VaeBetaSchedule,
    /// Optional posterior-mean spread policy used during training.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub latent_spread: Option<VaeLatentSpread>,
    /// Optional free-bits KL floor used during training. A resume must match it, since it
    /// changes the objective; `#[serde(default)]` keeps pre-free-bits sidecars loadable.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub free_bits: Option<VaeFreeBits>,
    /// Optional training-time clamp on encoder `posterior.logvar`. A resume must match it,
    /// since it changes reparameterization and KL; `#[serde(default)]` keeps pre-clamp
    /// sidecars loadable while rejecting explicit `null`.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "deserialize_present_logvar_clamp"
    )]
    pub logvar_clamp: Option<VaeLogvarClamp>,
}

/// Schedule for the VAE KL weight during training.
///
/// `beta` remains the target KL weight recorded in the checkpoint and report. A
/// schedule controls how much of that target is applied at each optimization step.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "VaeBetaScheduleRepr", into = "VaeBetaScheduleRepr")]
#[non_exhaustive]
pub enum VaeBetaSchedule {
    /// Apply the target `beta` from the first step onward.
    #[default]
    Constant,
    /// Linearly ramp from `target / warmup_steps` on the first step to the full
    /// target on step `warmup_steps`, then hold it.
    LinearWarmup { warmup_steps: NonZeroU64 },
}

impl VaeBetaSchedule {
    /// A constant schedule.
    pub const fn constant() -> Self {
        Self::Constant
    }

    /// A linear warmup over a positive number of optimization steps.
    pub const fn linear_warmup(warmup_steps: NonZeroU64) -> Self {
        Self::LinearWarmup { warmup_steps }
    }

    /// Whether this is the default constant schedule.
    pub const fn is_constant(&self) -> bool {
        matches!(self, Self::Constant)
    }

    /// KL weight for the next step, given the number of steps already completed.
    ///
    /// The caller supplies a validated finite, non-negative target. The returned
    /// value is always on `[0, target]` for a valid target.
    pub fn beta_for_completed_steps(self, target: f64, completed_steps: u64) -> f64 {
        debug_assert!(target.is_finite() && target >= 0.0);
        match self {
            Self::Constant => target,
            Self::LinearWarmup { warmup_steps } => {
                let warmup = warmup_steps.get();
                let step = completed_steps.saturating_add(1).min(warmup);
                target * (step as f64 / warmup as f64)
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
enum VaeBetaScheduleRepr {
    Constant,
    LinearWarmup { warmup_steps: u64 },
}

impl TryFrom<VaeBetaScheduleRepr> for VaeBetaSchedule {
    type Error = Error;

    fn try_from(repr: VaeBetaScheduleRepr) -> Result<Self> {
        Ok(match repr {
            VaeBetaScheduleRepr::Constant => Self::Constant,
            VaeBetaScheduleRepr::LinearWarmup { warmup_steps } => {
                let warmup_steps = NonZeroU64::new(warmup_steps).ok_or_else(|| {
                    Error::validation("VAE beta linear_warmup warmup_steps must be at least 1")
                })?;
                Self::LinearWarmup { warmup_steps }
            }
        })
    }
}

impl From<VaeBetaSchedule> for VaeBetaScheduleRepr {
    fn from(schedule: VaeBetaSchedule) -> Self {
        match schedule {
            VaeBetaSchedule::Constant => Self::Constant,
            VaeBetaSchedule::LinearWarmup { warmup_steps } => Self::LinearWarmup {
                warmup_steps: warmup_steps.get(),
            },
        }
    }
}

impl VaeCheckpointMeta {
    /// Atomically write this sidecar in its versioned [`SidecarEnvelope`].
    pub fn save(&self, path: impl AsRef<Path>) -> Result<()> {
        self.provenance.validate()?;
        let bytes = SidecarEnvelope::encode(VAE_SIDECAR_SCHEMA, self)?;
        helena_io::write_atomic(path, |file| file.write_all(&bytes)).map_err(io_err)
    }

    /// Load the VAE sidecar from a checkpoint directory, demanding
    /// [`VAE_SIDECAR_SCHEMA`].
    ///
    /// A pre-refoundation sidecar (unversioned, or a different schema) is rejected
    /// with [`Error::Checkpoint`]: version mismatch is an explicit error now, not
    /// the old hand-written JSON back-fill walk. Schema-2 sidecars missing additive
    /// architecture fields are backfilled with their original-behavior defaults before
    /// typed decode.
    pub fn load_from_dir(dir: impl AsRef<Path>) -> Result<Self> {
        let dir = CheckpointDirectory::open(dir)?;
        Self::load_from_directory(&dir)
    }

    fn load_from_directory(dir: &CheckpointDirectory) -> Result<Self> {
        let bytes = dir.read_bounded(VAE_META_FILE, MAX_SIDECAR_BYTES)?;
        let meta = decode_schema_2_sidecar(&bytes)?;
        meta.provenance.validated_weights_name()?;
        Ok(meta)
    }
}

/// Deserialize JSON into `serde_json::Value` while failing closed on duplicate object
/// keys so sidecar normalization cannot silently drop conflicting declarations.
struct StrictJsonValue(serde_json::Value);

impl<'de> Deserialize<'de> for StrictJsonValue {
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

fn decode_schema_2_sidecar(bytes: &[u8]) -> Result<VaeCheckpointMeta> {
    let mut envelope = serde_json::from_slice::<StrictJsonValue>(bytes)?.0;
    backfill_schema_2_additive_fields(&mut envelope);
    let bytes = serde_json::to_vec(&envelope)?;
    SidecarEnvelope::decode_slice(&bytes, VAE_SIDECAR_SCHEMA)
}

fn backfill_schema_2_additive_fields(envelope: &mut serde_json::Value) {
    if envelope.get("schema").and_then(serde_json::Value::as_u64)
        != Some(u64::from(VAE_SIDECAR_SCHEMA.0))
    {
        return;
    }

    if let Some(config) = envelope
        .pointer_mut("/meta/config")
        .and_then(serde_json::Value::as_object_mut)
    {
        config
            .entry("conditioning")
            .or_insert_with(|| serde_json::json!({ "type": "disabled" }));
    }

    if let Some(encoder) = envelope
        .pointer_mut("/meta/config/encoder")
        .and_then(serde_json::Value::as_object_mut)
    {
        encoder
            .entry("latent_layout")
            .or_insert_with(|| serde_json::json!({ "type": "shared" }));
    }

    let Some(decoder) = envelope
        .pointer_mut("/meta/config/decoder")
        .and_then(serde_json::Value::as_object_mut)
    else {
        return;
    };

    decoder
        .entry("carrier")
        .or_insert_with(|| serde_json::json!({ "type": "direct" }));
    decoder
        .entry("energy_envelope")
        .or_insert_with(|| serde_json::json!({ "type": "disabled" }));
    // The dedicated fine-detail head is additive; a pre-head sidecar loads as the
    // shared amplitude-head slice, its original behavior.
    decoder
        .entry("fine_detail_head")
        .or_insert_with(|| serde_json::json!({ "type": "shared" }));
}

/// Rehydrate a trained causal VAE from a checkpoint directory for inference.
///
/// `expected_recipe` is verified before any weights load (A6: reload gates on
/// [`RecipeFingerprint`] equality). The stored [`VaeConfig`] is re-validated, then
/// the learned encoder/decoder weights are loaded into a config-built skeleton and
/// reassembled with the deterministic synth through [`Vae::from_conditioned_parts`].
pub fn load_vae(
    dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    device: &Device,
) -> Result<(VaeCheckpointMeta, Vae)> {
    let (meta, vae, _) = load_vae_with_weights_fingerprint(dir, expected_recipe, device)?;
    Ok((meta, vae))
}

/// Rehydrate a VAE and fingerprint the exact weights bytes used for that instance.
pub fn load_vae_with_weights_fingerprint(
    dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    device: &Device,
) -> Result<(VaeCheckpointMeta, Vae, Fingerprint)> {
    let dir = CheckpointDirectory::open(dir)?;
    let meta = VaeCheckpointMeta::load_from_directory(&dir)?;
    meta.provenance.verify_recipe(expected_recipe)?;
    meta.config.validate()?;

    let expected_parameter_elements = meta.config.parameter_elements()?;
    let expected_parameter_bytes = expected_parameter_elements
        .checked_mul(size_of::<f32>())
        .ok_or_else(|| Error::validation("VAE parameter byte count overflows usize"))?;
    let maximum_weights_bytes = expected_parameter_bytes
        .checked_add(MAX_VAE_WEIGHTS_ENVELOPE_BYTES)
        .ok_or_else(|| Error::validation("VAE weights byte limit overflows usize"))?;
    let maximum_weights_bytes = u64::try_from(maximum_weights_bytes)
        .map_err(|_| Error::validation("VAE weights byte limit does not fit u64"))?;
    let weights = meta.provenance.validated_weights_name()?;
    let bytes = dir.read_bounded(weights, maximum_weights_bytes)?;
    if bytes.len() < expected_parameter_bytes {
        return Err(Error::Checkpoint(format!(
            "VAE weights contain {} bytes, fewer than the {expected_parameter_bytes} bytes required by the declared learned parameters",
            bytes.len()
        )));
    }
    let weights_fingerprint: Fingerprint = helena::provenance::sha256_hex(&bytes).parse()?;
    let parsed_weights = parse_weights(
        &bytes,
        WeightParseLimits::new(
            MAX_VAE_WEIGHT_TENSORS,
            MAX_VAE_WEIGHT_RANK,
            expected_parameter_elements,
        ),
    )?;

    let encoder = meta.config.encoder.try_init(device)?;
    let decoder = meta.config.try_init_decoder(device)?;
    let synth = meta.config.synth.try_init(device)?;

    let params = load_parsed_weights(VaeParams::from_parts(encoder, decoder), parsed_weights)?;
    let (encoder, decoder) = params.into_parts();

    let vae = Vae::from_conditioned_parts(encoder, decoder, synth, meta.config.conditioning)?;
    Ok((meta, vae, weights_fingerprint))
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use helena::provenance::sha256_hex;

    use crate::checkpoint::CheckpointMeta;
    use crate::noiseband::NoiseBandSynthConfig;
    use crate::vae::{
        DecoderCarrierConfig, DecoderConfig, DecoderEnergyEnvelopeConfig, DecoderFineDetailHead,
        DecoderStageConfig, EncoderConfig, EncoderLatentLayout, EncoderStageConfig,
        VaeConditioningConfig,
    };

    use super::*;

    fn recipe(tag: &str) -> RecipeFingerprint {
        serde_json::from_value(serde_json::json!(sha256_hex(tag.as_bytes())))
            .expect("valid sha256 fingerprint")
    }

    fn config() -> VaeConfig {
        let encoder = EncoderConfig::new(
            2,
            vec![EncoderStageConfig::new(4, 4), EncoderStageConfig::new(8, 2)],
        )
        .with_in_channels(1)
        .with_base_channels(4)
        .with_dilations(vec![1])
        .with_kernel_size(3);
        let decoder = DecoderConfig::new(
            2,
            vec![DecoderStageConfig::new(8, 2), DecoderStageConfig::new(4, 2)],
            4,
        )
        .with_base_channels(4)
        .with_dilations(vec![1])
        .with_kernel_size(3);
        let synth = NoiseBandSynthConfig::new(16_000)
            .with_bands(4)
            .with_filter_taps(17)
            .with_hop(2)
            .with_noise_len(64)
            .with_low_hz(20.0);
        VaeConfig::new(encoder, decoder, synth)
    }

    fn checkpoint_meta() -> VaeCheckpointMeta {
        VaeCheckpointMeta {
            provenance: CheckpointMeta::new(
                "run",
                7,
                recipe("schema-2-energy-backfill"),
                PathBuf::from("weights-7.helw"),
            )
            .unwrap(),
            config: config(),
            beta: 0.1,
            beta_schedule: VaeBetaSchedule::Constant,
            latent_spread: None,
            free_bits: None,
            logvar_clamp: None,
        }
    }

    #[test]
    fn schema_2_sidecar_without_additive_architecture_fields_loads_original_behavior() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(VAE_META_FILE);
        checkpoint_meta().save(&path).unwrap();

        let mut envelope: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        {
            let decoder = envelope
                .pointer_mut("/meta/config/decoder")
                .and_then(serde_json::Value::as_object_mut)
                .unwrap();
            decoder
                .remove("carrier")
                .expect("saved sidecar includes current decoder carrier field");
            decoder
                .remove("energy_envelope")
                .expect("saved sidecar includes current decoder energy field");
            decoder
                .remove("fine_detail_head")
                .expect("saved sidecar includes current decoder fine-detail head field");
        }
        envelope
            .pointer_mut("/meta/config")
            .and_then(serde_json::Value::as_object_mut)
            .unwrap()
            .remove("conditioning")
            .expect("saved sidecar includes current conditioning field");
        envelope
            .pointer_mut("/meta/config/encoder")
            .and_then(serde_json::Value::as_object_mut)
            .unwrap()
            .remove("latent_layout")
            .expect("saved sidecar includes current encoder latent layout field");
        std::fs::write(&path, serde_json::to_vec_pretty(&envelope).unwrap()).unwrap();

        let loaded = VaeCheckpointMeta::load_from_dir(dir.path()).unwrap();

        assert_eq!(loaded.config.decoder.carrier, DecoderCarrierConfig::Direct);
        assert_eq!(
            loaded.config.decoder.energy_envelope,
            DecoderEnergyEnvelopeConfig::Disabled
        );
        assert_eq!(
            loaded.config.decoder.fine_detail_head,
            DecoderFineDetailHead::Shared
        );
        assert_eq!(loaded.config.conditioning, VaeConditioningConfig::Disabled);
        assert_eq!(
            loaded.config.encoder.latent_layout,
            EncoderLatentLayout::Shared
        );
        assert_eq!(loaded.provenance.step, 7);
        assert_eq!(loaded.beta_schedule, VaeBetaSchedule::Constant);
    }

    #[test]
    fn loader_rejects_undersized_weights_before_model_initialization() {
        let dir = tempfile::tempdir().unwrap();
        let meta = checkpoint_meta();
        meta.save(dir.path().join(VAE_META_FILE)).unwrap();
        std::fs::write(
            dir.path().join(&meta.provenance.weights_file),
            b"not enough parameter bytes",
        )
        .unwrap();

        let Err(error) = load_vae(dir.path(), &meta.provenance.recipe, &crate::cpu_device()) else {
            panic!("undersized weights must be rejected");
        };

        assert!(error.to_string().contains("fewer than"));
        assert!(error.to_string().contains("required by the declared"));
    }

    #[test]
    fn loader_rejects_excess_tensor_records_before_model_initialization() {
        let dir = tempfile::tempdir().unwrap();
        let meta = checkpoint_meta();
        meta.save(dir.path().join(VAE_META_FILE)).unwrap();
        let payload = meta.config.parameter_elements().unwrap() * size_of::<f32>();
        let mut bytes = b"HELW\0\x02".to_vec();
        bytes.extend_from_slice(&((MAX_VAE_WEIGHT_TENSORS + 1) as u64).to_le_bytes());
        bytes.resize(payload.max(bytes.len()), 0);
        std::fs::write(dir.path().join(&meta.provenance.weights_file), bytes).unwrap();

        let Err(error) = load_vae(dir.path(), &meta.provenance.recipe, &crate::cpu_device()) else {
            panic!("excess tensor records must be rejected");
        };

        assert!(error.to_string().contains("tensor records"));
        assert!(error.to_string().contains("architecture limit"));
    }

    #[test]
    fn loader_rejects_sparse_weights_beyond_the_declared_model_envelope() {
        let dir = tempfile::tempdir().unwrap();
        let meta = checkpoint_meta();
        meta.save(dir.path().join(VAE_META_FILE)).unwrap();
        let payload = meta.config.parameter_elements().unwrap() * size_of::<f32>();
        let length = u64::try_from(payload + MAX_VAE_WEIGHTS_ENVELOPE_BYTES + 1).unwrap();
        std::fs::File::create(dir.path().join(&meta.provenance.weights_file))
            .unwrap()
            .set_len(length)
            .unwrap();

        let Err(error) = load_vae(dir.path(), &meta.provenance.recipe, &crate::cpu_device()) else {
            panic!("oversized sparse weights must be rejected");
        };

        assert!(error.to_string().contains("exceeding the maximum"));
    }

    #[cfg(unix)]
    #[test]
    fn loader_refuses_a_symlinked_weights_file() {
        let dir = tempfile::tempdir().unwrap();
        let meta = checkpoint_meta();
        meta.save(dir.path().join(VAE_META_FILE)).unwrap();
        let target = dir.path().join("target.helw");
        std::fs::write(&target, b"not checkpoint weights").unwrap();
        std::os::unix::fs::symlink(&target, dir.path().join(&meta.provenance.weights_file))
            .unwrap();

        assert!(load_vae(dir.path(), &meta.provenance.recipe, &crate::cpu_device(),).is_err());
    }

    #[test]
    fn sidecar_roundtrips_logvar_clamp_defaults_omitted_and_rejects_null() {
        let dir = tempfile::tempdir().unwrap();
        let clamp = VaeLogvarClamp::new(-12.0, 4.0).unwrap();
        let mut meta = checkpoint_meta();
        meta.logvar_clamp = Some(clamp);
        meta.save(dir.path().join(VAE_META_FILE)).unwrap();

        let loaded = VaeCheckpointMeta::load_from_dir(dir.path()).unwrap();
        assert_eq!(loaded.logvar_clamp, Some(clamp));

        // Legacy sidecar omitting `logvar_clamp` loads cleanly with `None`.
        let legacy_dir = tempfile::tempdir().unwrap();
        let legacy_meta = checkpoint_meta();
        let raw_bytes = SidecarEnvelope::encode(VAE_SIDECAR_SCHEMA, &legacy_meta).unwrap();
        let mut raw_val: serde_json::Value = serde_json::from_slice(&raw_bytes).unwrap();
        assert!(raw_val["meta"].get("logvar_clamp").is_none());
        std::fs::write(legacy_dir.path().join(VAE_META_FILE), &raw_bytes).unwrap();
        let loaded_legacy = VaeCheckpointMeta::load_from_dir(legacy_dir.path()).unwrap();
        assert_eq!(loaded_legacy.logvar_clamp, None);

        // Explicit `"logvar_clamp": null` fails closed instead of silently disabling the clamp.
        let null_dir = tempfile::tempdir().unwrap();
        raw_val["meta"]["logvar_clamp"] = serde_json::Value::Null;
        std::fs::write(
            null_dir.path().join(VAE_META_FILE),
            serde_json::to_vec(&raw_val).unwrap(),
        )
        .unwrap();
        assert!(VaeCheckpointMeta::load_from_dir(null_dir.path()).is_err());
    }
}
