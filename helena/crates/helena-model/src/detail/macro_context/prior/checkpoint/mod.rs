use burn::tensor::Device;
use std::io::Write as _;
use std::path::Path;

use helena::{Error, Fingerprint, RecipeFingerprint, Result, SchemaVersion, SidecarEnvelope};
use serde::{Deserialize, Serialize};

use crate::checkpoint::{
    CheckpointMeta, MAX_SIDECAR_BYTES, MAX_WEIGHTS_BYTES, io_err, stage_weights_content_addressed,
};
use crate::weights::load_declared_weights_from_bytes;

use super::{
    HaarMacroPrior, HaarMacroPriorConfig, HaarMacroPriorContext, HaarMacroPriorObjectiveProfile,
    HaarMacroPriorSourceIdentity,
};
use crate::detail::macro_context::checkpoint::{
    HaarMacroAttentionCheckpointMeta, load_haar_macro_attention_from_meta_with_weights_fingerprint,
};

/// Filename of the causal macro-prior checkpoint sidecar.
pub const HAAR_MACRO_PRIOR_META_FILE: &str = "haar-macro-prior-checkpoint.json";

/// Schema for independently owned causal macro-prior checkpoints.
pub const HAAR_MACRO_PRIOR_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(12);

mod legacy;
#[cfg(test)]
use legacy::*;

/// Exact trained macro-attention checkpoint used to condition a causal prior.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(try_from = "HaarMacroPriorSourceWire")]
pub struct HaarMacroPriorSource {
    attention: HaarMacroAttentionCheckpointMeta,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HaarMacroPriorSourceWire {
    attention: HaarMacroAttentionCheckpointMeta,
}

impl HaarMacroPriorSource {
    /// Bind a prior to complete authenticated attention metadata and weights.
    pub fn new(attention: HaarMacroAttentionCheckpointMeta) -> Result<Self> {
        let attention = HaarMacroAttentionCheckpointMeta::new(
            attention.provenance,
            attention.weights,
            attention.config,
            attention.source,
        )?;
        Ok(Self { attention })
    }

    /// Opaque identity of the complete attention checkpoint binding.
    pub fn identity(&self) -> Result<HaarMacroPriorSourceIdentity> {
        Ok(HaarMacroPriorSourceIdentity(Fingerprint::of(
            &self.attention,
        )?))
    }

    /// Complete macro-attention checkpoint metadata.
    pub const fn attention(&self) -> &HaarMacroAttentionCheckpointMeta {
        &self.attention
    }

    /// Verify that an attention checkpoint directory still matches this source.
    pub fn verify_checkpoint(&self, dir: impl AsRef<Path>) -> Result<()> {
        let dir = dir.as_ref();
        let actual = HaarMacroAttentionCheckpointMeta::load_from_dir(dir)?;
        self.verify_loaded_metadata(&actual)?;
        let weights = actual.provenance.weights_fingerprint(dir)?;
        if weights != self.attention.weights {
            return Err(Error::Checkpoint(
                "macro prior attention checkpoint no longer matches".to_owned(),
            ));
        }
        Ok(())
    }

    /// Authenticate, load, and freeze the exact attention context.
    pub fn load_context(
        &self,
        dir: impl AsRef<Path>,
        device: &Device,
    ) -> Result<HaarMacroPriorContext> {
        let dir = dir.as_ref();
        let actual = HaarMacroAttentionCheckpointMeta::load_from_dir(dir)?;
        self.verify_loaded_metadata(&actual)?;
        let (actual, attention, weights) =
            load_haar_macro_attention_from_meta_with_weights_fingerprint(
                dir,
                actual,
                &self.attention.provenance.recipe,
                &self.attention.source,
                device,
            )?;
        if weights != self.attention.weights {
            return Err(Error::Checkpoint(
                "loaded macro prior attention checkpoint does not match".to_owned(),
            ));
        }
        HaarMacroPriorContext::from_loaded(&actual, attention)
    }

    fn verify_loaded_metadata(&self, actual: &HaarMacroAttentionCheckpointMeta) -> Result<()> {
        actual
            .provenance
            .verify_recipe(&self.attention.provenance.recipe)?;
        if serde_json::to_value(actual)? != serde_json::to_value(&self.attention)? {
            return Err(Error::Checkpoint(
                "macro prior attention checkpoint metadata no longer matches".to_owned(),
            ));
        }
        Ok(())
    }

    fn validate_prior(&self, prior: &HaarMacroPrior) -> Result<()> {
        prior.validate_source_marker()?;
        if prior.source_identity() != self.identity()? {
            return Err(Error::validation(
                "macro prior source identity does not match its attention checkpoint",
            ));
        }
        Ok(())
    }
}

impl TryFrom<HaarMacroPriorSourceWire> for HaarMacroPriorSource {
    type Error = Error;

    fn try_from(value: HaarMacroPriorSourceWire) -> Result<Self> {
        Self::new(value.attention)
    }
}

/// Authenticated causal macro-prior checkpoint metadata.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HaarMacroPriorCheckpointMeta {
    /// Run, step, recipe, and content-addressed weights provenance.
    pub provenance: CheckpointMeta,
    /// Digest of the exact prior weights authenticated by this sidecar.
    pub weights: Fingerprint,
    /// Complete causal-prior topology.
    pub config: HaarMacroPriorConfig,
    /// Exact objective used to train the prior weights.
    pub objective: HaarMacroPriorObjectiveProfile,
    /// Exact trained attention checkpoint used as causal context.
    pub source: HaarMacroPriorSource,
}

impl HaarMacroPriorCheckpointMeta {
    /// Validate and construct prior checkpoint metadata.
    pub fn new(
        provenance: CheckpointMeta,
        weights: Fingerprint,
        config: HaarMacroPriorConfig,
        objective: HaarMacroPriorObjectiveProfile,
        source: HaarMacroPriorSource,
    ) -> Result<Self> {
        objective.validate(config)?;
        let source = HaarMacroPriorSource::new(source.attention)?;
        Ok(Self {
            provenance,
            weights,
            config,
            objective,
            source,
        })
    }

    /// Stage prior weights, then publish the authenticated sidecar last.
    pub fn save_prior(
        dir: impl AsRef<Path>,
        prior: &HaarMacroPrior,
        objective: HaarMacroPriorObjectiveProfile,
        source: HaarMacroPriorSource,
        run_id: impl Into<String>,
        step: u64,
        recipe: RecipeFingerprint,
    ) -> Result<Self> {
        source.validate_prior(prior)?;
        let dir = dir.as_ref();
        std::fs::create_dir_all(dir)?;
        let weights_file =
            stage_weights_content_addressed(dir, prior, step, "haar-macro-prior-weights")?;
        let provenance = CheckpointMeta::new(run_id, step, recipe, weights_file)?;
        let weights = provenance.weights_fingerprint(dir)?;
        let meta = Self::new(provenance, weights, prior.config(), objective, source)?;
        meta.save(dir.join(HAAR_MACRO_PRIOR_META_FILE))?;
        Ok(meta)
    }

    /// Atomically write the validated, versioned prior sidecar.
    pub fn save(&self, path: impl AsRef<Path>) -> Result<()> {
        let validated = Self::new(
            self.provenance.clone(),
            self.weights,
            self.config,
            self.objective,
            self.source.clone(),
        )?;
        let bytes = SidecarEnvelope::encode(HAAR_MACRO_PRIOR_SIDECAR_SCHEMA, &validated)?;
        helena_io::write_atomic(path, |file| file.write_all(&bytes)).map_err(io_err)
    }

    /// Load and validate a prior sidecar from its checkpoint directory.
    pub fn load_from_dir(dir: impl AsRef<Path>) -> Result<Self> {
        let path = dir.as_ref().join(HAAR_MACRO_PRIOR_META_FILE);
        let bytes = helena_io::read_bounded(path, MAX_SIDECAR_BYTES).map_err(io_err)?;
        #[derive(Deserialize)]
        struct VersionOnly {
            schema: Option<SchemaVersion>,
        }
        let version: VersionOnly = serde_json::from_slice(&bytes)?;
        let meta = match version.schema {
            Some(HAAR_MACRO_PRIOR_SIDECAR_SCHEMA) => {
                SidecarEnvelope::decode_slice(&bytes, HAAR_MACRO_PRIOR_SIDECAR_SCHEMA)?
            }
            Some(legacy::HAAR_MACRO_PRIOR_V11_SIDECAR_SCHEMA) => {
                let previous: legacy::HaarMacroPriorCheckpointMetaV11 =
                    SidecarEnvelope::decode_slice(
                        &bytes,
                        legacy::HAAR_MACRO_PRIOR_V11_SIDECAR_SCHEMA,
                    )?;
                previous.migrate()?
            }
            Some(legacy::HAAR_MACRO_PRIOR_V10_SIDECAR_SCHEMA) => {
                let previous: legacy::HaarMacroPriorCheckpointMetaV10 =
                    SidecarEnvelope::decode_slice(
                        &bytes,
                        legacy::HAAR_MACRO_PRIOR_V10_SIDECAR_SCHEMA,
                    )?;
                previous.migrate()?
            }
            Some(legacy::HAAR_MACRO_PRIOR_V9_SIDECAR_SCHEMA) => {
                let previous: legacy::HaarMacroPriorCheckpointMetaV9 =
                    SidecarEnvelope::decode_slice(
                        &bytes,
                        legacy::HAAR_MACRO_PRIOR_V9_SIDECAR_SCHEMA,
                    )?;
                previous.migrate()?
            }
            Some(legacy::HAAR_MACRO_PRIOR_V8_SIDECAR_SCHEMA) => {
                let previous: legacy::HaarMacroPriorCheckpointMetaV8 =
                    SidecarEnvelope::decode_slice(
                        &bytes,
                        legacy::HAAR_MACRO_PRIOR_V8_SIDECAR_SCHEMA,
                    )?;
                previous.migrate()?
            }
            Some(legacy::HAAR_MACRO_PRIOR_V7_SIDECAR_SCHEMA) => {
                let previous: legacy::HaarMacroPriorCheckpointMetaV7 =
                    SidecarEnvelope::decode_slice(
                        &bytes,
                        legacy::HAAR_MACRO_PRIOR_V7_SIDECAR_SCHEMA,
                    )?;
                previous.migrate()?
            }
            Some(legacy::HAAR_MACRO_PRIOR_V6_SIDECAR_SCHEMA) => {
                let previous: legacy::HaarMacroPriorCheckpointMetaV6 =
                    SidecarEnvelope::decode_slice(
                        &bytes,
                        legacy::HAAR_MACRO_PRIOR_V6_SIDECAR_SCHEMA,
                    )?;
                previous.migrate()?
            }
            Some(legacy::HAAR_MACRO_PRIOR_PREVIOUS_SIDECAR_SCHEMA) => {
                let previous: legacy::HaarMacroPriorCheckpointMetaV5 =
                    SidecarEnvelope::decode_slice(
                        &bytes,
                        legacy::HAAR_MACRO_PRIOR_PREVIOUS_SIDECAR_SCHEMA,
                    )?;
                previous.migrate()?
            }
            Some(legacy::HAAR_MACRO_PRIOR_V4_SIDECAR_SCHEMA) => {
                let previous: legacy::HaarMacroPriorCheckpointMetaV4 =
                    SidecarEnvelope::decode_slice(
                        &bytes,
                        legacy::HAAR_MACRO_PRIOR_V4_SIDECAR_SCHEMA,
                    )?;
                previous.migrate()?
            }
            Some(legacy::HAAR_MACRO_PRIOR_V3_SIDECAR_SCHEMA) => {
                let previous: legacy::HaarMacroPriorCheckpointMetaV3 =
                    SidecarEnvelope::decode_slice(
                        &bytes,
                        legacy::HAAR_MACRO_PRIOR_V3_SIDECAR_SCHEMA,
                    )?;
                previous.migrate()?
            }
            Some(legacy::HAAR_MACRO_PRIOR_V2_SIDECAR_SCHEMA) => {
                let previous: legacy::HaarMacroPriorCheckpointMetaV2 =
                    SidecarEnvelope::decode_slice(
                        &bytes,
                        legacy::HAAR_MACRO_PRIOR_V2_SIDECAR_SCHEMA,
                    )?;
                previous.migrate()?
            }
            Some(legacy::HAAR_MACRO_PRIOR_LEGACY_SIDECAR_SCHEMA) => {
                let legacy: legacy::HaarMacroPriorCheckpointMetaV1 = SidecarEnvelope::decode_slice(
                    &bytes,
                    legacy::HAAR_MACRO_PRIOR_LEGACY_SIDECAR_SCHEMA,
                )?;
                legacy.migrate()?
            }
            Some(found) => {
                let supported = legacy::supported_schema_versions(HAAR_MACRO_PRIOR_SIDECAR_SCHEMA);
                return Err(Error::Checkpoint(format!(
                    "macro prior sidecar schema {found} is unsupported; expected {supported}"
                )));
            }
            None => {
                let supported = legacy::supported_schema_versions(HAAR_MACRO_PRIOR_SIDECAR_SCHEMA);
                return Err(Error::Checkpoint(format!(
                    "macro prior sidecar carries no schema version (expected {supported})"
                )));
            }
        };
        Self::new(
            meta.provenance,
            meta.weights,
            meta.config,
            meta.objective,
            meta.source,
        )
    }
}

/// Reload a prior after validating its recipe and exact attention source.
pub fn load_haar_macro_prior(
    dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    expected_source: &HaarMacroPriorSource,
    expected_config: HaarMacroPriorConfig,
    device: &Device,
) -> Result<(HaarMacroPriorCheckpointMeta, HaarMacroPrior)> {
    let dir = dir.as_ref();
    let meta = HaarMacroPriorCheckpointMeta::load_from_dir(dir)?;
    meta.provenance.verify_recipe(expected_recipe)?;
    if serde_json::to_value(&meta.source)? != serde_json::to_value(expected_source)? {
        return Err(Error::Checkpoint(
            "macro prior checkpoint carries a different attention source".to_owned(),
        ));
    }
    if meta.config != expected_config {
        return Err(Error::Checkpoint(format!(
            "macro prior checkpoint topology {:?} does not match expected {:?}",
            meta.config.topology(),
            expected_config.topology()
        )));
    }
    let skeleton = expected_config.init(
        expected_source.identity()?,
        &expected_source.attention().source.probe().normalization,
        device,
    )?;
    let weights_path = meta.provenance.resolve_weights(dir)?;
    let bytes = helena_io::read_bounded(weights_path, MAX_WEIGHTS_BYTES).map_err(io_err)?;
    let weights: Fingerprint = helena::provenance::sha256_hex(&bytes).parse()?;
    if weights != meta.weights {
        return Err(Error::Checkpoint(format!(
            "macro prior weights {weights} do not match authenticated weights {}",
            meta.weights
        )));
    }
    let prior = load_declared_weights_from_bytes(skeleton, &bytes)?;
    expected_source.validate_prior(&prior)?;
    Ok((meta, prior))
}

#[cfg(test)]
mod tests;
