use burn::tensor::Device;
use std::io::Write as _;
use std::path::Path;

use helena::{Error, Fingerprint, RecipeFingerprint, Result, SchemaVersion, SidecarEnvelope};
use helena_dsp::HaarNormalization;
use serde::{Deserialize, Serialize};

use crate::checkpoint::{
    CheckpointMeta, MAX_SIDECAR_BYTES, MAX_WEIGHTS_BYTES, io_err, stage_weights_content_addressed,
};
use crate::vae::{DecoderCarrierConfig, VaeCheckpointMeta};
use crate::weights::load_declared_weights_from_bytes;

use super::{HaarDetailProbe, HaarDetailProbeConfig};

/// Filename of the band-owned Haar probe sidecar.
pub const HAAR_DETAIL_PROBE_META_FILE: &str = "haar-detail-probe-checkpoint.json";

/// Schema for band-owned Haar probe checkpoints.
pub const HAAR_DETAIL_PROBE_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(4);

const HAAR_DETAIL_PROBE_OBJECTIVE_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(3);
const HAAR_DETAIL_PROBE_LEGACY_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(2);

/// Immutable loss contract used to train a Haar detail probe.
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum HaarDetailProbeObjectiveProfile {
    /// Mean normalized band L1 plus synthesized residual waveform L1.
    #[default]
    NormalizedL1,
    /// The baseline terms plus low-hop magnitude spectral pressure.
    TransientSpectralV1,
}

/// A learned Haar probe bound to its normalization and frozen source carrier.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HaarDetailProbeCheckpointMeta {
    /// Probe run, step, recipe, and weights-blob provenance.
    pub provenance: CheckpointMeta,
    /// Fixed probe topology identity.
    pub config: HaarDetailProbeConfig,
    /// Exact training objective.
    pub objective: HaarDetailProbeObjectiveProfile,
    /// Exact per-band statistics required to interpret inputs and codes.
    pub normalization: HaarNormalization,
    /// Exact source checkpoint whose carrier defined the signed residual target.
    pub source: HaarDetailProbeSource,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct HaarDetailProbeCheckpointMetaV2 {
    pub(crate) provenance: CheckpointMeta,
    pub(crate) config: HaarDetailProbeConfig,
    pub(crate) normalization: HaarNormalization,
    pub(crate) source: HaarDetailProbeSource,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HaarDetailProbeCheckpointMetaV3 {
    provenance: CheckpointMeta,
    config: HaarDetailProbeConfig,
    objective: HaarDetailProbeObjectiveProfile,
    normalization: HaarNormalization,
    source: HaarDetailProbeSource,
}

impl HaarDetailProbeCheckpointMetaV3 {
    fn migrate(self) -> Result<HaarDetailProbeCheckpointMeta> {
        if self.config != HaarDetailProbeConfig::two_channel_v1() {
            return Err(Error::Checkpoint(
                "Haar detail probe schema 3 cannot declare a non-legacy topology".to_owned(),
            ));
        }
        HaarDetailProbeCheckpointMeta::new_with_objective(
            self.provenance,
            self.config,
            self.objective,
            self.normalization,
            self.source,
        )
    }
}

impl HaarDetailProbeCheckpointMetaV2 {
    pub(crate) fn migrate(self) -> Result<HaarDetailProbeCheckpointMeta> {
        if self.config != HaarDetailProbeConfig::two_channel_v1() {
            return Err(Error::Checkpoint(
                "Haar detail probe schema 2 cannot declare a non-legacy topology".to_owned(),
            ));
        }
        HaarDetailProbeCheckpointMeta::new_with_objective(
            self.provenance,
            self.config,
            HaarDetailProbeObjectiveProfile::NormalizedL1,
            self.normalization,
            self.source,
        )
    }
}

/// Indivisible metadata and weight identity for the frozen source carrier.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(try_from = "HaarDetailProbeSourceWire")]
pub struct HaarDetailProbeSource {
    /// Frozen VAE checkpoint metadata.
    vae: VaeCheckpointMeta,
    /// Digest of the exact source weights loaded while rendering residuals.
    weights: Fingerprint,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HaarDetailProbeSourceWire {
    vae: VaeCheckpointMeta,
    weights: Fingerprint,
}

impl HaarDetailProbeSource {
    /// Bind source metadata to the exact weights that were executed.
    pub fn new(vae: VaeCheckpointMeta, weights: Fingerprint) -> Result<Self> {
        Self::validate_vae(&vae)?;
        Ok(Self { vae, weights })
    }

    /// Require the accepted factorized carrier before loading source weights.
    pub fn validate_vae(vae: &VaeCheckpointMeta) -> Result<()> {
        vae.config.validate()?;
        if !matches!(
            vae.config.decoder.carrier,
            DecoderCarrierConfig::ShapeAndLevel { .. }
        ) {
            return Err(Error::validation(
                "a Haar detail probe source must use the accepted shape_and_level carrier boundary",
            ));
        }
        Ok(())
    }

    /// Frozen VAE checkpoint metadata.
    pub const fn vae(&self) -> &VaeCheckpointMeta {
        &self.vae
    }

    /// Digest of the exact source weights loaded while rendering residuals.
    pub const fn weights(&self) -> Fingerprint {
        self.weights
    }

    /// Verify metadata and exact bytes loaded for the frozen source VAE.
    pub fn verify_loaded_vae(&self, vae: &VaeCheckpointMeta, weights: Fingerprint) -> Result<()> {
        self.verify_vae_metadata(vae)?;
        if weights != self.weights {
            return Err(Error::Checkpoint(format!(
                "Haar detail source VAE weights {weights} do not match frozen weights {}",
                self.weights
            )));
        }
        Ok(())
    }

    /// Verify source metadata before loading its weights or selecting a backend.
    pub fn verify_vae_metadata(&self, vae: &VaeCheckpointMeta) -> Result<()> {
        if serde_json::to_value(vae)? != serde_json::to_value(&self.vae)? {
            return Err(Error::Checkpoint(
                "Haar detail source VAE metadata no longer matches".to_owned(),
            ));
        }
        Ok(())
    }
}

impl TryFrom<HaarDetailProbeSourceWire> for HaarDetailProbeSource {
    type Error = Error;

    fn try_from(value: HaarDetailProbeSourceWire) -> Result<Self> {
        Self::new(value.vae, value.weights)
    }
}

impl HaarDetailProbeCheckpointMeta {
    /// Validate all persisted composition invariants and mint metadata.
    pub fn new(
        provenance: CheckpointMeta,
        config: HaarDetailProbeConfig,
        normalization: HaarNormalization,
        source: HaarDetailProbeSource,
    ) -> Result<Self> {
        Self::new_with_objective(
            provenance,
            config,
            HaarDetailProbeObjectiveProfile::default(),
            normalization,
            source,
        )
    }

    /// Validate all persisted composition invariants with an explicit loss contract.
    pub fn new_with_objective(
        provenance: CheckpointMeta,
        config: HaarDetailProbeConfig,
        objective: HaarDetailProbeObjectiveProfile,
        normalization: HaarNormalization,
        source: HaarDetailProbeSource,
    ) -> Result<Self> {
        let meta = Self {
            provenance,
            config,
            objective,
            normalization,
            source,
        };
        meta.validate()?;
        Ok(meta)
    }

    pub(super) fn validate(&self) -> Result<()> {
        HaarDetailProbeSource::validate_vae(self.source.vae())
    }

    /// Stage weights, then publish the normalization-bound sidecar last.
    pub fn save_probe(
        dir: impl AsRef<Path>,
        probe: &HaarDetailProbe,
        normalization: HaarNormalization,
        source: HaarDetailProbeSource,
        run_id: impl Into<String>,
        step: u64,
        recipe: RecipeFingerprint,
    ) -> Result<Self> {
        Self::save_probe_with_objective(
            dir,
            probe,
            HaarDetailProbeObjectiveProfile::default(),
            normalization,
            source,
            run_id,
            step,
            recipe,
        )
    }

    /// Stage weights and publish a sidecar bound to an explicit loss contract.
    #[allow(clippy::too_many_arguments)]
    pub fn save_probe_with_objective(
        dir: impl AsRef<Path>,
        probe: &HaarDetailProbe,
        objective: HaarDetailProbeObjectiveProfile,
        normalization: HaarNormalization,
        source: HaarDetailProbeSource,
        run_id: impl Into<String>,
        step: u64,
        recipe: RecipeFingerprint,
    ) -> Result<Self> {
        HaarDetailProbeSource::validate_vae(source.vae())?;
        if probe.normalization() != normalization.fingerprint() {
            return Err(Error::validation(format!(
                "Haar detail probe normalization {} does not match checkpoint artifact {}",
                probe.normalization(),
                normalization.fingerprint()
            )));
        }
        let dir = dir.as_ref();
        std::fs::create_dir_all(dir)?;
        let weights_file =
            stage_weights_content_addressed(dir, probe, step, "haar-detail-probe-weights")?;
        let provenance = CheckpointMeta::new(run_id, step, recipe, weights_file)?;
        let meta = Self {
            provenance,
            config: probe.config(),
            objective,
            normalization,
            source,
        };
        meta.save(dir.join(HAAR_DETAIL_PROBE_META_FILE))?;
        Ok(meta)
    }

    /// Atomically write the validated versioned sidecar.
    pub fn save(&self, path: impl AsRef<Path>) -> Result<()> {
        self.validate()?;
        let bytes = SidecarEnvelope::encode(HAAR_DETAIL_PROBE_SIDECAR_SCHEMA, self)?;
        helena_io::write_atomic(path, |file| file.write_all(&bytes)).map_err(io_err)
    }

    /// Load and validate a sidecar from its checkpoint directory.
    pub fn load_from_dir(dir: impl AsRef<Path>) -> Result<Self> {
        let path = dir.as_ref().join(HAAR_DETAIL_PROBE_META_FILE);
        let bytes = helena_io::read_bounded(path, MAX_SIDECAR_BYTES).map_err(io_err)?;
        #[derive(Deserialize)]
        struct VersionOnly {
            schema: Option<SchemaVersion>,
        }
        let version: VersionOnly = serde_json::from_slice(&bytes)?;
        let meta = match version.schema {
            Some(HAAR_DETAIL_PROBE_SIDECAR_SCHEMA) => {
                SidecarEnvelope::decode_slice(&bytes, HAAR_DETAIL_PROBE_SIDECAR_SCHEMA)?
            }
            Some(HAAR_DETAIL_PROBE_OBJECTIVE_SIDECAR_SCHEMA) => {
                let legacy: HaarDetailProbeCheckpointMetaV3 = SidecarEnvelope::decode_slice(
                    &bytes,
                    HAAR_DETAIL_PROBE_OBJECTIVE_SIDECAR_SCHEMA,
                )?;
                legacy.migrate()?
            }
            Some(HAAR_DETAIL_PROBE_LEGACY_SIDECAR_SCHEMA) => {
                let legacy: HaarDetailProbeCheckpointMetaV2 =
                    SidecarEnvelope::decode_slice(&bytes, HAAR_DETAIL_PROBE_LEGACY_SIDECAR_SCHEMA)?;
                legacy.migrate()?
            }
            Some(found) => {
                return Err(Error::Checkpoint(format!(
                    "Haar detail probe sidecar schema {found} is unsupported; expected {HAAR_DETAIL_PROBE_LEGACY_SIDECAR_SCHEMA}, {HAAR_DETAIL_PROBE_OBJECTIVE_SIDECAR_SCHEMA}, or {HAAR_DETAIL_PROBE_SIDECAR_SCHEMA}"
                )));
            }
            None => {
                return Err(Error::Checkpoint(format!(
                    "Haar detail probe sidecar carries no schema version (expected {HAAR_DETAIL_PROBE_LEGACY_SIDECAR_SCHEMA}, {HAAR_DETAIL_PROBE_OBJECTIVE_SIDECAR_SCHEMA}, or {HAAR_DETAIL_PROBE_SIDECAR_SCHEMA})"
                )));
            }
        };
        meta.validate()?;
        Ok(meta)
    }

    /// Verify the source directory still contains the exact carrier checkpoint.
    pub fn verify_source_checkpoint(&self, source_dir: impl AsRef<Path>) -> Result<()> {
        let source_dir = source_dir.as_ref();
        let current = VaeCheckpointMeta::load_from_dir(source_dir)?;
        self.source.verify_vae_metadata(&current)?;
        let current_weights = current.provenance.weights_fingerprint(source_dir)?;
        self.source.verify_loaded_vae(&current, current_weights)
    }
}

/// Reload a trained probe after validating recipe and normalization binding.
pub fn load_haar_detail_probe(
    dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    device: &Device,
) -> Result<(HaarDetailProbeCheckpointMeta, HaarDetailProbe)> {
    let (meta, probe, _) =
        load_haar_detail_probe_with_weights_fingerprint(dir, expected_recipe, device)?;
    Ok((meta, probe))
}

/// Reload a probe and fingerprint the exact weights bytes used for that instance.
pub fn load_haar_detail_probe_with_weights_fingerprint(
    dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    device: &Device,
) -> Result<(HaarDetailProbeCheckpointMeta, HaarDetailProbe, Fingerprint)> {
    let dir = dir.as_ref();
    let meta = HaarDetailProbeCheckpointMeta::load_from_dir(dir)?;
    meta.provenance.verify_recipe(expected_recipe)?;
    let skeleton = meta
        .config
        .try_init(meta.normalization.fingerprint(), device)?;
    let weights = meta.provenance.resolve_weights(dir)?;
    let bytes = helena_io::read_bounded(weights, MAX_WEIGHTS_BYTES).map_err(io_err)?;
    let weights_fingerprint: Fingerprint = helena::provenance::sha256_hex(&bytes).parse()?;
    let probe = load_declared_weights_from_bytes(skeleton, &bytes)?;
    Ok((meta, probe, weights_fingerprint))
}
