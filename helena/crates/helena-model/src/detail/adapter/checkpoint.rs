use burn::tensor::Device;
use std::io::Write as _;
use std::path::Path;

use helena::{
    ChannelLayout, Error, Fingerprint, RecipeFingerprint, Result, SchemaVersion, SidecarEnvelope,
};
use serde::{Deserialize, Serialize};

use crate::checkpoint::{
    CheckpointMeta, MAX_SIDECAR_BYTES, MAX_WEIGHTS_BYTES, io_err, stage_weights_content_addressed,
};
use crate::detail::HaarDetailProbeCheckpointMeta;
use crate::detail::checkpoint::HaarDetailProbeCheckpointMetaV2;
use crate::vae::VaeCheckpointMeta;
use crate::weights::load_declared_weights_from_bytes;

use super::{
    DETAIL_ADAPTER_INPUT_STRIDE, HaarDetailAdapter, HaarDetailAdapterConfig,
    HaarDetailAdapterInputPath,
};

/// Filename of the latent-to-Haar adapter sidecar.
pub const HAAR_DETAIL_ADAPTER_META_FILE: &str = "haar-detail-adapter-checkpoint.json";

/// Schema for latent-to-Haar adapter checkpoints.
pub const HAAR_DETAIL_ADAPTER_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(3);
const HAAR_DETAIL_ADAPTER_LEGACY_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(2);

/// Frozen teacher composition used to mint adapter inputs and targets.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(try_from = "HaarDetailAdapterSourceWire")]
pub struct HaarDetailAdapterSource {
    probe: HaarDetailProbeCheckpointMeta,
    probe_weights: Fingerprint,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HaarDetailAdapterSourceWire {
    probe: HaarDetailProbeCheckpointMeta,
    probe_weights: Fingerprint,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HaarDetailAdapterSourceV2 {
    probe: HaarDetailProbeCheckpointMetaV2,
    probe_weights: Fingerprint,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HaarDetailAdapterCheckpointMetaV2 {
    provenance: CheckpointMeta,
    config: HaarDetailAdapterConfig,
    source: HaarDetailAdapterSourceV2,
}

impl HaarDetailAdapterCheckpointMetaV2 {
    fn migrate(self) -> Result<HaarDetailAdapterCheckpointMeta> {
        let source =
            HaarDetailAdapterSource::new(self.source.probe.migrate()?, self.source.probe_weights)?;
        HaarDetailAdapterCheckpointMeta::new(self.provenance, self.config, source)
    }
}

impl HaarDetailAdapterSource {
    /// Bind the accepted Haar teacher metadata to the exact teacher weights.
    pub fn new(probe: HaarDetailProbeCheckpointMeta, probe_weights: Fingerprint) -> Result<Self> {
        let source = Self {
            probe,
            probe_weights,
        };
        source.validate()?;
        Ok(source)
    }

    fn validate(&self) -> Result<()> {
        self.probe.validate()?;
        if self.probe.config != crate::detail::HaarDetailProbeConfig::two_channel_v1() {
            return Err(Error::validation(
                "detail adapter source requires the two_channel_v1 Haar teacher topology",
            ));
        }
        let vae = self.probe.source.vae();
        if vae.config.encoder.total_stride() != DETAIL_ADAPTER_INPUT_STRIDE {
            return Err(Error::validation(format!(
                "detail adapter source VAE stride {} does not match required stride {DETAIL_ADAPTER_INPUT_STRIDE}",
                vae.config.encoder.total_stride()
            )));
        }
        let layout = ChannelLayout::from_channels(vae.config.synth.channels)?;
        if vae.config.encoder.in_channels != layout.channels() {
            return Err(Error::validation(format!(
                "detail adapter source VAE encoder has {} channels but synthesis uses {}",
                vae.config.encoder.in_channels,
                layout.channels()
            )));
        }
        Ok(())
    }

    fn validate_adapter(&self, config: &HaarDetailAdapterConfig) -> Result<()> {
        self.validate()?;
        config.validate()?;
        let source_latent_dim = self.probe.source.vae().config.encoder.latent_dim;
        if config.latent_dim() != source_latent_dim {
            return Err(Error::validation(format!(
                "detail adapter latent width {} does not match source VAE latent width {source_latent_dim}",
                config.latent_dim()
            )));
        }
        Ok(())
    }

    /// Exact accepted Haar checkpoint, including its frozen source VAE identity.
    pub const fn probe(&self) -> &HaarDetailProbeCheckpointMeta {
        &self.probe
    }

    /// Digest of the exact Haar teacher weights used to mint targets.
    pub const fn probe_weights(&self) -> Fingerprint {
        self.probe_weights
    }

    /// Adapter topology implied by the frozen source VAE.
    pub fn adapter_config(&self) -> HaarDetailAdapterConfig {
        self.adapter_config_with_input_path(HaarDetailAdapterInputPath::LatentOnly)
    }

    /// Adapter topology implied by the source plus one explicit input path.
    pub fn adapter_config_with_input_path(
        &self,
        input_path: HaarDetailAdapterInputPath,
    ) -> HaarDetailAdapterConfig {
        let vae = self.probe.source.vae();
        let layout = ChannelLayout::from_channels(vae.config.synth.channels)
            .expect("validated adapter source has a supported channel layout");
        HaarDetailAdapterConfig::new(vae.config.encoder.latent_dim, layout)
            .with_input_path(input_path)
    }

    /// Verify both frozen checkpoints and their exact weight blobs.
    pub fn verify_checkpoints(
        &self,
        vae_dir: impl AsRef<Path>,
        probe_dir: impl AsRef<Path>,
    ) -> Result<()> {
        let vae_dir = vae_dir.as_ref();
        let vae = VaeCheckpointMeta::load_from_dir(vae_dir)?;
        let vae_weights = vae.provenance.weights_fingerprint(vae_dir)?;
        let probe_dir = probe_dir.as_ref();
        let probe = HaarDetailProbeCheckpointMeta::load_from_dir(probe_dir)?;
        let probe_weights = probe.provenance.weights_fingerprint(probe_dir)?;
        self.verify_loaded_sources(&vae, vae_weights, &probe, probe_weights)
    }

    /// Verify metadata and exact bytes loaded for both frozen capabilities.
    pub fn verify_loaded_sources(
        &self,
        vae: &VaeCheckpointMeta,
        vae_weights: Fingerprint,
        probe: &HaarDetailProbeCheckpointMeta,
        probe_weights: Fingerprint,
    ) -> Result<()> {
        self.probe.source.verify_loaded_vae(vae, vae_weights)?;
        if serde_json::to_value(probe)? != serde_json::to_value(&self.probe)? {
            return Err(Error::Checkpoint(
                "detail adapter Haar teacher metadata no longer matches".to_owned(),
            ));
        }
        if probe_weights != self.probe_weights {
            return Err(Error::Checkpoint(format!(
                "detail adapter Haar teacher weights {probe_weights} do not match frozen weights {}",
                self.probe_weights
            )));
        }
        Ok(())
    }
}

impl TryFrom<HaarDetailAdapterSourceWire> for HaarDetailAdapterSource {
    type Error = Error;

    fn try_from(value: HaarDetailAdapterSourceWire) -> Result<Self> {
        Self::new(value.probe, value.probe_weights)
    }
}

/// A trained adapter bound to the exact VAE and Haar teacher that defined it.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HaarDetailAdapterCheckpointMeta {
    /// Adapter run, step, recipe, and weights-blob provenance.
    pub provenance: CheckpointMeta,
    /// Exact adapter topology.
    pub config: HaarDetailAdapterConfig,
    /// Authenticated frozen input and target capabilities.
    pub source: HaarDetailAdapterSource,
}

impl HaarDetailAdapterCheckpointMeta {
    /// Validate persisted composition invariants and mint metadata.
    pub fn new(
        provenance: CheckpointMeta,
        config: HaarDetailAdapterConfig,
        source: HaarDetailAdapterSource,
    ) -> Result<Self> {
        let meta = Self {
            provenance,
            config,
            source,
        };
        meta.validate()?;
        Ok(meta)
    }

    fn validate(&self) -> Result<()> {
        self.source.validate_adapter(&self.config)
    }

    /// Stage adapter weights, then publish the authenticated sidecar last.
    pub fn save_adapter(
        dir: impl AsRef<Path>,
        adapter: &HaarDetailAdapter,
        source: HaarDetailAdapterSource,
        run_id: impl Into<String>,
        step: u64,
        recipe: RecipeFingerprint,
    ) -> Result<Self> {
        source.validate_adapter(adapter.config())?;
        let expected_normalization = source.probe.normalization.fingerprint();
        if adapter.normalization() != expected_normalization {
            return Err(Error::validation(format!(
                "detail adapter normalization {} does not match Haar teacher {}",
                adapter.normalization(),
                expected_normalization
            )));
        }
        let dir = dir.as_ref();
        std::fs::create_dir_all(dir)?;
        let weights_file =
            stage_weights_content_addressed(dir, adapter, step, "haar-detail-adapter-weights")?;
        let provenance = CheckpointMeta::new(run_id, step, recipe, weights_file)?;
        let meta = Self::new(provenance, adapter.config().clone(), source)?;
        meta.save(dir.join(HAAR_DETAIL_ADAPTER_META_FILE))?;
        Ok(meta)
    }

    /// Atomically write the validated versioned sidecar.
    pub fn save(&self, path: impl AsRef<Path>) -> Result<()> {
        self.validate()?;
        let bytes = SidecarEnvelope::encode(HAAR_DETAIL_ADAPTER_SIDECAR_SCHEMA, self)?;
        helena_io::write_atomic(path, |file| file.write_all(&bytes)).map_err(io_err)
    }

    /// Load and validate a sidecar from its checkpoint directory.
    pub fn load_from_dir(dir: impl AsRef<Path>) -> Result<Self> {
        let path = dir.as_ref().join(HAAR_DETAIL_ADAPTER_META_FILE);
        let bytes = helena_io::read_bounded(path, MAX_SIDECAR_BYTES).map_err(io_err)?;
        #[derive(Deserialize)]
        struct VersionOnly {
            schema: Option<SchemaVersion>,
        }
        let version: VersionOnly = serde_json::from_slice(&bytes)?;
        let meta = match version.schema {
            Some(HAAR_DETAIL_ADAPTER_SIDECAR_SCHEMA) => {
                SidecarEnvelope::decode_slice(&bytes, HAAR_DETAIL_ADAPTER_SIDECAR_SCHEMA)?
            }
            Some(HAAR_DETAIL_ADAPTER_LEGACY_SIDECAR_SCHEMA) => {
                let legacy: HaarDetailAdapterCheckpointMetaV2 = SidecarEnvelope::decode_slice(
                    &bytes,
                    HAAR_DETAIL_ADAPTER_LEGACY_SIDECAR_SCHEMA,
                )?;
                legacy.migrate()?
            }
            Some(found) => {
                return Err(Error::Checkpoint(format!(
                    "Haar detail adapter sidecar schema {found} is unsupported; expected {HAAR_DETAIL_ADAPTER_LEGACY_SIDECAR_SCHEMA} or {HAAR_DETAIL_ADAPTER_SIDECAR_SCHEMA}"
                )));
            }
            None => {
                return Err(Error::Checkpoint(format!(
                    "Haar detail adapter sidecar carries no schema version (expected {HAAR_DETAIL_ADAPTER_LEGACY_SIDECAR_SCHEMA} or {HAAR_DETAIL_ADAPTER_SIDECAR_SCHEMA})"
                )));
            }
        };
        meta.validate()?;
        Ok(meta)
    }
}

/// Reload an adapter after validating recipe and frozen-source bindings.
pub fn load_haar_detail_adapter(
    dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    device: &Device,
) -> Result<(HaarDetailAdapterCheckpointMeta, HaarDetailAdapter)> {
    let (meta, adapter, _) =
        load_haar_detail_adapter_with_weights_fingerprint(dir, expected_recipe, device)?;
    Ok((meta, adapter))
}

/// Reload an adapter and fingerprint the exact weights bytes used for that instance.
pub fn load_haar_detail_adapter_with_weights_fingerprint(
    dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    device: &Device,
) -> Result<(
    HaarDetailAdapterCheckpointMeta,
    HaarDetailAdapter,
    Fingerprint,
)> {
    let dir = dir.as_ref();
    let meta = HaarDetailAdapterCheckpointMeta::load_from_dir(dir)?;
    meta.provenance.verify_recipe(expected_recipe)?;
    let skeleton = meta
        .config
        .try_init(meta.source.probe.normalization.fingerprint(), device)?;
    let weights = meta.provenance.resolve_weights(dir)?;
    let bytes = helena_io::read_bounded(weights, MAX_WEIGHTS_BYTES).map_err(io_err)?;
    let weights_fingerprint: Fingerprint = helena::provenance::sha256_hex(&bytes).parse()?;
    let adapter = load_declared_weights_from_bytes(skeleton, &bytes)?;
    Ok((meta, adapter, weights_fingerprint))
}
