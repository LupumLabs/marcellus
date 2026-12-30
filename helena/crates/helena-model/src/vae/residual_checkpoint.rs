use burn::tensor::Device;
use std::io::Write as _;
use std::path::Path;

use helena::{Error, Fingerprint, RecipeFingerprint, Result, SchemaVersion, SidecarEnvelope};
use serde::{Deserialize, Serialize};

use crate::checkpoint::{
    CheckpointMeta, MAX_SIDECAR_BYTES, io_err, stage_weights_content_addressed,
};
use crate::weights::load_declared_weights;

use super::{CausalResidualDecoder, CausalResidualDecoderConfig, VaeCheckpointMeta};

/// Filename of the frozen residual-probe sidecar.
pub const RESIDUAL_PROBE_META_FILE: &str = "residual-probe-checkpoint.json";

/// Schema for independently owned residual-probe checkpoints.
pub const RESIDUAL_PROBE_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(1);

/// A residual decoder plus the exact frozen VAE checkpoint that defined its targets.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ResidualProbeCheckpointMeta {
    /// Probe run, step, recipe, and weights-blob provenance.
    pub provenance: CheckpointMeta,
    /// Full residual-decoder topology used to rebuild the learned module.
    pub config: CausalResidualDecoderConfig,
    /// Frozen source checkpoint whose posterior means and carrier renders defined the corpus.
    pub source_vae: VaeCheckpointMeta,
    /// Digest of the exact source weights bytes loaded while freezing the corpus.
    pub source_weights: Fingerprint,
}

impl ResidualProbeCheckpointMeta {
    /// Validate the probe/source composition and mint its sidecar metadata.
    pub fn new(
        provenance: CheckpointMeta,
        config: CausalResidualDecoderConfig,
        source_vae: VaeCheckpointMeta,
        source_weights: Fingerprint,
    ) -> Result<Self> {
        Self::validate_composition(&config, &source_vae)?;
        Ok(Self {
            provenance,
            config,
            source_vae,
            source_weights,
        })
    }

    /// Validate latent width, waveform channels, and latent-to-audio clock identity.
    pub fn validate_composition(
        config: &CausalResidualDecoderConfig,
        source_vae: &VaeCheckpointMeta,
    ) -> Result<()> {
        config.validate()?;
        source_vae.config.validate()?;
        let source = &source_vae.config;
        if config.latent_dim != source.encoder.latent_dim {
            return Err(Error::shape(
                vec![source.encoder.latent_dim],
                vec![config.latent_dim],
            ));
        }
        if config.channels != source.synth.channels {
            return Err(Error::shape(
                vec![source.synth.channels],
                vec![config.channels],
            ));
        }
        let source_samples_per_latent = source.encoder.total_stride();
        let probe_samples_per_latent = config.samples_out(1);
        if probe_samples_per_latent != source_samples_per_latent {
            return Err(Error::shape(
                vec![source_samples_per_latent],
                vec![probe_samples_per_latent],
            ));
        }
        Ok(())
    }

    /// Stage decoder weights, then atomically publish the sidecar as the commit point.
    pub fn save_decoder(
        dir: impl AsRef<Path>,
        decoder: &CausalResidualDecoder,
        source_vae: VaeCheckpointMeta,
        source_weights: Fingerprint,
        run_id: impl Into<String>,
        step: u64,
        recipe: RecipeFingerprint,
    ) -> Result<Self> {
        let dir = dir.as_ref();
        Self::validate_composition(decoder.config(), &source_vae)?;
        std::fs::create_dir_all(dir)?;
        let weights_file =
            stage_weights_content_addressed(dir, decoder, step, "residual-probe-weights")?;
        let provenance = CheckpointMeta::new(run_id, step, recipe, weights_file)?;
        let meta = Self {
            provenance,
            config: decoder.config().clone(),
            source_vae,
            source_weights,
        };
        meta.save(dir.join(RESIDUAL_PROBE_META_FILE))?;
        Ok(meta)
    }

    /// Atomically write the versioned residual-probe sidecar.
    pub fn save(&self, path: impl AsRef<Path>) -> Result<()> {
        Self::new(
            self.provenance.clone(),
            self.config.clone(),
            self.source_vae.clone(),
            self.source_weights,
        )?;
        let bytes = SidecarEnvelope::encode(RESIDUAL_PROBE_SIDECAR_SCHEMA, self)?;
        helena_io::write_atomic(path, |file| file.write_all(&bytes)).map_err(io_err)
    }

    /// Load and validate a residual-probe sidecar from its checkpoint directory.
    pub fn load_from_dir(dir: impl AsRef<Path>) -> Result<Self> {
        let path = dir.as_ref().join(RESIDUAL_PROBE_META_FILE);
        let bytes = helena_io::read_bounded(path, MAX_SIDECAR_BYTES).map_err(io_err)?;
        let meta: Self = SidecarEnvelope::decode_slice(&bytes, RESIDUAL_PROBE_SIDECAR_SCHEMA)?;
        Self::new(
            meta.provenance,
            meta.config,
            meta.source_vae,
            meta.source_weights,
        )
    }

    /// Verify that a source directory still contains the exact VAE used to freeze the corpus.
    pub fn verify_source_checkpoint(&self, source_dir: impl AsRef<Path>) -> Result<()> {
        let source_dir = source_dir.as_ref();
        let current = VaeCheckpointMeta::load_from_dir(source_dir)?;
        if serde_json::to_value(&current)? != serde_json::to_value(&self.source_vae)? {
            return Err(Error::Checkpoint(
                "residual probe source VAE metadata no longer matches".to_owned(),
            ));
        }
        let current_weights = current.provenance.weights_fingerprint(source_dir)?;
        if current_weights != self.source_weights {
            return Err(Error::Checkpoint(format!(
                "residual probe source weights {current_weights} do not match frozen weights {}",
                self.source_weights
            )));
        }
        Ok(())
    }
}

/// Rehydrate a trained residual decoder after verifying its probe recipe.
pub fn load_residual_probe(
    dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    device: &Device,
) -> Result<(ResidualProbeCheckpointMeta, CausalResidualDecoder)> {
    let dir = dir.as_ref();
    let meta = ResidualProbeCheckpointMeta::load_from_dir(dir)?;
    meta.provenance.verify_recipe(expected_recipe)?;
    meta.config.validate_checkpoint_capacity()?;
    let skeleton = meta.config.try_init(device)?;
    let weights = meta.provenance.resolve_weights(dir)?;
    let decoder = load_declared_weights(skeleton, weights)?;
    Ok((meta, decoder))
}
