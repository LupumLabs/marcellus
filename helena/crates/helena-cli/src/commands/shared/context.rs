use std::path::{Path, PathBuf};

use helena::{
    Clocked, ConfigFingerprint, Error, ExperimentSpec, RecipeFingerprint, Result, TimeBase,
};
use helena_data::manifest::load_manifest;
use helena_data::{BuiltinCodec, BuiltinEncoder};

use super::{load_spec, resolve_config_relative};

/// Validated config, manifest, codecs, and provenance shared by data-backed commands.
pub(in crate::commands) struct ResolvedContext {
    /// The validated experiment spec.
    pub(in crate::commands) spec: ExperimentSpec,
    /// The validated dataset manifest.
    pub(in crate::commands) manifest: helena::Manifest,
    /// Root used to resolve manifest item paths.
    pub(in crate::commands) root: PathBuf,
    /// Analytic baseline codec built from `audio_codec`.
    pub(in crate::commands) codec: BuiltinCodec,
    /// Source-data encoder built from `data_encoder`.
    pub(in crate::commands) encoder: BuiltinEncoder,
    /// Full-config provenance fingerprint.
    pub(in crate::commands) config_fingerprint: ConfigFingerprint,
    /// Recipe fingerprint that gates checkpoint reload.
    pub(in crate::commands) recipe_fingerprint: RecipeFingerprint,
}

impl ResolvedContext {
    /// Load, validate, and cross-check the config + manifest.
    pub(in crate::commands) fn load(
        config_path: &Path,
        manifest_arg: Option<&Path>,
        root_arg: Option<&Path>,
    ) -> Result<Self> {
        let spec = load_spec(config_path)?;
        let manifest_path = manifest_arg.map(PathBuf::from).unwrap_or_else(|| {
            resolve_config_relative(config_path, Path::new(spec.source_data().path()))
        });
        let manifest = load_manifest(&manifest_path)?.validate()?;

        if manifest.source_type() != spec.source_data().kind() {
            return Err(Error::validation(format!(
                "manifest source_type {} does not match config source_data.type {}",
                manifest.source_type(),
                spec.source_data().kind()
            )));
        }
        if manifest.sample_rate() != spec.sample_rate() {
            return Err(Error::validation(format!(
                "manifest sample_rate {} does not match config sample_rate {}",
                manifest.sample_rate().get(),
                spec.sample_rate().get()
            )));
        }

        let root = root_arg.map(PathBuf::from).unwrap_or_else(|| {
            manifest_path
                .parent()
                .unwrap_or(Path::new("."))
                .to_path_buf()
        });

        let codec = BuiltinCodec::from_config(spec.audio_codec(), spec.sample_rate())?;
        let encoder = BuiltinEncoder::from_config(spec.data_encoder())?;
        let config_fingerprint = spec.config_fingerprint()?;
        let recipe_fingerprint = spec.recipe_fingerprint()?;

        Ok(Self {
            spec,
            manifest,
            root,
            codec,
            encoder,
            config_fingerprint,
            recipe_fingerprint,
        })
    }

    /// Declared conditioning width used by generator `cond_dim`.
    pub(in crate::commands) fn cond_dim(&self) -> usize {
        self.spec.data_encoder().latent_dim().get()
    }

    /// Codec latent clock the generator must emit at.
    pub(in crate::commands) fn time_base(&self) -> TimeBase {
        self.codec.time_base()
    }
}
