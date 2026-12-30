use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};

use burn::prelude::*;
use helena::{
    Error, Fingerprint, RecipeFingerprint, Result, SchemaVersion, SidecarEnvelope, TimeBase,
};
use helena_io::{AnchoredDir, AtomicWriteError, IoError, OwnerExclusiveDir};
use serde::{Deserialize, Serialize};

use crate::checkpoint::{CheckpointMeta, MAX_SIDECAR_BYTES, io_err};
use crate::weights::{WeightParseLimits, encode, load_parsed_weights, parse_weights};

use super::model::expected_param_shapes;
use super::{TemporalPrior, TemporalPriorConfig};

/// Filename of the temporal-prior metadata sidecar inside a checkpoint directory.
pub const TEMPORAL_PRIOR_META_FILE: &str = "temporal-prior-checkpoint.json";

/// Schema version stamped on temporal-prior checkpoint sidecars.
pub const TEMPORAL_PRIOR_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(1);

const WEIGHTS_PREFIX: &str = "temporal-prior-weights";
const MAX_PRIOR_WEIGHTS_ENVELOPE_BYTES: usize = 64 << 10;
const MAX_PRIOR_WEIGHT_RANK: usize = 3;

/// Metadata sidecar binding a saved [`TemporalPrior`] to its exact frozen VAE
/// codec artifact, latent clock, weights digest, and recipe fingerprint.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TemporalPriorCheckpointMeta {
    pub provenance: CheckpointMeta,
    pub weights_fingerprint: Fingerprint,
    pub codec_artifact_fingerprint: Fingerprint,
    pub time_base: TimeBase,
    pub config: TemporalPriorConfig,
}

impl TemporalPriorCheckpointMeta {
    pub fn validate(&self) -> Result<()> {
        self.provenance.validate()?;
        self.config.validate()
    }

    fn encode_bounded_envelope(&self) -> Result<Vec<u8>> {
        self.validate()?;
        if self.provenance.run_id.len() as u64 > MAX_SIDECAR_BYTES {
            return Err(Error::Checkpoint(format!(
                "temporal prior run_id is {} bytes, exceeding sidecar maximum {MAX_SIDECAR_BYTES}",
                self.provenance.run_id.len()
            )));
        }
        let bytes = SidecarEnvelope::encode(TEMPORAL_PRIOR_SIDECAR_SCHEMA, self)?;
        if bytes.len() as u64 > MAX_SIDECAR_BYTES {
            return Err(Error::Checkpoint(format!(
                "temporal prior checkpoint sidecar is {} bytes, exceeding maximum {MAX_SIDECAR_BYTES}",
                bytes.len()
            )));
        }
        Ok(bytes)
    }

    /// Atomically write this sidecar inside its versioned [`SidecarEnvelope`].
    pub fn save(&self, path: impl AsRef<Path>) -> Result<()> {
        let bytes = self.encode_bounded_envelope()?;
        helena_io::write_atomic(path, |f| f.write_all(&bytes)).map_err(io_err)
    }

    /// Bounded, symlink-safe load of [`TEMPORAL_PRIOR_META_FILE`] from `dir`.
    pub fn load_from_dir(dir: impl AsRef<Path>) -> Result<Self> {
        let dir = dir.as_ref();
        validate_checkpoint_dir_path(dir)?;
        let anchored = open_anchored(dir)?;
        Self::load_from_anchored(&anchored)
    }

    fn load_from_anchored(dir: &AnchoredDir) -> Result<Self> {
        let bytes = dir
            .read_bounded(TEMPORAL_PRIOR_META_FILE, MAX_SIDECAR_BYTES)
            .map_err(dir_io_err)?;
        let meta: Self = SidecarEnvelope::decode_slice(&bytes, TEMPORAL_PRIOR_SIDECAR_SCHEMA)?;
        meta.validate()?;
        Ok(meta)
    }
}

/// Save a [`TemporalPrior`] content-addressed weights blob first, sync the
/// directory, then publish its versioned sidecar atomically through one held
/// owner-exclusive directory descriptor.
///
/// Missing destination directories are created with owner-only permissions
/// (`0700` on Unix) so publication succeeds under permissive process umasks.
/// Fails closed before creating directories or writing files if `dir` has a
/// trailing separator, terminal `.`/`..` component, or is a symlink; if `run_id`
/// is empty; if the sidecar exceeds [`MAX_SIDECAR_BYTES`]; if parameter shapes
/// or runtime `F32` dtype disagree with `config`; or if any weight is non-finite.
/// Note that a final post-rename directory `sync()` failure can occur after the
/// new sidecar entry is already visible.
pub fn save_temporal_prior(
    dir: impl AsRef<Path>,
    prior: &TemporalPrior,
    run_id: impl Into<String>,
    step: u64,
    recipe: RecipeFingerprint,
    codec_artifact_fingerprint: Fingerprint,
    time_base: TimeBase,
) -> Result<TemporalPriorCheckpointMeta> {
    save_temporal_prior_with_hook(
        dir.as_ref(),
        prior,
        run_id.into(),
        step,
        recipe,
        codec_artifact_fingerprint,
        time_base,
        || {},
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn save_temporal_prior_with_hook(
    dir: &Path,
    prior: &TemporalPrior,
    run_id: String,
    step: u64,
    recipe: RecipeFingerprint,
    codec_artifact_fingerprint: Fingerprint,
    time_base: TimeBase,
    after_weights_commit: impl FnOnce(),
) -> Result<TemporalPriorCheckpointMeta> {
    require_anchored_filesystem_capabilities()?;
    validate_checkpoint_dir_path(dir)?;
    if run_id.len() as u64 > MAX_SIDECAR_BYTES {
        return Err(Error::Checkpoint(format!(
            "temporal prior run_id is {} bytes, exceeding sidecar maximum {MAX_SIDECAR_BYTES}",
            run_id.len()
        )));
    }
    prior.config().validate()?;
    prior.ensure_streaming_f32_dtype()?;
    prior.ensure_param_shapes_match_config()?;

    // `encode` runs `WeightCollector`, which rejects non-float parameters and
    // non-finite scalars in a single pass while producing the keyed blob.
    let blob = encode(prior)?;
    let digest = helena::provenance::sha256_hex(&blob);
    let weights_fingerprint: Fingerprint = digest.parse()?;
    let hex = digest
        .strip_prefix("sha256:")
        .expect("sha256_hex uses its stable algorithm prefix");
    let final_name = format!("{WEIGHTS_PREFIX}-{step}-{hex}.helw");

    let meta = TemporalPriorCheckpointMeta {
        provenance: CheckpointMeta::new(run_id, step, recipe, PathBuf::from(&final_name))?,
        weights_fingerprint,
        codec_artifact_fingerprint,
        time_base,
        config: prior.config().clone(),
    };
    let sidecar_bytes = meta.encode_bounded_envelope()?;

    create_owner_only_dir_all(dir)?;
    // Hold one verified owner-exclusive directory descriptor across both writes
    // so concurrent rename/replacement of `dir` cannot split weights and sidecar.
    let dir_cap = OwnerExclusiveDir::open(dir).map_err(dir_io_err)?;
    match dir_cap.write_new_atomic(&final_name, |f| f.write_all(&blob)) {
        Ok(()) => {}
        Err(AtomicWriteError::Storage(IoError::Io(ref err)))
            if err.kind() == std::io::ErrorKind::AlreadyExists =>
        {
            // Verify and fsync the existing regular weights file through one
            // anchored handle so reused content-addressed blobs are durable
            // before sidecar publication. Reject non-regular entries before
            // reading any bytes so FIFOs or directories cannot be consumed.
            let mut file = dir_cap
                .as_anchored()
                .open_file(&final_name)
                .map_err(dir_io_err)?;
            if !file.metadata()?.is_file() {
                return Err(Error::Checkpoint(format!(
                    "existing weights destination {final_name:?} is not a regular file"
                )));
            }
            let mut existing = Vec::new();
            let cap = (blob.len() as u64).saturating_add(1);
            std::io::Read::by_ref(&mut file)
                .take(cap)
                .read_to_end(&mut existing)?;
            let existing_fp: Fingerprint = helena::provenance::sha256_hex(&existing).parse()?;
            if existing_fp != weights_fingerprint {
                return Err(Error::Checkpoint(format!(
                    "existing weights file {final_name:?} digest {existing_fp} disagrees with staged {weights_fingerprint}"
                )));
            }
            file.sync_all()?;
        }
        Err(err) => return Err(atomic_write_err(err)),
    }
    dir_cap.sync().map_err(dir_io_err)?;
    after_weights_commit();
    dir_cap
        .write_replace_atomic(TEMPORAL_PRIOR_META_FILE, |f| f.write_all(&sidecar_bytes))
        .map_err(atomic_write_err)?;
    dir_cap.sync().map_err(dir_io_err)?;
    Ok(meta)
}

fn require_anchored_filesystem_capabilities() -> Result<()> {
    #[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
    {
        Ok(())
    }
    #[cfg(not(any(target_os = "macos", target_os = "android", target_os = "linux")))]
    {
        Err(Error::Unsupported(
            "temporal prior checkpoints require descriptor-relative directory capabilities on macOS, Linux, or Android"
                .to_owned(),
        ))
    }
}

fn create_owner_only_dir_all(dir: &Path) -> Result<()> {
    let mut builder = std::fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt as _;
        builder.mode(0o700);
    }
    builder.create(dir)?;
    Ok(())
}

/// Rehydrate a [`TemporalPrior`] from `dir`, verifying runtime `F32` device
/// default, directory path policy, schema version, recipe, frozen VAE codec
/// binding, latent clock, exact expected [`TemporalPriorConfig`], bounded
/// weights size, SHA-256 weights digest, and exact finite parameter inventory
/// before allocating model parameters.
pub fn load_temporal_prior(
    dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    expected_codec_artifact: &Fingerprint,
    expected_time_base: TimeBase,
    expected_config: &TemporalPriorConfig,
    device: &Device,
) -> Result<(TemporalPriorCheckpointMeta, TemporalPrior, Fingerprint)> {
    let default_dt = Tensor::<1>::zeros([1], device).dtype();
    if default_dt != burn::tensor::DType::F32 {
        return Err(Error::Checkpoint(format!(
            "temporal prior checkpoint reload requires F32 device default dtype, got {default_dt:?}"
        )));
    }
    expected_config.validate()?;
    let dir = dir.as_ref();
    validate_checkpoint_dir_path(dir)?;
    let anchored = open_anchored(dir)?;
    let meta = TemporalPriorCheckpointMeta::load_from_anchored(&anchored)?;
    meta.provenance.verify_recipe(expected_recipe)?;
    if &meta.codec_artifact_fingerprint != expected_codec_artifact {
        return Err(Error::Checkpoint(format!(
            "temporal prior codec binding mismatch: expected {expected_codec_artifact}, got {}",
            meta.codec_artifact_fingerprint
        )));
    }
    helena::time::require_same_clock(expected_time_base, meta.time_base)?;
    if &meta.config != expected_config {
        return Err(Error::Checkpoint(
            "temporal prior sidecar config does not match expected architecture or bounds".into(),
        ));
    }
    let expected_shapes = expected_param_shapes(&meta.config)?;
    let expected_elements = meta.config.parameter_elements()?;
    let expected_bytes = expected_elements
        .checked_mul(size_of::<f32>())
        .ok_or_else(|| Error::Checkpoint("temporal prior parameter byte count overflow".into()))?;
    let max_bytes = u64::try_from(
        expected_bytes
            .checked_add(MAX_PRIOR_WEIGHTS_ENVELOPE_BYTES)
            .ok_or_else(|| {
                Error::Checkpoint("temporal prior weights byte limit overflow".into())
            })?,
    )
    .map_err(|_| Error::Checkpoint("temporal prior weights byte limit overflows u64".into()))?;
    let weights_name = meta.provenance.validated_weights_name()?;
    let bytes = anchored
        .read_bounded(weights_name, max_bytes)
        .map_err(dir_io_err)?;
    if bytes.len() < expected_bytes {
        return Err(Error::Checkpoint(format!(
            "temporal prior weights contain {} bytes, fewer than required {expected_bytes}",
            bytes.len()
        )));
    }
    let weights_fp: Fingerprint = helena::provenance::sha256_hex(&bytes).parse()?;
    if weights_fp != meta.weights_fingerprint {
        return Err(Error::Checkpoint(format!(
            "temporal prior weights fingerprint mismatch: sidecar recorded {}, disk has {weights_fp}",
            meta.weights_fingerprint
        )));
    }
    let parsed = parse_weights(
        &bytes,
        WeightParseLimits::new(
            expected_shapes.len(),
            MAX_PRIOR_WEIGHT_RANK,
            expected_elements,
        ),
    )?;
    parsed.validate_exact_inventory(&expected_shapes)?;
    let skeleton = TemporalPrior::try_init(meta.config.clone(), device)?;
    let prior = load_parsed_weights(skeleton, parsed)?;
    Ok((meta, prior, weights_fp))
}

fn open_anchored(dir: &Path) -> Result<AnchoredDir> {
    AnchoredDir::open(dir).map_err(dir_io_err)
}

fn dir_io_err(err: IoError) -> Error {
    match err {
        IoError::Io(io) if io.kind() == std::io::ErrorKind::Unsupported => {
            Error::Unsupported(io.to_string())
        }
        other => io_err(other),
    }
}

fn atomic_write_err(err: AtomicWriteError<std::io::Error>) -> Error {
    match err {
        AtomicWriteError::Storage(io) => dir_io_err(io),
        AtomicWriteError::Writer(io) => Error::Io(io),
    }
}

fn validate_checkpoint_dir_path(dir: &Path) -> Result<()> {
    let raw = dir.as_os_str().as_encoded_bytes();
    if raw.is_empty() {
        return Err(Error::Checkpoint(
            "temporal prior checkpoint directory path must not be empty".into(),
        ));
    }
    let ends_with_sep = raw.ends_with(b"/") || (cfg!(windows) && raw.ends_with(b"\\"));
    if ends_with_sep && raw.len() > 1 {
        return Err(Error::Checkpoint(
            "temporal prior checkpoint directory must not end with a trailing path separator"
                .into(),
        ));
    }
    if raw == b"."
        || raw == b".."
        || raw.ends_with(b"/.")
        || raw.ends_with(b"/..")
        || (cfg!(windows) && (raw.ends_with(b"\\.") || raw.ends_with(b"\\..")))
    {
        return Err(Error::Checkpoint(
            "temporal prior checkpoint directory must not end with '.' or '..'".into(),
        ));
    }
    match std::fs::symlink_metadata(dir) {
        Ok(meta) if meta.file_type().is_symlink() => Err(Error::Checkpoint(
            "temporal prior checkpoint directory must not be a symlink".into(),
        )),
        Ok(meta) if !meta.is_dir() => Err(Error::Checkpoint(
            "temporal prior checkpoint path exists and is not a directory".into(),
        )),
        Ok(_) => Ok(()),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(err) => Err(Error::Io(err)),
    }
}
