use std::io::Write as _;
use std::path::{Path, PathBuf};

use helena::{Error, Fingerprint, RecipeFingerprint, Result, SchemaVersion, SidecarEnvelope};
use serde::{Deserialize, Serialize};

use crate::mlp::Mlp;

/// Filename of the baseline checkpoint metadata sidecar.
pub const META_FILE: &str = "checkpoint.json";

/// Upper bound on a JSON checkpoint sidecar's on-disk size (bounded reload read).
pub const MAX_SIDECAR_BYTES: u64 = 16 << 20;

/// Upper bound on a weights blob's on-disk size (bounded reload read). Model
/// checkpoints are dominated by the weights; a blob past this cap is refused at
/// the reload trust boundary before its payload is allocated.
pub const MAX_WEIGHTS_BYTES: u64 = 4 << 30;

/// Schema version stamped on every model checkpoint sidecar helena writes. Bumped
/// to `2` by the refoundation: pre-refoundation sidecars carried no version and
/// are explicitly *not* loadable. [`SidecarEnvelope::decode_slice`] rejects a
/// missing or mismatched version rather than back-filling defaults, so a version
/// mismatch is a named error, not a silent reinterpretation.
pub const SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(2);

/// Lift a rim [`helena_io::IoError`] into the workspace [`Error`].
///
/// A bounded-read over-cap becomes an [`Error::Checkpoint`] (a reload
/// trust-boundary rejection); a path-confinement failure likewise; the plain I/O
/// and JSON variants map to their natural counterparts.
pub(crate) fn io_err(err: helena_io::IoError) -> Error {
    match err {
        helena_io::IoError::Io(e) => Error::Io(e),
        helena_io::IoError::Json(e) => Error::Json(e),
        helena_io::IoError::TooLarge { limit, actual } => Error::Checkpoint(format!(
            "checkpoint file is {actual} bytes, exceeding the maximum of {limit}"
        )),
        helena_io::IoError::UnsafePath(msg) => Error::Checkpoint(format!("unsafe path: {msg}")),
        // `IoError` is non-exhaustive; a future rim variant still surfaces as a
        // named checkpoint error rather than being dropped.
        other => Error::Checkpoint(format!("checkpoint i/o error: {other}")),
    }
}

/// Shared run/step/recipe provenance for model checkpoints.
///
/// `recipe` is a typed [`RecipeFingerprint`] (not a bare hash string): reload
/// gates on [`RecipeFingerprint`] equality (A6), so "inference knobs never
/// invalidate trained weights" is enforced by the type of the field, not a
/// comment. The sidecar travels in a versioned [`SidecarEnvelope`]
/// ([`SIDECAR_SCHEMA`]).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "CheckpointMetaRepr")]
pub struct CheckpointMeta {
    /// Run identifier that produced the checkpoint.
    pub run_id: String,
    /// Training step recorded in the checkpoint.
    pub step: u64,
    /// Recipe fingerprint the checkpoint must reload against.
    pub recipe: RecipeFingerprint,
    /// Bare sibling filename of the weights blob.
    pub weights_file: PathBuf,
}

impl CheckpointMeta {
    /// Construct metadata for a weights blob beside the sidecar. Rejects a
    /// `weights_file` that is not a single relative filename (path confinement,
    /// via [`helena_io::lone_filename`]).
    pub fn new(
        run_id: impl Into<String>,
        step: u64,
        recipe: RecipeFingerprint,
        weights_file: impl Into<PathBuf>,
    ) -> Result<Self> {
        let run_id = run_id.into();
        let weights_file = weights_file.into();
        let metadata = Self {
            run_id,
            step,
            recipe,
            weights_file,
        };
        metadata.validate()?;
        Ok(metadata)
    }

    /// Validate checkpoint provenance after construction or mutation.
    pub fn validate(&self) -> Result<()> {
        if self.run_id.is_empty() {
            return Err(Error::Checkpoint(
                "checkpoint run_id must be non-empty".to_owned(),
            ));
        }
        require_lone_filename(&self.weights_file)
    }

    /// Save baseline MLP weights and publish `checkpoint.json` last.
    ///
    /// The commit ordering is load-bearing (A6/A7): the weights blob is fully
    /// staged and fsynced via [`helena_io::stage_sibling`] and committed *before*
    /// the sidecar that names it is written, so a reader that sees the sidecar
    /// always finds a complete blob beside it.
    pub fn save_model(
        dir: impl AsRef<Path>,
        model: &Mlp,
        run_id: impl Into<String>,
        step: u64,
        recipe: RecipeFingerprint,
    ) -> Result<Self> {
        model.validate_widths()?;
        model.materialize_checked()?;
        let dir = dir.as_ref();
        std::fs::create_dir_all(dir)?;
        let weights_file = stage_weights(dir, model, step)?;
        let meta = Self::new(run_id, step, recipe, weights_file)?;
        meta.save(dir.join(META_FILE))?;
        Ok(meta)
    }

    /// Atomically write this sidecar in its versioned [`SidecarEnvelope`].
    pub fn save(&self, path: impl AsRef<Path>) -> Result<()> {
        self.validate()?;
        let bytes = SidecarEnvelope::encode(SIDECAR_SCHEMA, self)?;
        helena_io::write_atomic(path, |file| file.write_all(&bytes)).map_err(io_err)
    }

    /// Load metadata from a specific sidecar path, demanding [`SIDECAR_SCHEMA`].
    ///
    /// A pre-refoundation sidecar (no schema, or a different one) is rejected with
    /// [`Error::Checkpoint`]. This is a sanctioned break, not a silent migration.
    pub fn load(path: impl AsRef<Path>) -> Result<Self> {
        let bytes = helena_io::read_bounded(path, MAX_SIDECAR_BYTES).map_err(io_err)?;
        let metadata: Self = SidecarEnvelope::decode_slice(&bytes, SIDECAR_SCHEMA)?;
        metadata.validate()?;
        Ok(metadata)
    }

    /// Load `checkpoint.json` from a checkpoint directory.
    pub fn load_from_dir(dir: impl AsRef<Path>) -> Result<Self> {
        Self::load(dir.as_ref().join(META_FILE))
    }

    /// Resolve the sibling weights blob, refusing a final-component symlink (path
    /// confinement, via [`helena_io::resolve_no_symlink`]).
    pub fn resolve_weights(&self, dir: impl AsRef<Path>) -> Result<PathBuf> {
        let name = self.validated_weights_name()?;
        helena_io::resolve_no_symlink(dir, name).map_err(io_err)
    }

    /// Return the weights filename after revalidating deserialized provenance.
    pub(crate) fn validated_weights_name(&self) -> Result<&str> {
        self.validate()?;
        Ok(self.weights_file.to_str().expect("validated UTF-8"))
    }

    /// Confirm this checkpoint matches the expected recipe fingerprint (A6).
    pub fn verify_recipe(&self, expected: &RecipeFingerprint) -> Result<()> {
        if &self.recipe != expected {
            return Err(Error::Checkpoint(format!(
                "checkpoint recipe {} does not match the expected {expected}",
                self.recipe
            )));
        }
        Ok(())
    }

    /// Fingerprint the bounded weights blob currently resolved by this provenance.
    pub fn weights_fingerprint(&self, dir: impl AsRef<Path>) -> Result<Fingerprint> {
        let path = self.resolve_weights(dir)?;
        let bytes = helena_io::read_bounded(path, MAX_WEIGHTS_BYTES).map_err(io_err)?;
        helena::provenance::sha256_hex(&bytes).parse()
    }
}

#[derive(Deserialize)]
struct CheckpointMetaRepr {
    run_id: String,
    step: u64,
    recipe: RecipeFingerprint,
    weights_file: PathBuf,
}

impl TryFrom<CheckpointMetaRepr> for CheckpointMeta {
    type Error = Error;

    fn try_from(value: CheckpointMetaRepr) -> Result<Self> {
        Self::new(value.run_id, value.step, value.recipe, value.weights_file)
    }
}

/// Stage a weights blob under a fresh sibling filename, committed before its
/// sidecar (via [`helena_io::stage_sibling`] / [`helena_io::StagedFile`]).
///
/// Returns the published bare filename to record in the sidecar. The staged temp
/// file is fsynced before commit and unlinked on any failure, so an abandoned
/// stage leaves no orphan.
pub fn stage_weights<M>(dir: &Path, module: &M, step: u64) -> Result<PathBuf>
where
    M: burn::module::Module,
{
    stage_weights_with_prefix(dir, module, step, "weights")
}

pub(crate) fn stage_weights_with_prefix<M>(
    dir: &Path,
    module: &M,
    step: u64,
    prefix: &str,
) -> Result<PathBuf>
where
    M: burn::module::Module,
{
    // Encode the keyed blob up front (a non-float parameter fails closed here),
    // then stage-and-commit it under a stable name so the blob is fsynced and
    // durable before its sidecar can point at it.
    let blob = crate::weights::encode(module)?;
    let final_name = format!("{prefix}-{step}.helw");
    let staged = helena_io::stage_sibling(dir, &format!("{prefix}-{step}-"), |file| {
        file.write_all(&blob)
    })
    .map_err(io_err)?;
    let published = staged.commit(&final_name).map_err(io_err)?;
    Ok(PathBuf::from(
        published
            .file_name()
            .expect("committed weights path has a filename"),
    ))
}

/// Publish weights under a content-addressed name so an existing sidecar's target
/// is never replaced before a successor sidecar commits.
pub fn stage_weights_content_addressed<M>(
    dir: &Path,
    module: &M,
    step: u64,
    prefix: &str,
) -> Result<PathBuf>
where
    M: burn::module::Module,
{
    let blob = crate::weights::encode(module)?;
    let digest = helena::provenance::sha256_hex(&blob);
    let hex = digest
        .strip_prefix("sha256:")
        .expect("sha256_hex uses its stable algorithm prefix");
    let final_name = format!("{prefix}-{step}-{hex}.helw");
    let staged = helena_io::stage_sibling(dir, &format!("{prefix}-{step}-"), |file| {
        file.write_all(&blob)
    })
    .map_err(io_err)?;
    let published = staged.commit(&final_name).map_err(io_err)?;
    Ok(PathBuf::from(
        published
            .file_name()
            .expect("committed weights path has a filename"),
    ))
}

/// Confirm `path` is a single relative filename (the sidecar's `weights_file`
/// confinement), mapping the rim guard's error into [`Error::Checkpoint`].
fn require_lone_filename(path: &Path) -> Result<()> {
    let name = path.to_str().ok_or_else(|| {
        Error::Checkpoint(format!(
            "checkpoint weights file {} is not valid UTF-8",
            path.display()
        ))
    })?;
    helena_io::lone_filename(name).map(|_| ()).map_err(io_err)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A test recipe fingerprint, minted through serde (the transparent `sha256:`
    /// form) so the test needs no full experiment spec to build one.
    fn recipe(hex: &str) -> RecipeFingerprint {
        serde_json::from_value(serde_json::json!(format!("sha256:{hex}"))).unwrap()
    }

    fn recipe_a() -> RecipeFingerprint {
        recipe(&"a".repeat(64))
    }

    #[test]
    fn new_rejects_escaping_weights_filename() {
        // Path confinement (via helena-io): the sidecar's `weights_file` must be a
        // single relative filename, never a separator/`..`/absolute path.
        assert!(CheckpointMeta::new("run", 0, recipe_a(), "sub/w.helw").is_err());
        assert!(CheckpointMeta::new("run", 0, recipe_a(), "../escape.helw").is_err());
        assert!(CheckpointMeta::new("run", 0, recipe_a(), "/etc/passwd").is_err());
        assert!(CheckpointMeta::new("run", 0, recipe_a(), "weights.helw").is_ok());
    }

    #[test]
    fn new_rejects_an_empty_run_id() {
        assert!(CheckpointMeta::new("", 0, recipe_a(), "weights.helw").is_err());
    }

    #[test]
    fn deserialization_rejects_an_empty_run_id() {
        let encoded = serde_json::json!({
            "run_id": "",
            "step": 0,
            "recipe": recipe_a(),
            "weights_file": "weights.helw",
        });

        assert!(serde_json::from_value::<CheckpointMeta>(encoded).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn resolve_weights_refuses_a_symlink() {
        // A sibling weights blob that is a symlink is refused rather than followed
        // outside the checkpoint directory (helena-io `resolve_no_symlink`).
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("real.helw");
        std::fs::write(&target, b"weights").unwrap();
        let link = dir.path().join("link.helw");
        std::os::unix::fs::symlink(&target, &link).unwrap();

        let meta = CheckpointMeta::new("run", 0, recipe_a(), "link.helw").unwrap();
        assert!(matches!(
            meta.resolve_weights(dir.path()),
            Err(Error::Checkpoint(_))
        ));
        // A regular sibling resolves to its joined path.
        let regular = CheckpointMeta::new("run", 0, recipe_a(), "real.helw").unwrap();
        assert_eq!(regular.resolve_weights(dir.path()).unwrap(), target);
    }

    #[test]
    fn load_rejects_oversized_sidecar() {
        // A sidecar past the byte cap is refused before its payload is allocated
        // (bounded read at the reload trust boundary).
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(META_FILE);
        std::fs::File::create(&path)
            .unwrap()
            .set_len(MAX_SIDECAR_BYTES + 1)
            .unwrap();
        assert!(matches!(
            CheckpointMeta::load(&path),
            Err(Error::Checkpoint(_))
        ));
    }

    #[test]
    fn load_rejects_unversioned_or_wrong_schema_sidecar() {
        // Pre-refoundation sidecars carried no schema version; the versioned
        // envelope names that as an error rather than back-filling defaults, so a
        // pre-refoundation checkpoint is explicitly not loadable.
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(META_FILE);

        let legacy = br#"{"run_id":"r","step":0,"recipe_hash":"deadbeef","weights_file":"w.helw"}"#;
        std::fs::write(&path, legacy).unwrap();
        assert!(matches!(
            CheckpointMeta::load(&path),
            Err(Error::Checkpoint(_))
        ));
    }

    #[test]
    fn round_trips_through_the_versioned_envelope() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(META_FILE);
        let meta = CheckpointMeta::new("run-7", 42, recipe_a(), "weights-42.helw").unwrap();
        meta.save(&path).unwrap();

        let loaded = CheckpointMeta::load(&path).unwrap();
        assert_eq!(loaded, meta);
        // The recipe gate accepts the matching fingerprint and rejects a different one.
        assert!(loaded.verify_recipe(&recipe_a()).is_ok());
        assert!(loaded.verify_recipe(&recipe(&"b".repeat(64))).is_err());
    }
}
