use std::ffi::OsString;
use std::io::Write as _;
use std::path::Path;

use helena::{AnyLatent, Error, Fingerprint, Result};
use helena_io::{AtomicWriteError, IoError, NamespaceMutationError, OwnerExclusiveDir, StagedDir};
use serde::{Serialize, Serializer};

use crate::reports::VaeLatentExportSequenceReport;

use super::EncodedSequence;
use super::paths::AbsoluteUtf8PathBuf;

const MANIFEST_SCHEMA_VERSION: u32 = 1;
const MANIFEST_FILE: &str = "latent-history-manifest.json";
const REPORT_FILE: &str = "latent-export-report.json";
const COMPLETED_FILE: &str = "completed";
const SEQUENCES_DIRECTORY: &str = "sequences";
const MAX_MANIFEST_BYTES: u64 = 1 << 20;
const MAX_REPORT_BYTES: u64 = 8 << 20;
const MAX_COMPLETION_BYTES: u64 = 1 << 10;

/// A complete export held under a private name until its report is bound.
pub(super) struct StagedExport {
    stage: StagedDir,
    final_name: OsString,
    manifest: AbsoluteUtf8PathBuf,
    manifest_fingerprint: Fingerprint,
    export_report: AbsoluteUtf8PathBuf,
    completed_marker: AbsoluteUtf8PathBuf,
    sequences: Vec<VaeLatentExportSequenceReport>,
}

impl StagedExport {
    pub(super) fn manifest(&self) -> &AbsoluteUtf8PathBuf {
        &self.manifest
    }

    pub(super) const fn manifest_fingerprint(&self) -> Fingerprint {
        self.manifest_fingerprint
    }

    pub(super) fn export_report(&self) -> &AbsoluteUtf8PathBuf {
        &self.export_report
    }

    pub(super) fn completed_marker(&self) -> &AbsoluteUtf8PathBuf {
        &self.completed_marker
    }

    pub(super) fn sequences(&self) -> &[VaeLatentExportSequenceReport] {
        &self.sequences
    }

    /// Bind the report and completion record, then publish the directory once.
    pub(super) fn publish<T: Serialize>(mut self, report: &T) -> Result<()> {
        let report_fingerprint = write_json_bounded(
            &mut self.stage,
            REPORT_FILE,
            report,
            MAX_REPORT_BYTES,
            "VAE latent export report",
        )?;
        let completion = CompletionRecord {
            schema_version: 1,
            manifest: MANIFEST_FILE,
            manifest_sha256: BareSha256(self.manifest_fingerprint),
            report: REPORT_FILE,
            report_sha256: BareSha256(report_fingerprint),
        };
        write_json_bounded(
            &mut self.stage,
            COMPLETED_FILE,
            &completion,
            MAX_COMPLETION_BYTES,
            "VAE latent export completion record",
        )?;
        let final_name = self.final_name;
        self.stage.publish_new(final_name).map_err(publish_error)
    }
}

pub(super) fn stage_export(
    output: &AbsoluteUtf8PathBuf,
    encoded: Vec<EncodedSequence>,
    codec_artifact_fingerprint: Fingerprint,
    codec_evidence_fingerprint: Fingerprint,
) -> Result<StagedExport> {
    let (parent_path, final_name) = output_parent_and_name(output.as_path())?;
    let parent = open_export_parent(parent_path)?;
    let mut stage = parent
        .create_staging_dir("helena-vae-latents")
        .map_err(io_error)?;

    let mut manifest_sequences = Vec::with_capacity(encoded.len());
    let mut report_sequences = Vec::with_capacity(encoded.len());
    {
        let mut sequences_directory = stage.create_dir(SEQUENCES_DIRECTORY).map_err(io_error)?;
        for (index, encoded) in encoded.into_iter().enumerate() {
            let file_name = latent_file_name(index, encoded.plan.id());
            let relative_path = format!("{SEQUENCES_DIRECTORY}/{file_name}");
            let fingerprint = sequences_directory
                .write_new_atomic(&file_name, |file| {
                    helena_infer::write_latent_to_writer_with_fingerprint(
                        &AnyLatent::from(encoded.latent),
                        file,
                    )
                })
                .map_err(atomic_write_error)?;
            manifest_sequences.push(LatentHistoryManifestSequence {
                id: encoded.plan.id().to_owned(),
                source: encoded.plan.source().to_owned(),
                session: encoded.plan.session().to_owned(),
                population: encoded.plan.population().as_str().to_owned(),
                path: relative_path.clone(),
                sha256: BareSha256(fingerprint),
            });
            report_sequences.push(VaeLatentExportSequenceReport {
                id: encoded.plan.id().to_owned(),
                source: encoded.plan.source().to_owned(),
                session: encoded.plan.session().to_owned(),
                population: encoded.plan.population().as_str().to_owned(),
                audio_path: encoded.plan.audio_path().to_owned(),
                start_frame: encoded.plan.start_frame(),
                frames: encoded.plan.frames().get(),
                path: relative_path,
                fingerprint,
            });
        }
    }

    let manifest = LatentHistoryManifest {
        schema_version: MANIFEST_SCHEMA_VERSION,
        codec_artifact_sha256: BareSha256(codec_artifact_fingerprint),
        codec_evidence_sha256: BareSha256(codec_evidence_fingerprint),
        sequences: manifest_sequences,
    };
    let manifest_fingerprint = write_json_bounded(
        &mut stage,
        MANIFEST_FILE,
        &manifest,
        MAX_MANIFEST_BYTES,
        "VAE latent export manifest",
    )?;
    Ok(StagedExport {
        stage,
        final_name,
        manifest: output.join(MANIFEST_FILE),
        manifest_fingerprint,
        export_report: output.join(REPORT_FILE),
        completed_marker: output.join(COMPLETED_FILE),
        sequences: report_sequences,
    })
}

fn open_export_parent(path: &Path) -> Result<OwnerExclusiveDir> {
    OwnerExclusiveDir::open(path).map_err(|error| match error {
        IoError::DirectoryNotOwned => Error::validation(format!(
            "VAE latent export parent must be owned by the effective user: {}",
            path.display()
        )),
        IoError::DirectoryWritableByOthers => Error::validation(format!(
            "VAE latent export parent must not be group- or other-writable: {}",
            path.display()
        )),
        IoError::DirectoryHasExtendedAcl => Error::validation(format!(
            "VAE latent export parent must not carry an extended ACL: {}",
            path.display()
        )),
        other => io_error(other),
    })
}

fn output_parent_and_name(output: &Path) -> Result<(&Path, OsString)> {
    let final_name = output.file_name().ok_or_else(|| {
        Error::validation(format!(
            "VAE latent export output must name a child directory: {}",
            output.display()
        ))
    })?;
    let parent = match output.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    Ok((parent, final_name.to_owned()))
}

fn latent_file_name(index: usize, id: &str) -> String {
    format!("{index:04}-{id}.latent.json")
}

fn write_json_bounded<T: Serialize>(
    directory: &mut StagedDir,
    relative: &str,
    value: &T,
    maximum: u64,
    label: &str,
) -> Result<Fingerprint> {
    let mut bytes = serde_json::to_vec_pretty(value)?;
    bytes.push(b'\n');
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > maximum {
        return Err(Error::validation(format!(
            "{label} is {} bytes; limit is {maximum}",
            bytes.len()
        )));
    }
    let fingerprint = helena::provenance::sha256_hex(&bytes).parse()?;
    directory
        .write_new_atomic(relative, |file| -> Result<()> {
            file.write_all(&bytes)?;
            Ok(())
        })
        .map_err(atomic_write_error)?;
    Ok(fingerprint)
}

fn atomic_write_error(error: AtomicWriteError<Error>) -> Error {
    match error {
        AtomicWriteError::Storage(error) => io_error(error),
        AtomicWriteError::Writer(error) => error,
    }
}

fn publish_error(error: NamespaceMutationError) -> Error {
    match error {
        NamespaceMutationError::BeforeMutation(IoError::Io(error))
            if error.kind() == std::io::ErrorKind::AlreadyExists =>
        {
            Error::validation("refusing to overwrite an existing VAE latent export directory")
        }
        NamespaceMutationError::BeforeMutation(error) => io_error(error),
        other => Error::Io(std::io::Error::other(other.to_string())),
    }
}

fn io_error(error: IoError) -> Error {
    match error {
        IoError::Io(error) => Error::Io(error),
        IoError::Json(error) => Error::Json(error),
        other => Error::validation(other.to_string()),
    }
}

#[derive(Serialize)]
struct LatentHistoryManifest {
    schema_version: u32,
    codec_artifact_sha256: BareSha256,
    codec_evidence_sha256: BareSha256,
    sequences: Vec<LatentHistoryManifestSequence>,
}

#[derive(Serialize)]
struct LatentHistoryManifestSequence {
    id: String,
    source: String,
    session: String,
    population: String,
    path: String,
    sha256: BareSha256,
}

#[derive(Serialize)]
struct CompletionRecord {
    schema_version: u32,
    manifest: &'static str,
    manifest_sha256: BareSha256,
    report: &'static str,
    report_sha256: BareSha256,
}

#[derive(Clone, Copy)]
struct BareSha256(Fingerprint);

impl Serialize for BareSha256 {
    fn serialize<S>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let fingerprint = self.0.to_string();
        let digest = fingerprint
            .strip_prefix("sha256:")
            .expect("Fingerprint display has the canonical scheme");
        serializer.serialize_str(digest)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bare_digest_serializes_for_the_profile_schema() {
        let fingerprint: Fingerprint = helena::provenance::sha256_hex(b"codec").parse().unwrap();

        let encoded = serde_json::to_string(&BareSha256(fingerprint)).unwrap();

        assert_eq!(encoded.len(), 66);
        assert!(!encoded.contains("sha256:"));
    }

    #[test]
    fn ordinal_keeps_case_folded_identifiers_on_distinct_paths() {
        let first = latent_file_name(0, "Train").to_ascii_lowercase();
        let second = latent_file_name(1, "train").to_ascii_lowercase();

        assert_ne!(first, second);
    }

    #[test]
    fn dropped_stage_removes_every_known_entry() {
        let parent_path = tempfile::tempdir().unwrap();
        let parent = OwnerExclusiveDir::open(parent_path.path()).unwrap();
        {
            let mut stage = parent.create_staging_dir("cleanup").unwrap();
            {
                let mut sequences = stage.create_dir(SEQUENCES_DIRECTORY).unwrap();
                sequences
                    .write_new_atomic("one", |file| -> Result<()> {
                        file.write_all(b"partial")?;
                        Ok(())
                    })
                    .unwrap();
            }
            stage
                .write_new_atomic(MANIFEST_FILE, |file| -> Result<()> {
                    file.write_all(b"partial")?;
                    Ok(())
                })
                .unwrap();
        }

        assert_eq!(std::fs::read_dir(parent_path.path()).unwrap().count(), 0);
    }

    #[cfg(unix)]
    #[test]
    fn rejects_a_parent_writable_by_other_principals() {
        use std::fs::Permissions;
        use std::os::unix::fs::PermissionsExt as _;

        let parent = tempfile::tempdir().unwrap();
        std::fs::set_permissions(parent.path(), Permissions::from_mode(0o777)).unwrap();
        let output = AbsoluteUtf8PathBuf::resolve(&parent.path().join("out"), "--out").unwrap();
        let error = stage_export(
            &output,
            Vec::new(),
            helena::provenance::sha256_hex(b"codec").parse().unwrap(),
            helena::provenance::sha256_hex(b"evidence").parse().unwrap(),
        )
        .err()
        .expect("unsafe parent must fail");

        assert!(error.to_string().contains("group- or other-writable"));
    }
}
