use std::path::{Component, Path, PathBuf};

use helena::{Error, Result};

use crate::commands::VaeExportLatentsArgs;

/// An owned path proven absolute and exactly representable in JSON.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AbsoluteUtf8PathBuf(PathBuf);

impl AbsoluteUtf8PathBuf {
    pub(super) fn resolve(path: &Path, argument: &str) -> Result<Self> {
        if path
            .components()
            .any(|component| component == Component::ParentDir)
        {
            return Err(Error::validation(format!(
                "VAE latent export {argument} path must not contain `..`"
            )));
        }
        let path = std::path::absolute(path)?;
        if path.to_str().is_none() {
            return Err(Error::validation(format!(
                "VAE latent export {argument} path must be valid UTF-8"
            )));
        }
        Ok(Self(path))
    }

    pub(super) fn as_path(&self) -> &Path {
        &self.0
    }

    pub(super) fn as_str(&self) -> &str {
        self.0
            .to_str()
            .expect("AbsoluteUtf8PathBuf construction proves UTF-8")
    }

    pub(super) fn join(&self, child: &str) -> Self {
        debug_assert!(Path::new(child).is_relative());
        Self(self.0.join(child))
    }
}

/// Filesystem arguments normalized once for I/O and durable provenance.
pub(super) struct ExportPaths {
    pub(super) config: AbsoluteUtf8PathBuf,
    pub(super) checkpoint: AbsoluteUtf8PathBuf,
    pub(super) plan: AbsoluteUtf8PathBuf,
    pub(super) audio_root: AbsoluteUtf8PathBuf,
    pub(super) codec_evidence: AbsoluteUtf8PathBuf,
    pub(super) out: AbsoluteUtf8PathBuf,
}

impl ExportPaths {
    pub(super) fn resolve(args: &VaeExportLatentsArgs) -> Result<Self> {
        Ok(Self {
            config: AbsoluteUtf8PathBuf::resolve(&args.config, "--config")?,
            checkpoint: AbsoluteUtf8PathBuf::resolve(&args.checkpoint, "--checkpoint")?,
            plan: AbsoluteUtf8PathBuf::resolve(&args.plan, "--plan")?,
            audio_root: AbsoluteUtf8PathBuf::resolve(&args.audio_root, "--audio-root")?,
            codec_evidence: AbsoluteUtf8PathBuf::resolve(&args.codec_evidence, "--codec-evidence")?,
            out: AbsoluteUtf8PathBuf::resolve(&args.out, "--out")?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relative_path_resolves_to_absolute_utf8() {
        let path = AbsoluteUtf8PathBuf::resolve(Path::new("relative-output"), "--out").unwrap();

        assert!(path.as_path().is_absolute());
        assert_eq!(
            path.as_path().file_name(),
            Some(std::ffi::OsStr::new("relative-output"))
        );
    }

    #[cfg(unix)]
    #[test]
    fn non_utf8_path_is_rejected() {
        use std::ffi::OsString;
        use std::os::unix::ffi::OsStringExt as _;

        let mut path = PathBuf::from("/");
        path.push(OsString::from_vec(b"invalid-\xff".to_vec()));

        let error = AbsoluteUtf8PathBuf::resolve(&path, "--out").unwrap_err();

        assert!(error.to_string().contains("--out path must be valid UTF-8"));
    }

    #[test]
    fn parent_component_is_rejected_before_absolutizing() {
        let error =
            AbsoluteUtf8PathBuf::resolve(Path::new("staging/../output"), "--out").unwrap_err();

        assert!(
            error
                .to_string()
                .contains("--out path must not contain `..`")
        );
    }
}
