use std::fs::{self, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use helena::{Error, Result};

pub(super) struct InitPlan {
    project: PathBuf,
    data: PathBuf,
    config: PathBuf,
    manifest: PathBuf,
}

impl InitPlan {
    pub(super) fn new(project: PathBuf) -> Self {
        let data = project.join("data");
        let config = project.join("config.toml");
        let manifest = data.join("manifest.json");
        Self {
            project,
            data,
            config,
            manifest,
        }
    }

    pub(super) fn project_dir(&self) -> &Path {
        &self.project
    }

    pub(super) fn config(&self) -> &Path {
        &self.config
    }

    pub(super) fn manifest(&self) -> &Path {
        &self.manifest
    }

    pub(super) fn create(&self, templates: InitTemplates<'_>) -> Result<()> {
        fs::create_dir_all(self.data.join("source"))?;
        fs::create_dir_all(self.data.join("audio"))?;
        fs::create_dir_all(self.project.join("cache").join("audio_latents"))?;
        fs::create_dir_all(self.project.join("runs"))?;

        ensure_absent(&self.config)?;
        ensure_absent(&self.manifest)?;
        write_new(&self.config, templates.config)?;
        write_new(&self.manifest, templates.manifest)?;
        Ok(())
    }
}

pub(super) struct InitTemplates<'a> {
    pub(super) config: &'a str,
    pub(super) manifest: &'a str,
}

fn ensure_absent(path: &Path) -> Result<()> {
    if path.exists() {
        return Err(Error::Io(io::Error::new(
            io::ErrorKind::AlreadyExists,
            format!("{} already exists", path.display()),
        )));
    }
    Ok(())
}

fn write_new(path: &Path, contents: &str) -> Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let mut file = OpenOptions::new().write(true).create_new(true).open(path)?;
    file.write_all(contents.as_bytes())?;
    file.flush()?;
    file.sync_data()?;
    Ok(())
}
