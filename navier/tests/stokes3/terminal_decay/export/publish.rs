//! The root manifest is the publication point for complete, immutable anchor generations.
use super::Export;
use std::path::{Path, PathBuf};

use {
    super::{hex, sha256},
    crate::publication_directory::require_protected,
    std::fs::File,
    std::io::{self, ErrorKind, Read, Write},
    std::sync::atomic::{AtomicU64, Ordering},
};

#[cfg(unix)]
#[path = "publish/unix.rs"]
mod filesystem;
#[cfg(windows)]
#[path = "publish/windows.rs"]
mod filesystem;

const GENERATIONS: &str = "anchor-generations";
const MANIFEST: &str = "anchors.json";
const RECORDS: &str = "records";
const LOCK: &str = ".publish-lock";

struct StagedRecords {
    directory: File,
    files: Vec<(String, filesystem::Identity)>,
}

impl StagedRecords {
    fn remove(self, parent: &File, name: &str) -> io::Result<()> {
        filesystem::check_entry(parent, name, &self.directory)?;
        for (name, identity) in self.files {
            filesystem::remove_record(&self.directory, &name, &identity)?;
        }
        filesystem::remove(parent, name, &self.directory)
    }
}

struct Stage {
    generations: File,
    name: String,
    directory: File,
    records: Option<StagedRecords>,
    manifest: Option<File>,
}

impl Stage {
    fn new(generations: File) -> io::Result<Self> {
        static NEXT_STAGE: AtomicU64 = AtomicU64::new(0);

        for _ in 0..32 {
            let sequence = NEXT_STAGE.fetch_add(1, Ordering::Relaxed);
            let name = format!(".partial-{}-{sequence}", std::process::id());
            match filesystem::create_stage(&generations, &name) {
                Ok(directory) => {
                    let stage = Self {
                        generations,
                        name,
                        directory,
                        records: None,
                        manifest: None,
                    };
                    require_protected(&stage.directory)?;
                    return Ok(stage);
                }
                Err(error) if error.kind() == ErrorKind::AlreadyExists => {}
                Err(error) => return Err(error),
            }
        }
        Err(io::Error::new(
            ErrorKind::AlreadyExists,
            "cannot reserve a private decay export directory",
        ))
    }

    fn populate(&mut self, export: &Export, manifest: &str) -> io::Result<()> {
        let records = self.records.insert(StagedRecords {
            directory: filesystem::create_records(&self.directory, RECORDS)?,
            files: Vec::new(),
        });
        require_protected(&records.directory)?;
        for (name, region) in export.records() {
            let mut file = filesystem::create_record(&records.directory, name)?;
            records
                .files
                .push((name.to_owned(), filesystem::identity(&file)?));
            require_protected(&file)?;
            file.write_all(region.as_bytes())?;
        }
        let file = filesystem::create_record(&self.directory, MANIFEST)?;
        let manifest_file = self.manifest.insert(file);
        require_protected(manifest_file)?;
        manifest_file.write_all(manifest.as_bytes())
    }
}

impl Drop for Stage {
    fn drop(&mut self) {
        // An unbound stage is left alone. In particular, do not recurse into a
        // replacement directory or remove files this invocation did not create.
        if filesystem::check_entry(&self.generations, &self.name, &self.directory).is_err() {
            return;
        }
        if let Some(manifest) = self.manifest.take() {
            let _ = filesystem::remove(&self.directory, MANIFEST, &manifest);
        }
        if let Some(records) = self.records.take() {
            let _ = records.remove(&self.directory, RECORDS);
        }
        let _ = filesystem::remove(&self.generations, &self.name, &self.directory);
    }
}

fn matches_bytes(mut file: File, expected: &[u8]) -> io::Result<bool> {
    if file.metadata()?.len() != expected.len() as u64 {
        return Ok(false);
    }
    let mut buffer = [0; 8192];
    for chunk in expected.chunks(buffer.len()) {
        let read = &mut buffer[..chunk.len()];
        file.read_exact(read)?;
        if read != chunk {
            return Ok(false);
        }
    }
    Ok(file.read(&mut buffer[..1])? == 0)
}

fn verify_generation(generation: &File, export: &Export) -> io::Result<()> {
    require_protected(generation)?;
    for (name, region) in export.records() {
        let file = filesystem::open_record(generation, name)?;
        require_protected(&file)?;
        if !matches_bytes(file, region.as_bytes())? {
            return Err(io::Error::new(
                ErrorKind::InvalidData,
                format!("{name} differs from its decay export"),
            ));
        }
    }
    Ok(())
}

struct Prepared<'a> {
    path: PathBuf,
    root: File,
    stage: Stage,
    manifest: String,
    generation: String,
    export: &'a Export,
}

impl<'a> Prepared<'a> {
    fn new(path: &Path, export: &'a Export) -> io::Result<Self> {
        // Strip trailing separators and "." so the leaf must be an ordinary
        // directory even if the caller's spelling would follow a leaf link.
        let mut path: PathBuf = path.components().collect();
        if path.as_os_str().is_empty() {
            path.push(".");
        }
        let root = filesystem::create_root(&path)?;
        require_protected(&root)?;
        let generations = filesystem::ensure_generations(&root, GENERATIONS)?;
        require_protected(&generations)?;
        let generation = hex(&sha256(export.manifest().as_bytes()));
        let manifest = export.render_manifest(&format!("{GENERATIONS}/{generation}/"));
        let mut stage = Stage::new(generations)?;
        stage.populate(export, &manifest)?;
        Ok(Self {
            path,
            root,
            stage,
            manifest,
            generation,
            export,
        })
    }

    fn check_directories(&self) -> io::Result<()> {
        let current = filesystem::open_root(&self.path)?;
        if filesystem::identity(&current)? != filesystem::identity(&self.root)? {
            return Err(rebound("decay export directory"));
        }
        require_protected(&self.root)?;
        let stage = &self.stage;
        filesystem::check_entry(&self.root, GENERATIONS, &stage.generations)?;
        require_protected(&stage.generations)?;
        filesystem::check_entry(&stage.generations, &stage.name, &stage.directory)?;
        require_protected(&stage.directory)
    }

    fn install(mut self) -> io::Result<PathBuf> {
        self.check_directories()?;
        let lock = filesystem::open_lock(&self.stage.generations, LOCK)?;
        require_protected(&lock)?;
        // Closing the handle releases the advisory lock, including on process exit.
        lock.lock()?;
        self.check_directories()?;
        let stage = &self.stage;
        filesystem::check_entry(&stage.generations, LOCK, &lock)?;

        let existing = match filesystem::open_generation(&stage.generations, &self.generation) {
            Ok(generation) => {
                verify_generation(&generation, self.export)?;
                Some(generation)
            }
            Err(error) if error.kind() == ErrorKind::NotFound => None,
            Err(error) => return Err(error),
        };
        let output = self.path.join(GENERATIONS).join(&self.generation);
        if let Some(generation) = &existing {
            self.check_directories()?;
            filesystem::check_entry(&stage.generations, &self.generation, generation)?;
            let unchanged = filesystem::open_record(&self.root, MANIFEST)
                .and_then(|file| {
                    require_protected(&file)?;
                    matches_bytes(file, self.manifest.as_bytes())
                })
                .is_ok_and(|matches| matches);
            if unchanged {
                return Ok(output);
            }
        } else {
            let records = stage.records.as_ref().expect("prepared records");
            require_protected(&records.directory)?;
            for (name, identity) in &records.files {
                filesystem::check_record(&records.directory, name, identity)?;
            }
            filesystem::install(
                &stage.directory,
                RECORDS,
                &records.directory,
                &stage.generations,
                &self.generation,
                false,
            )?;
        }

        let generation = match &existing {
            Some(existing) => existing,
            None => &stage.records.as_ref().expect("prepared records").directory,
        };
        let result = self.install_manifest(generation, &lock);
        if existing.is_none() {
            let records = self.stage.records.take().expect("newly installed records");
            if let Err(error) = result {
                // The lock is still held and this generation has no published manifest.
                return match records.remove(&self.stage.generations, &self.generation) {
                    Ok(()) => Err(error),
                    Err(cleanup) => Err(io::Error::new(
                        error.kind(),
                        format!("{error}; cannot remove {}: {cleanup}", output.display()),
                    )),
                };
            }
        }
        result?;
        self.stage.manifest.take();
        Ok(output)
    }

    fn install_manifest(&self, generation: &File, lock: &File) -> io::Result<()> {
        self.check_directories()?;
        let stage = &self.stage;
        filesystem::check_entry(&stage.generations, LOCK, lock)?;
        filesystem::check_entry(&stage.generations, &self.generation, generation)?;
        let manifest = stage.manifest.as_ref().expect("prepared manifest");
        require_protected(manifest)?;
        filesystem::install(
            &stage.directory,
            MANIFEST,
            manifest,
            &self.root,
            MANIFEST,
            true,
        )
    }
}

fn rebound(entry: &str) -> io::Error {
    io::Error::new(
        ErrorKind::InvalidInput,
        format!("{entry} changed during decay publication"),
    )
}

fn publish(directory: &Path, export: &Export) -> io::Result<PathBuf> {
    Prepared::new(directory, export)?.install()
}

/// Publish the root manifest and return the directory of its anchor records.
pub fn write(directory: &Path, export: &Export) -> PathBuf {
    publish(directory, export).unwrap_or_else(|error| {
        panic!(
            "cannot publish decay export in {}: {error}",
            directory.display()
        )
    })
}

#[cfg(test)]
#[path = "publish/tests.rs"]
mod tests;
