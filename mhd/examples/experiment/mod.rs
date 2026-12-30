//! Optional ParaView output for fixed-size experiment sweeps.

use std::{
    env,
    error::Error,
    fs,
    path::{Path, PathBuf},
};

use mhd::io::{IoError, PvdSeries};

pub type Result<T> = std::result::Result<T, Box<dyn Error>>;

/// Reserve a fresh directory so a rerun cannot replace another run's frames.
pub fn output_directory() -> Result<Option<PathBuf>> {
    let mut args = env::args_os().skip(1);
    let path = args.next().map(PathBuf::from);
    if args.next().is_some() {
        return Err("expected at most one output directory".into());
    }
    if let Some(dir) = &path {
        fs::create_dir(dir)?;
    }
    Ok(path)
}

pub struct Series {
    dir: Option<PathBuf>,
    index: PvdSeries,
}

impl Series {
    pub fn new(root: Option<&Path>, name: &str) -> Result<Self> {
        let dir = root.map(|root| root.join(name));
        if let Some(dir) = &dir {
            fs::create_dir(dir)?;
        }
        Ok(Self {
            dir,
            index: PvdSeries::new(),
        })
    }

    /// Publish the index last. On failure the previous index still identifies
    /// complete frames. The experiment stops on the first failed write.
    pub fn frame(
        &mut self,
        time: f64,
        write: impl FnOnce(&Path) -> std::result::Result<(), IoError>,
    ) -> Result<()> {
        if let Some(dir) = &self.dir {
            let file = format!("frame-{:04}.vti", self.index.len());
            write(&dir.join(&file))?;
            self.index.push(time, file)?;
            self.index.write(&dir.join("series.pvd"))?;
        }
        Ok(())
    }
}

#[cfg(test)]
pub mod check;
