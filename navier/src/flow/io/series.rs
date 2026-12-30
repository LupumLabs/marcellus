use std::{
    fs::{self, File},
    io::{self, BufWriter, Write},
    path::{Component, Path, PathBuf},
};

use super::{atomic, vti};
use crate::flow::{Cells, Flow};

/// Why a series or a snapshot was refused. The series lists what it did before.
///
/// Only [`SeriesError::Write`] can leave a new file: a whole snapshot that the
/// `.pvd` file does not name, or what could not be removed again. The latter is a
/// temporary file, or part of the `.pvd` file of a new series, which the error then
/// tells.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum SeriesError {
    #[error("{0:?} is not a plain file name")]
    Stem(String),
    #[error("cannot find the directory {}", path.display())]
    Directory { path: PathBuf, source: io::Error },
    #[error("{0:?} cannot name a field: it is empty or has a character that XML reserves")]
    Name(String),
    #[error("two fields have the name {0:?}")]
    Duplicate(String),
    #[error("the field {0:?} belongs to another layout than the flow")]
    Layout(String),
    #[error("axis {axis} has {cells} cells; VTK takes at most {MOST_CELLS}")]
    Cells { axis: usize, cells: usize },
    #[error("the flow has another grid than the series")]
    Grid,
    #[error("step {0} is in the series already")]
    Step(u64),
    #[error("the time {time} s does not follow the last one, {last} s")]
    Time { last: f64, time: f64 },
    #[error("cannot write {}", path.display())]
    Write { path: PathBuf, source: io::Error },
}

/// Along one axis. VTK counts points, one more, in 32 bits with a sign.
const MOST_CELLS: usize = i32::MAX as usize - 1;

/// Snapshots of a flow for ParaView: one `.vti` file each, and a `.pvd` file that
/// lists them with their times.
///
/// The `.pvd` file is replaced after every snapshot and names only files that
/// were whole on disk by then.
#[derive(Debug)]
pub struct Series {
    directory: PathBuf,
    stem: String,
    /// That of every snapshot, once there is one. ParaView takes the extent of the
    /// first for all.
    grid: Option<vti::Grid>,
    /// Step number and time of each snapshot, both as they were added.
    snapshots: Vec<(u64, f64)>,
}

impl Series {
    /// Starts a series in a new directory. Its parent must exist. Refuses
    /// even an empty existing directory. A failed index write leaves
    /// the new directory in place. The same stem rules as [`Self::create`] apply.
    pub fn in_new_directory(
        directory: impl Into<PathBuf>,
        stem: &str,
    ) -> Result<Self, SeriesError> {
        check_stem(stem)?;
        let path = directory.into();
        let directory =
            std::path::absolute(&path).map_err(|source| SeriesError::Directory { path, source })?;
        if let Err(source) = fs::create_dir(&directory) {
            return Err(SeriesError::Write {
                path: directory,
                source,
            });
        }
        Self::start(directory, stem)
    }

    /// Makes `<stem>.pvd` in a directory that exists, with no snapshots yet. The
    /// series stays in the directory that the path leads to now, even if the current
    /// directory or a link in the path changes. The stem must be a single file
    /// name. A case-insensitive `~nav` prefix is reserved for temporary files
    /// and returns [`SeriesError::Stem`].
    ///
    /// That file must not exist: an older series would list snapshots that this one
    /// writes over. So a resumed run needs a stem of its own. A process that is
    /// killed here, unlike later, can leave part of the file.
    pub fn create(directory: impl Into<PathBuf>, stem: &str) -> Result<Self, SeriesError> {
        check_stem(stem)?;
        Self::start(directory.into(), stem)
    }

    fn start(path: PathBuf, stem: &str) -> Result<Self, SeriesError> {
        let directory = match resolved(&path) {
            Err(source) => return Err(SeriesError::Directory { path, source }),
            Ok(directory) => directory,
        };
        let series = Self {
            directory,
            stem: stem.into(),
            grid: None,
            snapshots: Vec::new(),
        };
        let path = series.directory.join(series.index());
        match atomic::create(&path, |out| series.list([].into_iter(), out)) {
            Err(source) => Err(SeriesError::Write { path, source }),
            Ok(()) => Ok(series),
        }
    }

    /// Writes `<stem>_<step number>.vti`, then lists it in `<stem>.pvd`. Replaces a
    /// file with the first name, such as one left by a series whose list is gone,
    /// even if the list then cannot be written.
    ///
    /// The file holds the velocity, averaged to the cell centres and with a zero
    /// third component in two dimensions, and each of the named `fields`.
    pub fn append<const D: usize>(
        &mut self,
        flow: &Flow<D>,
        fields: &[(&str, &Cells<D>)],
    ) -> Result<(), SeriesError> {
        let (step, time) = (flow.steps(), flow.time());
        if self.snapshots.iter().any(|&(taken, _)| taken == step) {
            return Err(SeriesError::Step(step));
        }
        if let Some(&(_, last)) = self.snapshots.last()
            && time <= last
        {
            return Err(SeriesError::Time { last, time });
        }
        let velocity = flow.velocity();
        countable(velocity.layout().cells())?;
        let grid = vti::Grid::of(velocity.layout());
        if self.grid.is_some_and(|taken| taken != grid) {
            return Err(SeriesError::Grid);
        }
        for (i, &(name, cells)) in fields.iter().enumerate() {
            if !fits_an_attribute(name) {
                return Err(SeriesError::Name(name.into()));
            }
            if name == "velocity" || fields[..i].iter().any(|&(other, _)| other == name) {
                return Err(SeriesError::Duplicate(name.into()));
            }
            if cells.layout() != velocity.layout() {
                return Err(SeriesError::Layout(name.into()));
            }
        }

        self.replace(&self.snapshot(step), |out| {
            vti::write(velocity, fields, out)
        })?;
        let listed = self.snapshots.iter().copied().chain([(step, time)]);
        self.replace(&self.index(), |out| self.list(listed, out))?;
        self.grid = Some(grid);
        self.snapshots.push((step, time));
        Ok(())
    }

    fn index(&self) -> String {
        format!("{}.pvd", self.stem)
    }

    fn snapshot(&self, step: u64) -> String {
        format!("{}_{step:08}.vti", self.stem)
    }

    fn replace(
        &self,
        name: &str,
        write: impl FnOnce(&mut BufWriter<File>) -> io::Result<()>,
    ) -> Result<(), SeriesError> {
        let path = self.directory.join(name);
        atomic::replace(&path, write).map_err(|source| SeriesError::Write { path, source })
    }

    fn list(
        &self,
        snapshots: impl Iterator<Item = (u64, f64)>,
        out: &mut impl Write,
    ) -> io::Result<()> {
        writeln!(out, r#"<?xml version="1.0"?>"#)?;
        writeln!(
            out,
            r#"<VTKFile type="Collection" version="0.1" byte_order="LittleEndian">"#
        )?;
        writeln!(out, "  <Collection>")?;
        for (step, time) in snapshots {
            let file = self.snapshot(step);
            writeln!(
                out,
                r#"    <DataSet timestep="{time:?}" part="0" file="{file}"/>"#
            )?;
        }
        write!(out, "  </Collection>\n</VTKFile>\n")
    }
}

fn check_stem(stem: &str) -> Result<(), SeriesError> {
    let mut parts = Path::new(stem).components();
    let plain = matches!(
        (parts.next(), parts.next()),
        (Some(Component::Normal(name)), None) if name == stem
    );
    // Backslash and colon can address a different directory or file stream.
    if !plain
        || stem.contains(['\\', ':'])
        || !fits_an_attribute(stem)
        || atomic::reserved(stem.as_bytes())
    {
        return Err(SeriesError::Stem(stem.into()));
    }
    Ok(())
}

/// The absolute path without links. An empty path is the current directory.
fn resolved(directory: &Path) -> io::Result<PathBuf> {
    fs::canonicalize(Path::new(".").join(directory))
}

fn countable<const D: usize>(cells: [usize; D]) -> Result<(), SeriesError> {
    match cells.iter().position(|&n| n > MOST_CELLS) {
        Some(axis) => Err(SeriesError::Cells {
            axis,
            cells: cells[axis],
        }),
        None => Ok(()),
    }
}

/// Whether XML can quote `name` as it is.
fn fits_an_attribute(name: &str) -> bool {
    let reserved = |c: char| c.is_control() || "<>&\"'\u{fffe}\u{ffff}".contains(c);
    !name.is_empty() && !name.contains(reserved)
}

#[test]
fn a_directory_is_kept_as_an_absolute_path() {
    // Tests run in the directory of the package.
    let here = fs::canonicalize(env!("CARGO_MANIFEST_DIR")).unwrap();
    let source = here.join("src");
    for (given, expected) in [("", &here), ("src", &source), ("./src", &source)] {
        assert_eq!(resolved(Path::new(given)).unwrap(), *expected);
    }
    assert_eq!(resolved(&source).unwrap(), source);
}

#[test]
fn an_axis_may_have_as_many_cells_as_vtk_counts() {
    countable([MOST_CELLS; 3]).unwrap();
    let refused = countable([3, MOST_CELLS + 1, 3]).unwrap_err();
    assert!(matches!(
        refused,
        SeriesError::Cells {
            axis: 1,
            cells: 2_147_483_647
        }
    ));
}
