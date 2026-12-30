use std::{
    collections::TryReserveError,
    error::Error,
    fmt,
    fs::{self, File},
    io::{self, Write},
    path::{Component, Path, PathBuf},
};

use super::{atomic, buffer::Buffered, vti};
use crate::Axis;
use crate::field::Maxwell;

/// Why a series or a snapshot was refused. The series lists what it did before.
///
/// Only [`SeriesError::Write`] can leave a new file: a whole snapshot that the `.pvd`
/// file does not name, or what could not be removed again. The latter is a temporary
/// file, or part of the `.pvd` file of a new series, which the error then tells.
#[derive(Debug)]
#[non_exhaustive]
pub enum SeriesError {
    /// The stem is not a plain file name that XML can quote.
    Stem(String),
    /// The directory cannot be found.
    Directory {
        /// As it was given.
        path: PathBuf,
        /// Why.
        source: io::Error,
    },
    /// An axis has more cells than VTK takes.
    Cells {
        /// Of that count.
        axis: Axis,
        /// The count.
        cells: usize,
    },
    /// The solver has another grid than the series.
    Grid,
    /// The snapshot does not follow the last one in both step number and time.
    Order {
        /// Steps of the solver.
        step: u64,
        /// Time of the solver in seconds.
        time: f64,
    },
    /// There is no memory to note another snapshot. Nothing was written.
    Memory(TryReserveError),
    /// A file cannot be written.
    Write {
        /// Of that file.
        path: PathBuf,
        /// Why.
        source: io::Error,
    },
}

impl fmt::Display for SeriesError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Stem(stem) => write!(f, "{stem:?} is not a plain file name"),
            Self::Directory { path, .. } => {
                write!(f, "cannot find the directory {}", path.display())
            }
            Self::Cells { axis, cells } => write!(
                f,
                "axis {} has {cells} cells; VTK takes at most {MOST_CELLS}",
                axis.index()
            ),
            Self::Grid => f.write_str("the solver has another grid than the series"),
            Self::Order { step, time } => write!(
                f,
                "step {step} at {time} s does not follow the last snapshot"
            ),
            Self::Memory(_) => f.write_str("there is no memory to note another snapshot"),
            Self::Write { path, .. } => write!(f, "cannot write {}", path.display()),
        }
    }
}

impl Error for SeriesError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Directory { source, .. } | Self::Write { source, .. } => Some(source),
            Self::Memory(error) => Some(error),
            _ => None,
        }
    }
}

/// Along one axis. VTK counts points, one more, in 32 bits with a sign.
const MOST_CELLS: usize = i32::MAX as usize - 1;

/// Snapshots of a solver for ParaView: one `.vti` file each, and a `.pvd` file that
/// lists them with their times.
///
/// The `.pvd` file is replaced after every snapshot and names only files that were
/// whole on disk by then.
#[derive(Debug)]
pub struct Series {
    directory: PathBuf,
    stem: String,
    /// That of every snapshot, once there is one. ParaView takes the extent of the
    /// first for all.
    image: Option<vti::Image>,
    /// Step number and time of each snapshot, both ascending.
    snapshots: Vec<(u64, f64)>,
}

/// Its file name, which can be written without taking memory.
struct Snapshot<'a> {
    stem: &'a str,
    step: u64,
}

impl fmt::Display for Snapshot<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self { stem, step } = self;
        write!(f, "{stem}_{step:08}.vti")
    }
}

impl Series {
    /// Makes `<stem>.pvd` in a directory that exists, with no snapshots yet. The series
    /// stays in the directory that the path leads to now, even if the current directory
    /// or a link in the path changes.
    ///
    /// That file must not exist: an older series would list snapshots that this one
    /// writes over. So a resumed run needs a stem of its own. A process that is killed
    /// here, unlike later, can leave part of the file.
    ///
    /// # Errors
    ///
    /// [`SeriesError::Stem`], [`SeriesError::Directory`] or [`SeriesError::Write`].
    pub fn create(directory: impl Into<PathBuf>, stem: &str) -> Result<Self, SeriesError> {
        let mut parts = Path::new(stem).components();
        let plain = matches!(
            (parts.next(), parts.next()),
            (Some(Component::Normal(name)), None) if name == stem
        );
        // On some systems a backslash separates directories, and a colon leads into a
        // stream of the file that is named before it. The others XML cannot quote.
        let reserved = |c: char| c.is_control() || "\\:<>&\"'\u{fffe}\u{ffff}".contains(c);
        if !plain || stem.contains(reserved) {
            return Err(SeriesError::Stem(stem.into()));
        }
        let path = directory.into();
        // An empty path is the current directory.
        let directory = match fs::canonicalize(Path::new(".").join(&path)) {
            Err(source) => return Err(SeriesError::Directory { path, source }),
            Ok(directory) => directory,
        };
        let series = Self {
            directory,
            stem: stem.into(),
            image: None,
            snapshots: Vec::new(),
        };
        let path = series.directory.join(series.index());
        match atomic::create(&path, |out| series.list([].into_iter(), out)) {
            Err(source) => Err(SeriesError::Write { path, source }),
            Ok(()) => Ok(series),
        }
    }

    /// Writes `<stem>_<step number>.vti`, then lists it in `<stem>.pvd`. Replaces a file
    /// with the first name, such as one left by a series whose list is gone, even if
    /// the list then cannot be written.
    ///
    /// The file holds vectors at the cell centres, all at the time of the solver: the
    /// electric field `E` in V/m, the magnetic induction `B` in T, and the current
    /// density in conductors `J` in A/m² if there are any. `E` is the mean of the four
    /// edges of a cell along each axis and `B` that of its two faces, and `J` is `E`
    /// times the conductivity of the cell.
    ///
    /// # Errors
    ///
    /// Any [`SeriesError`] but [`SeriesError::Stem`] and [`SeriesError::Directory`].
    pub fn append<const D: usize>(&mut self, solver: &Maxwell<D>) -> Result<(), SeriesError> {
        let (step, time) = (solver.steps(), solver.time());
        if let Some(&(last_step, last)) = self.snapshots.last()
            && (step <= last_step || time <= last)
        {
            return Err(SeriesError::Order { step, time });
        }
        let image = vti::Image::of(solver);
        countable(image.cells)?;
        if self.image.is_some_and(|taken| taken != image) {
            return Err(SeriesError::Grid);
        }
        // Once the files are written nothing may fail.
        self.snapshots.try_reserve(1).map_err(SeriesError::Memory)?;

        self.replace(&self.snapshot(step).to_string(), |out| {
            vti::write(solver, out)
        })?;
        let listed = self.snapshots.iter().copied().chain([(step, time)]);
        self.replace(&self.index(), |out| self.list(listed, out))?;
        self.image = Some(image);
        self.snapshots.push((step, time));
        Ok(())
    }

    fn index(&self) -> String {
        format!("{}.pvd", self.stem)
    }

    fn snapshot(&self, step: u64) -> Snapshot<'_> {
        let stem = &self.stem;
        Snapshot { stem, step }
    }

    fn replace(
        &self,
        name: &str,
        write: impl FnOnce(&mut Buffered<File>) -> io::Result<()>,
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

fn countable(cells: [usize; 3]) -> Result<(), SeriesError> {
    match cells.iter().position(|&n| n > MOST_CELLS) {
        Some(axis) => Err(SeriesError::Cells {
            axis: Axis::ALL[axis],
            cells: cells[axis],
        }),
        None => Ok(()),
    }
}

#[test]
fn an_axis_may_have_as_many_cells_as_vtk_counts() {
    countable([MOST_CELLS; 3]).unwrap();
    let refused = countable([3, MOST_CELLS + 1, 3]).unwrap_err();
    assert!(matches!(
        refused,
        SeriesError::Cells {
            axis: Axis::Y,
            cells: 2_147_483_647
        }
    ));
}
