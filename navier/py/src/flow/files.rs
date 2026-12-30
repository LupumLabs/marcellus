//! Checkpoints and snapshots for ParaView.

use std::{
    fs::File,
    io,
    path::{Path, PathBuf},
};

use navier::flow::{
    Flow as RustFlow,
    io::{Limits, LoadError, Series as RustSeries, SeriesError},
};
use pyo3::{
    exceptions::{PyMemoryError, PyOSError, PyTypeError, PyValueError},
    prelude::*,
    types::{PyDict, PyString},
};

use super::{AnyFlow, Dim, Flow, FlowError, field::Field};
use crate::convert::extract_bounded_entries;

/// As the subclass of `OSError` for its kind, with the path and, if the system gave one,
/// the error number.
pub(super) fn file_error(error: &io::Error, path: &Path) -> PyErr {
    let text = error.to_string();
    let Some(code) = error.raw_os_error() else {
        return io::Error::new(error.kind(), format!("{}: {text}", path.display())).into();
    };
    // Python shows the number itself.
    let text = text.strip_suffix(&format!(" (os error {code})"));
    let text = text.map_or_else(|| error.to_string(), str::to_owned);
    let path = path.to_owned();
    if cfg!(windows) {
        // Python finds the `errno` for this number, which comes last.
        PyOSError::new_err((0, text, path, code))
    } else {
        PyOSError::new_err((code, text, path))
    }
}

fn not_loaded(error: LoadError, path: &Path) -> PyErr {
    match error {
        LoadError::Read(error) => file_error(&error, path),
        LoadError::Flow(FlowError::Memory(_)) => PyMemoryError::new_err(error.to_string()),
        // The outer message only says that the flow cannot be rebuilt.
        LoadError::Flow(error) => PyValueError::new_err(error.to_string()),
        error => PyValueError::new_err(error.to_string()),
    }
}

/// Loads a flow of either dimension, which the file states.
pub(super) fn load(py: Python<'_>, path: &Path, limits: Limits) -> PyResult<AnyFlow> {
    py.detach(|| {
        // Opened once: another file can take its place at any time.
        let mut file = File::open(path)?;
        match RustFlow::load_from(&mut file, limits) {
            Err(LoadError::Dimension { found: 3, .. }) => {
                RustFlow::load_from(&mut file, limits).map(Dim::Three)
            }
            flow => flow.map(Dim::Two),
        }
    })
    .map_err(|error| not_loaded(error, path))
}

fn not_written(error: SeriesError) -> PyErr {
    match &error {
        SeriesError::Directory { path, source } | SeriesError::Write { path, source } => {
            file_error(source, path)
        }
        _ => PyValueError::new_err(error.to_string()),
    }
}

const MOST_FIELDS: usize = 1 << 10;

/// Of a stem or the name of a field, which errors repeat. File systems take no more.
const MOST_NAME_BYTES: usize = 255;

fn name<'a>(name: &'a Bound<'_, PyString>, what: &str) -> PyResult<&'a str> {
    // By characters first: Python may have to encode it to count the bytes.
    if name.len()? <= MOST_NAME_BYTES {
        let name = name.to_str()?;
        if name.len() <= MOST_NAME_BYTES {
            return Ok(name);
        }
    }
    let refusal = format!("{what} takes more than {MOST_NAME_BYTES} bytes");
    Err(PyValueError::new_err(refusal))
}

/// Snapshots of a flow for ParaView: one `.vti` file each, and a `.pvd` file that lists them.
#[pyclass(module = "navier.flow")]
pub struct Series(RustSeries);

#[pymethods]
impl Series {
    /// Makes `<stem>.pvd` in a directory that exists. Refuses to replace one.
    #[new]
    fn new(py: Python<'_>, directory: PathBuf, stem: &Bound<'_, PyString>) -> PyResult<Self> {
        let stem = name(stem, "the stem")?;
        py.detach(|| RustSeries::create(directory, stem))
            .map(Self)
            .map_err(not_written)
    }

    /// Creates a new directory and starts a series there. Its parent must
    /// exist. A failed index write can leave the new directory in place.
    #[staticmethod]
    fn in_new_directory(
        py: Python<'_>,
        directory: PathBuf,
        stem: &Bound<'_, PyString>,
    ) -> PyResult<Self> {
        let stem = name(stem, "the stem")?;
        py.detach(|| RustSeries::in_new_directory(directory, stem))
            .map(Self)
            .map_err(not_written)
    }

    /// Adds a snapshot of the velocity and of each of the named `fields`, one value per cell.
    /// At most 1024 fields.
    #[pyo3(signature = (flow, fields=None))]
    fn append(
        &mut self,
        py: Python<'_>,
        flow: PyRef<'_, Flow>,
        fields: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<()> {
        let fields = fields.map(|fields| extract_bounded_entries(fields, "fields", MOST_FIELDS));
        let fields = (fields.transpose()?.into_iter().flatten())
            .map(|(key, field)| {
                let name = name(key.cast()?, "the name of a field")?.to_owned();
                let field = field.cast_into::<Field>().map_err(|_| {
                    PyTypeError::new_err(format!("the field {name:?} must be a Field"))
                })?;
                Ok((name, field))
            })
            .collect::<PyResult<Vec<_>>>()?;
        macro_rules! append {
            ($flow:expr, $dimension:path) => {{
                let fields = (fields.iter())
                    .map(|(name, field)| match field.get().cells() {
                        Some($dimension(cells)) => Ok((name.as_str(), cells)),
                        _ => Err(PyValueError::new_err(format!(
                            "the field {name:?} needs a value for each cell of the flow"
                        ))),
                    })
                    .collect::<PyResult<Vec<_>>>()?;
                let flow = $flow;
                py.detach(|| self.0.append(flow, &fields))
            }};
        }
        match &flow.0 {
            Dim::Two(flow) => append!(flow, Dim::Two),
            Dim::Three(flow) => append!(flow, Dim::Three),
        }
        .map_err(not_written)
    }
}
