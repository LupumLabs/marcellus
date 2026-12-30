//! Values on a grid.

use std::collections::TryReserveError;

use navier::flow::{Cells, Faces, Layout};
use pyo3::{
    exceptions::PyValueError,
    prelude::*,
    types::{PyBytes, PyTuple},
};

use super::{Dim, Whole, each, no_memory};
use crate::convert::try_clone_slice;

/// One number for each cell or face of a grid, in the order of its indices: the last axis
/// varies fastest.
#[pyclass(frozen, module = "navier.flow")]
pub struct Field(Values);

enum Values {
    Cells(Dim<Cells<2>, Cells<3>>),
    /// A lower-face component in grid order, without ghost rows.
    Faces {
        layout: Grid,
        axis: usize,
        values: Vec<f64>,
    },
}

type Grid = Dim<Layout<2>, Layout<3>>;

impl From<Layout<2>> for Grid {
    fn from(layout: Layout<2>) -> Self {
        Self::Two(layout)
    }
}

impl From<Layout<3>> for Grid {
    fn from(layout: Layout<3>) -> Self {
        Self::Three(layout)
    }
}

impl From<Cells<2>> for Field {
    fn from(cells: Cells<2>) -> Self {
        Self(Values::Cells(Dim::Two(cells)))
    }
}

impl From<Cells<3>> for Field {
    fn from(cells: Cells<3>) -> Self {
        Self(Values::Cells(Dim::Three(cells)))
    }
}

impl Field {
    pub(super) fn copy<const D: usize>(cells: &Cells<D>) -> Result<Self, TryReserveError>
    where
        Self: From<Cells<D>>,
    {
        let mut copy = Cells::zeros(cells.layout())?;
        copy.values_mut().copy_from_slice(cells.values());
        Ok(copy.into())
    }

    pub(super) fn component<const D: usize>(
        faces: &Faces<D>,
        axis: usize,
    ) -> Result<Self, TryReserveError>
    where
        Grid: From<Layout<D>>,
    {
        debug_assert!(axis < D);
        let layout = *faces.layout();
        let mut values = Vec::new();
        values.try_reserve_exact(layout.cells().iter().product())?;
        let rows = faces.rows().filter(|&(b, _)| b == axis);
        rows.for_each(|(_, row)| values.extend_from_slice(row));
        Ok(Self(Values::Faces {
            layout: layout.into(),
            axis,
            values,
        }))
    }

    /// `None` if the values belong to faces.
    pub(super) fn cells(&self) -> Option<&Dim<Cells<2>, Cells<3>>> {
        match &self.0 {
            Values::Cells(cells) => Some(cells),
            Values::Faces { .. } => None,
        }
    }

    fn slice(&self) -> &[f64] {
        match &self.0 {
            Values::Cells(cells) => each!(cells, cells => cells.values()),
            Values::Faces { values, .. } => values,
        }
    }
}

fn coordinates<const D: usize>(
    layout: &Layout<D>,
    axis: usize,
    face_axis: Option<usize>,
) -> PyResult<Vec<f64>> {
    let Some(&count) = layout.cells().get(axis) else {
        return Err(PyValueError::new_err(format!(
            "no axis {axis}: the field has {D}"
        )));
    };
    let mut positions = Vec::new();
    positions.try_reserve_exact(count).map_err(no_memory)?;
    for i in 0..count {
        let mut index = [0; D];
        index[axis] = i;
        let point = match face_axis {
            None => layout.cell_position(index),
            Some(normal) => layout.face_position(normal, index),
        };
        positions.push(point[axis]);
    }
    Ok(positions)
}

#[pymethods]
impl Field {
    /// How many entries there are along each axis.
    #[getter]
    fn shape<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        match &self.0 {
            Values::Cells(cells) => each!(cells, cells => PyTuple::new(py, cells.layout().cells())),
            Values::Faces { layout, .. } => each!(layout, grid => PyTuple::new(py, grid.cells())),
        }
    }

    /// Axis normal to the sampled faces, or `None` for cell data.
    #[getter]
    fn face_axis(&self) -> Option<usize> {
        match &self.0 {
            Values::Cells(_) => None,
            Values::Faces { axis, .. } => Some(*axis),
        }
    }

    /// Physical coordinates along one axis in the order of the array.
    /// A face component starts at zero along its normal, with no upper ghost entry.
    fn positions(&self, axis: Whole) -> PyResult<Vec<f64>> {
        let axis = axis.0;
        match &self.0 {
            Values::Cells(cells) => each!(cells, c => coordinates(c.layout(), axis, None)),
            Values::Faces {
                layout,
                axis: normal,
                ..
            } => each!(layout, l => coordinates(l, axis, Some(*normal))),
        }
    }

    /// All entries in one flat list.
    fn values(&self) -> PyResult<Vec<f64>> {
        try_clone_slice(self.slice(), "field")
    }

    /// All entries as native doubles, which `numpy.frombuffer(field.tobytes())` reads.
    fn tobytes<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyBytes>> {
        let values = self.slice();
        PyBytes::new_with(py, size_of_val(values), |bytes| {
            for (bytes, value) in bytes.as_chunks_mut().0.iter_mut().zip(values) {
                *bytes = value.to_ne_bytes();
            }
            Ok(())
        })
    }

    fn __len__(&self) -> usize {
        self.slice().len()
    }
}
