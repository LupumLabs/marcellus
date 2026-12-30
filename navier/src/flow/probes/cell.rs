//! Velocity on the same grid as pressure and temperature.

mod pair;

use std::collections::TryReserveError;

use super::advance_index;
use crate::flow::{Cells, Ends, Flow, LayoutMismatch, Velocity};

/// Why a cell-centred velocity component could not be produced.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum CellVelocityError {
    #[error("no axis {axis}: the flow has {axes}")]
    Axis { axis: usize, axes: usize },
    #[error(transparent)]
    Layout(#[from] LayoutMismatch),
    #[error("not enough memory for the cell velocity")]
    Memory(#[from] TryReserveError),
}

/// A closed velocity stores the lower normal wall face as zero. The upper
/// wall has no entry in the component's logical grid.
#[inline]
pub(super) fn face_pair<const D: usize>(
    velocity: &Velocity<D>,
    axis: usize,
    index: [usize; D],
) -> [f64; 2] {
    let layout = velocity.layout();
    pair::faces(
        index[axis],
        layout.cells()[axis],
        layout.ends()[axis] == Ends::Periodic,
        0.0,
        |i| {
            let mut face = index;
            face[axis] = i;
            velocity.faces().get(axis, face).expect("face in layout")
        },
    )
}

#[inline]
pub(in crate::flow) fn centred<const D: usize>(
    velocity: &Velocity<D>,
    axis: usize,
    index: [usize; D],
) -> f64 {
    let [lower, upper] = face_pair(velocity, axis, index);
    lower.midpoint(upper)
}

impl<const D: usize> Flow<D> {
    /// The component along `axis` at every cell centre, as in ParaView.
    ///
    /// Use this for plotting or comparing with a cell scalar. Averaging
    /// opposite faces can erase an alternating mode. For the solver's
    /// energy use [`Self::kinetic_energy`] on the original staggered grid.
    ///
    /// ```
    /// use navier::flow::{Case, FieldAverager, TimeStep};
    /// let mut flow = Case::LidDrivenCavity { reynolds: 100.0 }.build([16, 16])?;
    /// let mut u = flow.cell_velocity(0)?;
    /// let mut mean = FieldAverager::new(flow.layout())?;
    /// let mut run = flow.sample_every(0.25, 4, TimeStep::Cfl(0.8))?;
    /// while let Some(state) = run.next_sample()? {
    ///     state.cell_velocity_into(0, &mut u)?;
    ///     mean.record(&u)?;
    /// }
    /// assert_eq!(mean.samples(), 4);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn cell_velocity(&self, axis: usize) -> Result<Cells<D>, CellVelocityError> {
        if axis >= D {
            return Err(CellVelocityError::Axis { axis, axes: D });
        }
        let mut out = Cells::zeros(self.layout())?;
        self.write_component(axis, &mut out);
        Ok(out)
    }

    /// Like [`Self::cell_velocity`], reusing a cell field without allocating.
    /// A bad axis or mismatched layout leaves `out` unchanged.
    pub fn cell_velocity_into(
        &self,
        axis: usize,
        out: &mut Cells<D>,
    ) -> Result<(), CellVelocityError> {
        if axis >= D {
            return Err(CellVelocityError::Axis { axis, axes: D });
        }
        if out.layout() != self.layout() {
            return Err(LayoutMismatch.into());
        }
        self.write_component(axis, out);
        Ok(())
    }

    fn write_component(&self, axis: usize, out: &mut Cells<D>) {
        let shape = self.layout().cells();
        let mut index = [0; D];
        for value in out.values_mut() {
            *value = centred(self.velocity(), axis, index);
            advance_index(&mut index, shape, None);
        }
    }
}
