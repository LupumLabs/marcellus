use super::{
    Axis3, Integer, Interval, PatchOrientation3, PatchTraction3Component, PatchTraction3Error,
    PatchWeight3, PeriodicPatch3, Stokes3Budget, kernel,
};
use crate::cartesian::Grid3;

/// A borrowed view of operands prepared by one patch observation.
pub(super) struct PreparedPatch<'r> {
    pub(super) grid: &'r Grid3,
    pub(super) patch: PeriodicPatch3,
    pub(super) lengths: [u64; 2],
    pub(super) pressure: &'r Integer,
    pub(super) samples: &'r [[u64; 3]],
    pub(super) tables: [&'r [[PatchWeight3; 2]]; 3],
}

impl PreparedPatch<'_> {
    pub(super) fn evaluate(
        &self,
        budget: &mut Stokes3Budget,
    ) -> Result<[PatchTraction3Component; 3], PatchTraction3Error> {
        let mut x = Interval::zero();
        let mut y = Interval::zero();
        let mut z = Interval::zero();
        let count = self.samples.len();
        let mut cell = 0;
        let mut refused = None;
        while cell < count {
            match self.push_cell((&x, &y, &z), cell, budget) {
                Ok(next) => {
                    (x, y, z) = next;
                    cell += 1;
                }
                Err(error) => {
                    refused = Some(error);
                    cell = count;
                }
            }
        }
        if let Some(error) = refused {
            return Err(error);
        }
        budget.charge(2)?;
        let gauge = kernel::gauge(
            self.pressure,
            self.lengths,
            self.patch.spans,
            self.grid.cells(),
        )?;
        match self.patch.axis {
            Axis3::X => x = x.add(&gauge)?,
            Axis3::Y => y = y.add(&gauge)?,
            Axis3::Z => z = z.add(&gauge)?,
        }
        Ok([
            finish_component(x, self.patch.orientation, budget)?,
            finish_component(y, self.patch.orientation, budget)?,
            finish_component(z, self.patch.orientation, budget)?,
        ])
    }

    fn push_cell(
        &self,
        sums: (&Interval, &Interval, &Interval),
        cell: usize,
        budget: &mut Stokes3Budget,
    ) -> Result<(Interval, Interval, Interval), PatchTraction3Error> {
        let coordinates = self
            .grid
            .coordinates(cell)
            .ok_or(PatchTraction3Error::Geometry)?;
        let [u, v, w] = self.samples[cell];
        Ok((
            self.push(sums.0, u, coordinates, Axis3::X, budget)?,
            self.push(sums.1, v, coordinates, Axis3::Y, budget)?,
            self.push(sums.2, w, coordinates, Axis3::Z, budget)?,
        ))
    }

    fn push(
        &self,
        sum: &Interval,
        word: u64,
        coordinates: [usize; 3],
        component: Axis3,
        budget: &mut Stokes3Budget,
    ) -> Result<Interval, PatchTraction3Error> {
        budget.charge(1)?;
        let normal = self.patch.axis;
        let weights = [
            self.tables[0][coordinates[0]][weight_slot(Axis3::X, component, normal)],
            self.tables[1][coordinates[1]][weight_slot(Axis3::Y, component, normal)],
            self.tables[2][coordinates[2]][weight_slot(Axis3::Z, component, normal)],
        ];
        sum.add(&kernel::term(word, self.lengths, weights)?)
    }
}

fn weight_slot(axis: Axis3, component: Axis3, normal: Axis3) -> usize {
    if component != normal && (axis == component || axis == normal) {
        1
    } else {
        0
    }
}

fn finish_component(
    interval: Interval,
    orientation: PatchOrientation3,
    budget: &mut Stokes3Budget,
) -> Result<PatchTraction3Component, PatchTraction3Error> {
    budget.charge(2)?;
    let interval = if orientation == PatchOrientation3::Negative {
        interval.negate()
    } else {
        interval
    };
    let (center, radius) = interval.rounded()?;
    Ok(PatchTraction3Component {
        center,
        radius,
        interval,
    })
}
