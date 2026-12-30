//! The sampled field, its hydrostatic reference and the drag cursor
//! table change only between steps. Stage offsets depend on the velocity.

use std::{array::from_fn, mem::swap, ops::Range};

use navier_core::staggered::{
    Drag, FacesPart, MergedDrags, Scalar, WalledBounds, applied_push_peaks, push_exact,
    walled_push_bounds,
};

use super::{
    Ends, Faces, Flow, FlowError, ONE_LAYOUT, Velocity, Wall,
    scalar::Carried,
    step::{Bound, Scaled, WorkSums},
};

#[derive(Clone)]
struct Bounds<const D: usize> {
    uniform: [f64; D],
    constant_walled: [bool; D],
    peak: [Scaled; D],
}

// Fixed wall normals must not change the reference for a uniform walled load.
struct Extrema<const D: usize> {
    low: [f64; D],
    high: [f64; D],
}

impl<const D: usize> Extrema<D> {
    const EMPTY: Self = Self {
        low: [f64::INFINITY; D],
        high: [f64::NEG_INFINITY; D],
    };

    fn include(&mut self, axis: usize, value: f64) -> Result<(), FlowError> {
        if !value.is_finite() {
            return Err(FlowError::Force { axis, value });
        }
        self.low[axis] = self.low[axis].min(value);
        self.high[axis] = self.high[axis].max(value);
        Ok(())
    }

    fn bounds(self, field: &Faces<D>) -> Bounds<D> {
        let Self { low, high } = self;
        let walled = field.layout().ends().map(|ends| ends != Ends::Periodic);
        let uniform = from_fn(|a| {
            if walled[a] {
                0.0_f64.clamp(low[a], high[a])
            } else {
                0.0
            }
        });
        let constant_walled = from_fn(|a| walled[a] && low[a] == high[a]);
        let peak = from_fn(|a| {
            Scaled::from_abs_diff(high[a], uniform[a])
                .max(Scaled::from_abs_diff(low[a], uniform[a]))
        });
        Bounds {
            uniform,
            constant_walled,
            peak,
        }
    }
}

impl<const D: usize> Bounds<D> {
    fn sample(
        field: &mut Faces<D>,
        mut force: impl FnMut(usize, [f64; D]) -> f64,
    ) -> Result<Self, FlowError> {
        let mut extrema = Extrema::EMPTY;
        let mut checked = Ok(());
        field.resample(|axis, position| {
            if checked.is_err() {
                return 0.0;
            }
            let value = force(axis, position);
            checked = extrema.include(axis, value);
            value
        });
        checked?;
        Ok(extrema.bounds(field))
    }
}

#[derive(Clone)]
pub(super) struct BodyForce<const D: usize> {
    field: Faces<D>,
    bounds: Bounds<D>,
    drags: MergedDrags<D>,
}

impl<const D: usize> Flow<D> {
    /// Adds a spatial acceleration in m/s² to the uniform [`Flow::force`].
    /// See [`Flow::set_body_force`] for sampling and replacement.
    pub fn with_body_force(
        mut self,
        force: impl FnMut(usize, [f64; D]) -> f64,
    ) -> Result<Self, FlowError> {
        self.set_body_force(force)?;
        Ok(self)
    }

    /// Replaces the spatial acceleration at a step boundary. Calls
    /// `force(axis, position)` on moving faces in row order, stopping at
    /// the first nonfinite value. Wall-normal faces remain zero.
    ///
    /// The first attachment allocates. Replacements reuse the stage scratch.
    /// On error the old field, step limit and drags are unchanged.
    pub fn set_body_force(
        &mut self,
        force: impl FnMut(usize, [f64; D]) -> f64,
    ) -> Result<(), FlowError> {
        let bounds = Bounds::sample(&mut self.work.rate, force)?;
        if let Some(body) = &mut self.equations.body {
            swap(&mut body.field, &mut self.work.rate);
            body.bounds = bounds;
        } else {
            let layout = self.velocity.layout();
            let mut field = Faces::zeros(layout)?;
            let drags = MergedDrags::new(layout, &self.equations.drags)?;
            if let Some(pool) = &mut self.work.pool
                && layout.ends() != [Ends::Periodic; D]
            {
                pool.ensure_bounds()?;
            }
            swap(&mut field, &mut self.work.rate);
            self.equations.body = Some(BodyForce {
                field,
                bounds,
                drags,
            });
        }
        Ok(())
    }

    /// Drops the sampled field and its drag table. Attaching again allocates.
    /// The uniform force and the drags themselves are unchanged.
    pub fn clear_body_force(&mut self) {
        self.equations.body = None;
    }

    /// The sampled acceleration in m/s², before removing any hydrostatic offset.
    pub fn body_force(&self) -> Option<&Faces<D>> {
        self.equations.body.as_ref().map(|body| &body.field)
    }
}

fn buoyancy<const D: usize>(
    carried: Option<(&Carried<D>, f64)>,
) -> Option<(&Scalar<D>, [f64; D], f64)> {
    carried.map(|(c, neutral)| (c.walled(), c.buoyancy(), neutral))
}

impl<const D: usize> BodyForce<D> {
    /// The field has zero wall normals and the same layout as the drags.
    pub(super) fn restore(field: Faces<D>, drags: &[Drag<D>]) -> Result<Self, FlowError> {
        let mut extrema = Extrema::EMPTY;
        for (axis, row) in field.moving_rows() {
            for &value in row {
                extrema.include(axis, value)?;
            }
        }
        Ok(Self {
            bounds: extrema.bounds(&field),
            drags: MergedDrags::new(field.layout(), drags)?,
            field,
        })
    }

    pub(super) fn update_drags(&mut self, drags: &[Drag<D>]) -> Result<(), FlowError> {
        self.drags = MergedDrags::new(self.field.layout(), drags)?;
        Ok(())
    }

    pub(super) fn set_wall_velocity(&mut self, axis: usize, wall: Wall, velocity: [f64; D]) {
        self.field
            .set_wall_velocity(axis, wall, velocity)
            .expect(ONE_LAYOUT);
        self.drags
            .set_wall_velocity(axis, wall, velocity)
            .expect(ONE_LAYOUT);
    }

    pub(super) fn peaks(&self) -> [Scaled; D] {
        self.bounds.peak
    }

    pub(super) fn applied_peaks(
        &self,
        velocity: &Velocity<D>,
        drive: [f64; D],
        carried: Option<&Carried<D>>,
    ) -> [Scaled; D] {
        applied_push_peaks(
            velocity,
            drive,
            &self.field,
            self.bounds.constant_walled,
            buoyancy(carried.map(|c| (c, c.neutral()))),
            Some(&self.drags),
        )
        .expect(ONE_LAYOUT)
        .map(Scaled::from_f64)
    }

    pub(super) fn has_walls(&self) -> bool {
        self.field.layout().ends() != [Ends::Periodic; D]
    }

    pub(super) fn bounds(
        &self,
        velocity: &Velocity<D>,
        carried: Option<(&Carried<D>, f64)>,
        layers: Range<usize>,
    ) -> [WalledBounds; D] {
        walled_push_bounds(
            velocity,
            &self.field,
            self.bounds.constant_walled,
            buoyancy(carried),
            Some(&self.drags),
            layers,
        )
        .expect(ONE_LAYOUT)
    }

    pub(super) fn push(
        &self,
        velocity: &Velocity<D>,
        stage: super::StageForcing<'_, D>,
        rate: &mut FacesPart<'_, D>,
        work: &mut WorkSums,
    ) {
        push_exact(
            velocity,
            stage.drive,
            &self.field,
            self.bounds.uniform,
            self.bounds.constant_walled,
            stage.offsets,
            buoyancy(stage.carried),
            Some(&self.drags),
            rate,
            |terms| {
                let (weight, u) = (stage.weight, terms.velocity);
                work.force.add_scaled_exact(weight, terms.force, u);
                work.buoyancy.add_scaled_exact(weight, terms.buoyancy, u);
                work.drag.add_scaled_exact(weight, terms.drag, u);
                work.driven.add_scaled_product(weight, terms.applied(), u);
            },
        )
        .expect(ONE_LAYOUT);
    }
}
