//! Copy the committed state. Stages and solver scratch carry no history.

use super::{BodyForce, Carried, Checked, Drag, Equations, Faces, Flow, FlowError, Workspace};

fn copy_faces<const D: usize>(from: &Faces<D>) -> Result<Faces<D>, FlowError> {
    let mut to = Faces::zeros(from.layout())?;
    for ((_, dest), (_, src)) in to.rows_mut().zip(from.rows()) {
        dest.copy_from_slice(src);
    }
    Ok(to)
}

impl<const D: usize> Flow<D> {
    /// Branch an experiment at the current step, with one worker.
    ///
    /// Preserves the clock, fields, wall conditions, drag order, held-face
    /// limit and sampled forcing exactly. No callback runs and the velocity
    /// is not projected again. The two flows can be changed independently.
    ///
    /// Unlike [`Clone::clone`], this never starts a worker pool and returns
    /// [`FlowError::Memory`] if storage for the branch cannot be reserved.
    /// Only immutable transform plans are shared.
    ///
    /// ```
    /// use navier::flow::{Case, TimeStep};
    ///
    /// let mut driven = Case::PlanePoiseuille { reynolds: 10.0, aspect: 2.0 }.build([16, 8])?;
    /// let step = TimeStep::Cfl(0.8);
    /// driven.advance_to(10.0, step)?;
    /// let mut coasting = driven.try_fork()?;
    /// coasting.set_force([0.0; 2])?;
    /// driven.advance_to(11.0, step)?;
    /// coasting.advance_to(11.0, step)?;
    /// assert!(coasting.bulk_velocity()[0] < driven.bulk_velocity()[0]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn try_fork(&self) -> Result<Self, FlowError> {
        let layout = self.layout();
        let eq = &*self.equations;
        let (work, poisson) = Workspace::with_plan(layout, || Ok(eq.poisson.try_fork()?))?;
        let mut drags = Vec::new();
        drags.try_reserve_exact(eq.drags.len())?;
        for drag in &eq.drags {
            drags.push(Drag::from_faces(layout, drag.faces())?);
        }
        let body = self
            .body_force()
            .map(|field| BodyForce::restore(copy_faces(field)?, &drags))
            .transpose()?;
        let equations = Equations {
            viscosity: eq.viscosity,
            force: eq.force,
            drive: eq.drive,
            body,
            drags,
            most_held: eq.most_held,
            drag_rate: eq.drag_rate,
            poisson,
        };
        // Closing restores the ghosts from the physical faces and current walls.
        let velocity = copy_faces(self.velocity.faces())?.close();
        Ok(Self {
            domain: self.domain,
            equations: Checked::new(equations),
            velocity: Checked::new(velocity),
            carried: self.carried.as_ref().map(Carried::try_fork).transpose()?,
            energy: self.energy,
            potential: self.potential,
            time: self.time,
            steps: self.steps,
            work,
        })
    }
}
