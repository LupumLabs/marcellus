use super::*;

fn dot(left: &[f64], right: &[f64]) -> Result<f64, ProjectionError> {
    left.iter().zip(right).try_fold(0.0, |sum, (a, b)| {
        finite(sum + a * b, ProjectionStage::KrylovInnerProduct)
    })
}

fn energy_change(source: &[f64], candidate: &[f64]) -> Result<f64, ProjectionError> {
    let scale = maximum(source).max(maximum(candidate));
    if scale == 0.0 {
        return Ok(0.0);
    }
    let square = |v: &f64| {
        let ratio = v / scale;
        ratio * ratio
    };
    let norm = |values: &[f64]| values.iter().map(square).sum::<f64>();
    let old = norm(source);
    let next = norm(candidate);
    if old == 0.0 {
        return Err(ProjectionError::Arithmetic(
            ProjectionStage::RelativeEnergyScale,
        ));
    }
    finite((next - old) / old, ProjectionStage::RelativeEnergyChange)
}

struct Workspace {
    potential: Vec<f64>,
    residual: Vec<f64>,
    direction: Vec<f64>,
    applied: Vec<f64>,
    gradient: Vec<f64>,
    candidate: Vec<f64>,
    divergence: Vec<f64>,
}

impl Workspace {
    fn new(operator: &Projection2) -> Result<Self, ProjectionError> {
        let cells = operator.grid.cells();
        let faces = operator.grid.face_count();
        Ok(Self {
            potential: zeros(cells)?,
            residual: zeros(cells)?,
            direction: zeros(cells)?,
            applied: zeros(cells)?,
            gradient: zeros(faces)?,
            candidate: zeros(faces)?,
            divergence: zeros(cells)?,
        })
    }

    fn assess(
        &mut self,
        operator: &Projection2,
        source: &[f64],
        budget: &mut ProjectionBudget,
    ) -> Result<(f64, f64), ProjectionError> {
        budget.charge()?;
        operator.gradient(&self.potential, &mut self.gradient)?;
        for ((value, &old), &gradient) in self.candidate.iter_mut().zip(source).zip(&self.gradient)
        {
            *value = finite(old - gradient, ProjectionStage::VelocityCorrection)?;
        }
        operator.divergence(&self.candidate, &mut self.divergence)?;
        Ok((
            maximum(&self.divergence),
            energy_change(source, &self.candidate)?,
        ))
    }
}

pub(super) type SolveOutput<'a> = (Vec<f64>, PressurePotential<'a>, ProjectionReceipt);

pub(super) fn project<'a>(
    operator: &'a Projection2,
    source: &[f64],
    limits: ProjectionLimits,
    budget: &mut ProjectionBudget,
) -> Result<SolveOutput<'a>, ProjectionError> {
    match project_with_checkpoint(operator, source, limits, budget, || {
        Ok::<(), core::convert::Infallible>(())
    }) {
        Ok(result) => result,
        Err(never) => match never {},
    }
}

pub(super) fn project_with_checkpoint<'a, E>(
    operator: &'a Projection2,
    source: &[f64],
    limits: ProjectionLimits,
    budget: &mut ProjectionBudget,
    mut checkpoint: impl FnMut() -> Result<(), E>,
) -> Result<Result<SolveOutput<'a>, ProjectionError>, E> {
    checkpoint()?;
    let start = budget.remaining();
    if let Err(err) = budget.charge() {
        return Ok(Err(err));
    }
    let mut w = match Workspace::new(operator) {
        Ok(w) => w,
        Err(err) => return Ok(Err(err)),
    };
    if let Err(err) = operator.divergence(source, &mut w.divergence) {
        return Ok(Err(err));
    }
    let initial_divergence = maximum(&w.divergence);
    for ((r, d), &value) in w
        .residual
        .iter_mut()
        .zip(&mut w.direction)
        .zip(&w.divergence)
    {
        *r = -value;
        *d = -value;
    }
    // Eliminate the gauge coordinate. The independent check still visits it.
    w.residual[0] = 0.0;
    w.direction[0] = 0.0;
    let (mut divergence, mut energy) = match w.assess(operator, source, budget) {
        Ok(pair) => pair,
        Err(err) => return Ok(Err(err)),
    };
    let mut iterations = 0;
    let mut norm = if divergence > limits.divergence && limits.iterations > 0 {
        match dot(&w.residual, &w.residual) {
            Ok(n) => n,
            Err(err) => return Ok(Err(err)),
        }
    } else {
        0.0
    };
    while divergence > limits.divergence && iterations < limits.iterations {
        checkpoint()?;
        if let Err(err) = budget.charge() {
            return Ok(Err(err));
        }
        if let Err(err) = operator.gradient(&w.direction, &mut w.gradient) {
            return Ok(Err(err));
        }
        if let Err(err) = operator.divergence(&w.gradient, &mut w.applied) {
            return Ok(Err(err));
        }
        for value in &mut w.applied {
            *value = -*value;
        }
        w.applied[0] = 0.0;
        let denominator = match dot(&w.direction, &w.applied) {
            Ok(v) => v,
            Err(err) => return Ok(Err(err)),
        };
        if denominator <= 0.0 || norm <= 0.0 {
            return Ok(Err(ProjectionError::Arithmetic(
                ProjectionStage::KrylovBreakdown,
            )));
        }
        let alpha = match finite(norm / denominator, ProjectionStage::KrylovStep) {
            Ok(v) => v,
            Err(err) => return Ok(Err(err)),
        };
        for i in 1..w.potential.len() {
            w.potential[i] = match finite(
                w.potential[i] + alpha * w.direction[i],
                ProjectionStage::PotentialUpdate,
            ) {
                Ok(v) => v,
                Err(err) => return Ok(Err(err)),
            };
            w.residual[i] = match finite(
                w.residual[i] - alpha * w.applied[i],
                ProjectionStage::ResidualUpdate,
            ) {
                Ok(v) => v,
                Err(err) => return Ok(Err(err)),
            };
        }
        iterations += 1;
        (divergence, energy) = match w.assess(operator, source, budget) {
            Ok(pair) => pair,
            Err(err) => return Ok(Err(err)),
        };
        if divergence <= limits.divergence || iterations == limits.iterations {
            break;
        }
        let next = match dot(&w.residual, &w.residual) {
            Ok(v) => v,
            Err(err) => return Ok(Err(err)),
        };
        let beta = match finite(next / norm, ProjectionStage::KrylovDirectionRatio) {
            Ok(v) => v,
            Err(err) => return Ok(Err(err)),
        };
        for i in 1..w.direction.len() {
            w.direction[i] = match finite(
                w.residual[i] + beta * w.direction[i],
                ProjectionStage::DirectionUpdate,
            ) {
                Ok(v) => v,
                Err(err) => return Ok(Err(err)),
            };
        }
        norm = next;
    }
    if divergence > limits.divergence {
        return Ok(Err(ProjectionError::Residual {
            iterations,
            divergence,
        }));
    }
    if energy > limits.relative_energy_growth {
        return Ok(Err(ProjectionError::Energy {
            actual: energy,
            limit: limits.relative_energy_growth,
        }));
    }
    let receipt = ProjectionReceipt {
        limits,
        iterations,
        phases: start - budget.remaining(),
        initial_divergence,
        final_divergence: divergence,
        relative_energy_change: energy,
    };
    Ok(Ok((
        w.candidate,
        PressurePotential {
            operator,
            values: w.potential,
        },
        receipt,
    )))
}
