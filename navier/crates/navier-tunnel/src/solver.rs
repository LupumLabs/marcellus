use crate::domain::{OUTLET, OUTLET_CONDUCTANCE, inverse_diagonal};
use crate::{Diagnostics, Domain, Error, Face, Flow};

/// Budget and convergence criteria for the finite-volume solve.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SolverOptions {
    pub max_iterations: usize,
    /// Upper bound on both the maximum normalized imbalance at any fluid cell
    /// and the relative imbalance between total opening fluxes.
    pub tolerance: f64,
}

impl Default for SolverOptions {
    fn default() -> Self {
        Self {
            max_iterations: 2_000,
            tolerance: 1.0e-9,
        }
    }
}

/// Solves the stationary tunnel with a finite, strictly positive inlet speed.
///
/// The dimensionless potential is the uniform-flow potential plus a correction.
/// We solve for the correction with diagonally preconditioned conjugate gradients
/// and recompute the conservation residual from the returned face velocities.
pub fn solve(domain: Domain, inlet_speed_m_s: f64, options: SolverOptions) -> Result<Flow, Error> {
    if !inlet_speed_m_s.is_finite() || inlet_speed_m_s <= 0.0 {
        return Err(Error::InvalidInletSpeed);
    }
    if options.max_iterations == 0 || !(options.tolerance > 0.0 && options.tolerance < 1.0) {
        return Err(Error::InvalidSolverOptions);
    }
    let h = domain.grid.cell_size_m();
    let divergence_scale = inlet_speed_m_s / h;
    let face_flux_scale = inlet_speed_m_s * (h * h);
    let inlet_flux = domain.inlet_face_count() as f64 * face_flux_scale;
    if !divergence_scale.is_finite()
        || divergence_scale == 0.0
        || !inlet_flux.is_finite()
        || face_flux_scale == 0.0
    {
        return Err(Error::UnrepresentableFlow);
    }

    let (correction, iterations, audit) = solve_correction(&domain, options)?;
    let outlet_flux = (1.0 + audit.relative_outlet_change) * inlet_flux;
    if !(audit.max_abs_face_speed * inlet_speed_m_s).is_finite() || !outlet_flux.is_finite() {
        return Err(Error::UnrepresentableFlow);
    }
    let active_fluid_cells = domain.stencils.iter().filter(|&&cell| cell != 0).count();
    let solid_cells = domain.solid_mask().iter().filter(|&&solid| solid).count();
    let diagnostics = Diagnostics {
        iterations,
        active_fluid_cells,
        solid_cells,
        enclosed_fluid_cells: domain.grid.cell_count() - active_fluid_cells - solid_cells,
        inlet_flux_m3_s: inlet_flux,
        outlet_flux_m3_s: outlet_flux,
        relative_flux_imbalance: audit.relative_outlet_change.abs(),
        max_normalized_cell_flux_imbalance: audit.max_normalized_cell_flux_imbalance,
        max_abs_divergence_s_inv: audit.max_normalized_cell_flux_imbalance * divergence_scale,
    };
    Ok(Flow {
        domain,
        correction,
        inlet_speed_m_s,
        diagnostics,
    })
}

fn solve_correction(
    domain: &Domain,
    options: SolverOptions,
) -> Result<(Vec<f64>, usize, Audit), Error> {
    let count = domain.grid.cell_count();
    let mut correction = vec![0.0; count];
    let mut residual = vec![0.0; count];
    let initial = audit_face_flux(domain, &correction, &mut residual)?;
    if initial.accepts(options.tolerance) {
        return Ok((correction, 0, initial));
    }
    let mut applied = vec![0.0; count];
    let mut direction = vec![0.0; count];
    update_direction(domain, &residual, 0.0, &mut direction);
    let mut residual_norm = preconditioned_square_norm(domain, &residual);

    for iteration in 1..=options.max_iterations {
        apply_operator(domain, &direction, &mut applied);
        let curvature: f64 = direction.iter().zip(&applied).map(|(&p, &a)| p * a).sum();
        if !(curvature.is_finite() && curvature > 0.0) {
            return Err(Error::SolverBreakdown);
        }
        let step = residual_norm / curvature;
        if !(step.is_finite() && step > 0.0) {
            return Err(Error::SolverBreakdown);
        }
        let mut recursive_max = 0.0_f64;
        for index in 0..count {
            correction[index] += step * direction[index];
            residual[index] -= step * applied[index];
            recursive_max = recursive_max.max(residual[index].abs());
        }
        let candidate = recursive_max <= options.tolerance
            && domain.relative_outlet_change(&correction).abs() <= options.tolerance;
        if candidate || iteration == options.max_iterations {
            let audit = audit_face_flux(domain, &correction, &mut residual)?;
            if audit.accepts(options.tolerance) {
                return Ok((correction, iteration, audit));
            }
            if iteration == options.max_iterations {
                return Err(Error::IterationLimit {
                    iterations: iteration,
                    max_normalized_cell_flux_imbalance: audit.max_normalized_cell_flux_imbalance,
                    relative_flux_imbalance: audit.relative_outlet_change.abs(),
                });
            }
            // The recurrence drifted from the face residual. Restart from the
            // residual measured on the current correction field.
            update_direction(domain, &residual, 0.0, &mut direction);
            residual_norm = preconditioned_square_norm(domain, &residual);
        } else {
            let next_norm = preconditioned_square_norm(domain, &residual);
            update_direction(domain, &residual, next_norm / residual_norm, &mut direction);
            residual_norm = next_norm;
        }
    }
    unreachable!("the final iteration audits and returns")
}

/// The negative discrete Laplacian. The outlet contributes twice the interior
/// face coefficient because its potential is half a cell from the center.
fn apply_operator(domain: &Domain, input: &[f64], output: &mut [f64]) {
    for (index, (&stencil, value)) in domain.stencils.iter().zip(output).enumerate() {
        let center = input[index];
        let mut sum = 0.0;
        for face in Face::ALL {
            if stencil & face.bit() != 0 {
                sum += center - input[domain.grid.neighbor_index(index, face)];
            }
        }
        if stencil & OUTLET != 0 {
            sum += f64::from(OUTLET_CONDUCTANCE) * center;
        }
        *value = sum;
    }
}

fn update_direction(domain: &Domain, residual: &[f64], memory: f64, direction: &mut [f64]) {
    for ((&stencil, &r), p) in domain.stencils.iter().zip(residual).zip(direction) {
        *p = inverse_diagonal(stencil) * r + memory * *p;
    }
}

fn preconditioned_square_norm(domain: &Domain, residual: &[f64]) -> f64 {
    domain
        .stencils
        .iter()
        .zip(residual)
        .map(|(&stencil, &r)| inverse_diagonal(stencil) * r * r)
        .sum()
}

struct Audit {
    max_normalized_cell_flux_imbalance: f64,
    relative_outlet_change: f64,
    max_abs_face_speed: f64,
}

impl Audit {
    fn accepts(&self, tolerance: f64) -> bool {
        self.max_normalized_cell_flux_imbalance <= tolerance
            && self.relative_outlet_change.abs() <= tolerance
    }
}

fn audit_face_flux(
    domain: &Domain,
    correction: &[f64],
    residual: &mut [f64],
) -> Result<Audit, Error> {
    let mut audit = Audit {
        max_normalized_cell_flux_imbalance: 0.0,
        relative_outlet_change: domain.relative_outlet_change(correction),
        max_abs_face_speed: 0.0,
    };
    for (index, (&stencil, r)) in domain.stencils.iter().zip(residual).enumerate() {
        *r = 0.0;
        if stencil != 0 {
            for face in Face::ALL {
                let velocity = domain.normalized_face_velocity(correction, index, face);
                *r += velocity;
                audit.max_abs_face_speed = audit.max_abs_face_speed.max(velocity.abs());
            }
            if !r.is_finite() {
                return Err(Error::SolverBreakdown);
            }
        }
        audit.max_normalized_cell_flux_imbalance =
            audit.max_normalized_cell_flux_imbalance.max(r.abs());
    }
    if !audit.relative_outlet_change.is_finite() {
        return Err(Error::SolverBreakdown);
    }
    Ok(audit)
}
