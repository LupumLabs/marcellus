//! Located symmetric kinematic stress and its periodic MAC force/work account.
//!
//! Inverse spacings and solver viscous rates are independently stored words.
//! Their coefficient discrepancy is retained; no native exact equality follows
//! from a small measured force or work defect.

use super::{Axis3, Scaled, Stokes3Budget, Stokes3Error, StokesFrame3};
use crate::reference::triple::Term;

mod patch;
mod words;
#[cfg(test)]
pub(super) use patch::normal_sample_bound::{
    Error as SampleBoundError, within_absolute_limit as within_sample_limit,
};
pub use patch::{
    ExactRational3, InitialPressure3, InitialPressure3Error, InitialPressureCosine3,
    InitialPressureInterval3, InitialPressureTraction3, InitialSineMode3, initial_pressure3,
};
pub use patch::{
    PatchOrientation3, PatchTraction3, PatchTraction3Component, PatchTraction3Cost,
    PatchTraction3Error, PatchTraction3Limits, PatchWeight3, PeriodicPatch3, RationalTurn3,
    TurnSpan3,
};

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];
const PAIRS: [(usize, usize); 3] = [(0, 1), (0, 2), (1, 2)];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stress3Stage {
    Normal,
    Shear,
    Force,
    Closure,
    Work,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum Stress3Error {
    #[error("stress cell index {index} is outside {count} cells")]
    Cell { index: usize, count: usize },
    #[error("stress face index {index} is outside {count} faces")]
    Face { index: usize, count: usize },
    #[error("unrepresentable periodic stress arithmetic during {0:?}")]
    Arithmetic(Stress3Stage),
    #[error(transparent)]
    Stokes(#[from] Stokes3Error),
}

/// An immutable view of one complete frame, with no tensor-field allocation.
///
/// Normal stresses use the frame's cell-zero pressure gauge, in m²/s². Shears
/// are on edges, so the six components are not one colocated tensor sample.
/// The frame may be an admitted initial frame or a prepared candidate; this
/// view grants no provenance, incompressibility or installation authority.
///
/// ```compile_fail,E0506
/// use navier::cartesian::StokesState3;
/// fn replace<'a>(state: &mut StokesState3<'a>, replacement: StokesState3<'a>) {
///     let stress = state.current().stress_flux();
///     *state = replacement;
///     let _ = stress.frame();
/// }
/// ```
#[derive(Debug)]
pub struct StaggeredStress3<'f, 'a> {
    frame: &'f StokesFrame3<'a>,
}

/// Finite acceleration readouts, in m/s², from one admitted face row.
///
/// `force = solver_force + gradient_divergence + coefficient_correction`
/// holds in exact arithmetic. `closure_defect` measures its native evaluation.
#[derive(Debug, Clone, Copy)]
pub struct Stress3Force {
    force: f64,
    solver_force: f64,
    gradient_divergence: f64,
    coefficient_correction: f64,
    closure_defect: f64,
}

impl Stress3Force {
    pub fn force(&self) -> f64 {
        self.force
    }
    /// Evaluation of the actual stored-rate operator `A_r u - G_s p`.
    pub fn solver_force(&self) -> f64 {
        self.solver_force
    }
    /// Includes viscosity: `nu * G_s D_s u`.
    pub fn gradient_divergence(&self) -> f64 {
        self.gradient_divergence
    }
    /// Signed `sum_b (nu*s_b*s_b - r_b) * second_jump_b(u)`.
    pub fn coefficient_correction(&self) -> f64 {
        self.coefficient_correction
    }
    pub fn closure_defect(&self) -> f64 {
        self.closure_defect
    }
}

/// Finite volume-weighted power per density, in m⁵/s³, plus force maxima.
///
/// Both signed defects are measured before the final rounding of individual
/// reported sums. They are diagnostics, not rigorous rounding/error bounds.
#[derive(Debug, Clone, Copy)]
pub struct Stress3Balance {
    stress_power: f64,
    pressure_power: f64,
    symmetric_strain_dissipation: f64,
    solver_dissipation: f64,
    divergence_dissipation: f64,
    coefficient_dissipation: f64,
    integration_by_parts_defect: f64,
    dissipation_decomposition_defect: f64,
    maximum_force_closure_defect: f64,
    maximum_gradient_divergence: f64,
    maximum_coefficient_correction: f64,
}

impl Stress3Balance {
    pub fn stress_power(&self) -> f64 {
        self.stress_power
    }
    pub fn pressure_power(&self) -> f64 {
        self.pressure_power
    }
    pub fn symmetric_strain_dissipation(&self) -> f64 {
        self.symmetric_strain_dissipation
    }
    pub fn solver_dissipation(&self) -> f64 {
        self.solver_dissipation
    }
    /// Positive `volume * nu * sum_cells (D_s u)^2`.
    pub fn divergence_dissipation(&self) -> f64 {
        self.divergence_dissipation
    }
    /// Signed `volume * sum_component,cell,b (nu*s_b*s_b-r_b)*jump_b(u)^2`.
    pub fn coefficient_dissipation(&self) -> f64 {
        self.coefficient_dissipation
    }
    /// `stress_power - pressure_power + symmetric_strain_dissipation`.
    pub fn integration_by_parts_defect(&self) -> f64 {
        self.integration_by_parts_defect
    }
    /// `symmetric - solver - divergence - coefficient` dissipation.
    pub fn dissipation_decomposition_defect(&self) -> f64 {
        self.dissipation_decomposition_defect
    }
    /// Acceleration maxima below are in m/s².
    pub fn maximum_force_closure_defect(&self) -> f64 {
        self.maximum_force_closure_defect
    }
    pub fn maximum_gradient_divergence(&self) -> f64 {
        self.maximum_gradient_divergence
    }
    pub fn maximum_coefficient_correction(&self) -> f64 {
        self.maximum_coefficient_correction
    }
}

impl<'a> StokesFrame3<'a> {
    /// Borrow this frame's located symmetric stress in the solver pressure gauge.
    pub fn stress_flux(&self) -> StaggeredStress3<'_, 'a> {
        StaggeredStress3 { frame: self }
    }
}

impl<'f, 'a> StaggeredStress3<'f, 'a> {
    pub fn frame(&self) -> &'f StokesFrame3<'a> {
        self.frame
    }

    /// Exact symbolic `nu*s_axis*s_axis - r_axis` from the owned operator words.
    ///
    /// Evaluate with `reference::triple::evaluate` to retain every product bit.
    /// No rounded product is substituted for the three original factors.
    /// This fixed two-term capture allocates nothing and spends no work credit.
    pub fn coefficient_terms(&self, axis: Axis3) -> [Term; 2] {
        let op = self.frame.velocity.operator;
        let s = op.inverse_spacing[axis.index()].to_bits();
        words::coefficient_terms(op.viscosity.to_bits(), s, op.rates[axis.index()].to_bits())
    }

    /// Cell-centered `[xx, yy, zz]` stresses, in m²/s². Costs one work credit.
    pub fn normal(
        &self,
        cell: usize,
        budget: &mut Stokes3Budget,
    ) -> Result<[f64; 3], Stress3Error> {
        self.admit_cell(cell)?;
        budget.charge(1)?;
        Ok([
            self.normal_value(cell, 0)?,
            self.normal_value(cell, 1)?,
            self.normal_value(cell, 2)?,
        ])
    }

    /// `[xy, xz, yz]` at the respective positive pair-edges of `cell`, in m²/s².
    ///
    /// For pair `(a,b)`, the edge is half a spacing ahead of the cell center in
    /// both axes. Each seam edge occurs once. Costs one work credit.
    pub fn shear(&self, cell: usize, budget: &mut Stokes3Budget) -> Result<[f64; 3], Stress3Error> {
        self.admit_cell(cell)?;
        budget.charge(1)?;
        Ok([
            self.shear_value(cell, 0, 1)?,
            self.shear_value(cell, 0, 2)?,
            self.shear_value(cell, 1, 2)?,
        ])
    }

    /// Divergence of the returned normal/shear stresses at a velocity face.
    ///
    /// Face order is the frame's X/Y/Z component blocks. Costs one work credit;
    /// the row has fixed stencil size, including its coefficient and force closure.
    pub fn force(
        &self,
        face: usize,
        budget: &mut Stokes3Budget,
    ) -> Result<Stress3Force, Stress3Error> {
        let count = self.frame.velocity.operator.grid.face_count();
        if face >= count {
            return Err(Stress3Error::Face { index: face, count });
        }
        budget.charge(1)?;
        self.force_row(face)
    }

    /// Stream the complete periodic force/work account with constant storage.
    ///
    /// Costs one credit per cell: three fixed force stencils and the located
    /// strain/pressure account. Cancellation is polled before every cell. This
    /// is a kernel-row allowance, not a CPU, wall-clock or RSS bound. Refusal
    /// returns no partial account, leaves the frame untouched and refunds no work.
    pub fn measure(&self, budget: &mut Stokes3Budget) -> Result<Stress3Balance, Stress3Error> {
        let op = self.frame.velocity.operator;
        let n = op.grid.cells();
        let volume = op.grid.cell_volume();
        // Stress power, pressure power, symmetric, solver, divergence, coefficient.
        let mut sums = [None; 6];
        let mut maximum_force_closure_defect = 0.0_f64;
        let mut maximum_gradient_divergence = 0.0_f64;
        let mut maximum_coefficient_correction = 0.0_f64;
        for cell in 0..n {
            budget.charge(1)?;
            let divergence = self.divergence(cell);
            add(
                &mut sums[1],
                multiply(
                    product(&[volume, self.frame.pressure.values[cell]]),
                    divergence,
                ),
            );
            add(
                &mut sums[4],
                square(divergence, product(&[volume, op.viscosity])),
            );
            for a in 0..3 {
                let face = a * n + cell;
                let row = self.force_row(face)?;
                maximum_force_closure_defect =
                    maximum_force_closure_defect.max(row.closure_defect.abs());
                maximum_gradient_divergence =
                    maximum_gradient_divergence.max(row.gradient_divergence.abs());
                maximum_coefficient_correction =
                    maximum_coefficient_correction.max(row.coefficient_correction.abs());
                add(
                    &mut sums[0],
                    product(&[volume, self.frame.velocity.values[face], row.force]),
                );
                add(
                    &mut sums[2],
                    square(
                        self.derivative(a, cell, a, false),
                        product(&[volume, 2.0, op.viscosity]),
                    ),
                );
                for (b, &rate) in op.rates.iter().enumerate() {
                    let jump = self.jump(a, cell, b, true);
                    add(&mut sums[3], square(jump, product(&[volume, rate])));
                    add(
                        &mut sums[5],
                        square(jump, multiply(Scaled::word(volume), self.coefficient(b))),
                    );
                }
            }
            for (a, b) in PAIRS {
                let symmetric = Scaled::total([
                    self.derivative(a, cell, b, true),
                    self.derivative(b, cell, a, true),
                ]);
                add(
                    &mut sums[2],
                    square(symmetric, product(&[volume, op.viscosity])),
                );
            }
        }
        let integration_by_parts_defect = round(
            Scaled::total([sums[0], sums[1].map(Scaled::neg), sums[2]]),
            Stress3Stage::Work,
        )?;
        let dissipation_decomposition_defect = round(
            Scaled::total([
                sums[2],
                sums[3].map(Scaled::neg),
                sums[4].map(Scaled::neg),
                sums[5].map(Scaled::neg),
            ]),
            Stress3Stage::Work,
        )?;
        Ok(Stress3Balance {
            stress_power: round(sums[0], Stress3Stage::Work)?,
            pressure_power: round(sums[1], Stress3Stage::Work)?,
            symmetric_strain_dissipation: round(sums[2], Stress3Stage::Work)?,
            solver_dissipation: round(sums[3], Stress3Stage::Work)?,
            divergence_dissipation: round(sums[4], Stress3Stage::Work)?,
            coefficient_dissipation: round(sums[5], Stress3Stage::Work)?,
            integration_by_parts_defect,
            dissipation_decomposition_defect,
            maximum_force_closure_defect,
            maximum_gradient_divergence,
            maximum_coefficient_correction,
        })
    }

    fn admit_cell(&self, cell: usize) -> Result<(), Stress3Error> {
        let count = self.frame.velocity.operator.grid.cells();
        if cell < count {
            Ok(())
        } else {
            Err(Stress3Error::Cell { index: cell, count })
        }
    }

    fn jump(&self, component: usize, cell: usize, axis: usize, forward: bool) -> Option<Scaled> {
        let pair = self
            .frame
            .velocity
            .operator
            .grid
            .stress_velocity_pair(cell, AXES[component], AXES[axis], forward)
            .expect("admitted stress difference");
        let u = &self.frame.velocity.values;
        Scaled::sum(u[pair.positive()], -u[pair.negative()])
    }

    fn derivative(
        &self,
        component: usize,
        cell: usize,
        axis: usize,
        forward: bool,
    ) -> Option<Scaled> {
        self.jump(component, cell, axis, forward).map(|jump| {
            jump.mul(Scaled::new(
                self.frame.velocity.operator.inverse_spacing[axis],
            ))
        })
    }

    fn divergence(&self, cell: usize) -> Option<Scaled> {
        Scaled::total((0..3).map(|a| self.derivative(a, cell, a, false)))
    }

    fn coefficient(&self, axis: usize) -> Option<Scaled> {
        let op = self.frame.velocity.operator;
        Scaled::total([
            product(&[
                op.viscosity,
                op.inverse_spacing[axis],
                op.inverse_spacing[axis],
            ]),
            Scaled::word(-op.rates[axis]),
        ])
    }

    fn normal_value(&self, cell: usize, axis: usize) -> Result<f64, Stress3Error> {
        round(
            Scaled::total([
                multiply(
                    product(&[2.0, self.frame.velocity.operator.viscosity]),
                    self.derivative(axis, cell, axis, false),
                ),
                Scaled::word(-self.frame.pressure.values[cell]),
            ]),
            Stress3Stage::Normal,
        )
    }

    fn shear_value(&self, cell: usize, a: usize, b: usize) -> Result<f64, Stress3Error> {
        // Both incident momentum components use exactly the same shear value,
        // including its floating evaluation order.
        let (a, b) = if a < b { (a, b) } else { (b, a) };
        round(
            multiply(
                Scaled::word(self.frame.velocity.operator.viscosity),
                Scaled::total([
                    self.derivative(a, cell, b, true),
                    self.derivative(b, cell, a, true),
                ]),
            ),
            Stress3Stage::Shear,
        )
    }

    fn force_row(&self, face: usize) -> Result<Stress3Force, Stress3Error> {
        let op = self.frame.velocity.operator;
        let sites = op
            .grid
            .stress_force_sites(face)
            .expect("admitted stress face");
        let a = sites.component();
        let cell = sites.tail();
        let head = sites.head();
        let back = sites.back();
        let mut force = multiply(
            Scaled::sum(self.normal_value(head, a)?, -self.normal_value(cell, a)?),
            Scaled::word(op.inverse_spacing[a]),
        );
        let mut solver = None;
        let mut correction = None;
        for (b, &back_cell) in back.iter().enumerate() {
            if a != b {
                add(
                    &mut force,
                    multiply(
                        Scaled::sum(
                            self.shear_value(cell, a, b)?,
                            -self.shear_value(back_cell, a, b)?,
                        ),
                        Scaled::word(op.inverse_spacing[b]),
                    ),
                );
            }
            let second_jump = Scaled::total([
                self.jump(a, cell, b, true),
                self.jump(a, cell, b, false).map(Scaled::neg),
            ]);
            add(
                &mut solver,
                multiply(Scaled::word(op.rates[b]), second_jump),
            );
            add(&mut correction, multiply(self.coefficient(b), second_jump));
        }
        add(
            &mut solver,
            multiply(
                Scaled::sum(
                    self.frame.pressure.values[cell],
                    -self.frame.pressure.values[head],
                ),
                Scaled::word(op.inverse_spacing[a]),
            ),
        );
        let gradient_divergence = multiply(
            Scaled::total([
                self.divergence(head),
                self.divergence(cell).map(Scaled::neg),
            ]),
            product(&[op.viscosity, op.inverse_spacing[a]]),
        );
        let force = round(force, Stress3Stage::Force)?;
        let solver_force = round(solver, Stress3Stage::Closure)?;
        let gradient_divergence = round(gradient_divergence, Stress3Stage::Closure)?;
        let coefficient_correction = round(correction, Stress3Stage::Closure)?;
        let closure_defect = round(
            Scaled::total([
                Scaled::word(force),
                Scaled::word(-solver_force),
                Scaled::word(-gradient_divergence),
                Scaled::word(-coefficient_correction),
            ]),
            Stress3Stage::Closure,
        )?;
        Ok(Stress3Force {
            force,
            solver_force,
            gradient_divergence,
            coefficient_correction,
            closure_defect,
        })
    }
}

// Fixed-size extended arithmetic only: no optional BigInt output fallback.
fn product(factors: &[f64]) -> Option<Scaled> {
    if factors.contains(&0.0) {
        None
    } else {
        Some(
            factors
                .iter()
                .fold(Scaled::ONE, |value, &factor| value.mul(Scaled::new(factor))),
        )
    }
}

fn multiply(left: Option<Scaled>, right: Option<Scaled>) -> Option<Scaled> {
    left.zip(right).map(|(left, right)| left.mul(right))
}

fn square(value: Option<Scaled>, weight: Option<Scaled>) -> Option<Scaled> {
    multiply(multiply(value, value), weight)
}

fn add(sum: &mut Option<Scaled>, value: Option<Scaled>) {
    *sum = Scaled::total([*sum, value]);
}

fn round(value: Option<Scaled>, stage: Stress3Stage) -> Result<f64, Stress3Error> {
    value.map_or(Ok(0.0), |value| {
        value.round().map_err(|_| Stress3Error::Arithmetic(stage))
    })
}
