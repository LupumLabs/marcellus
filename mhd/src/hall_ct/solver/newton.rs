//! One bounded, right-preconditioned GMRES cycle per nonlinear trial.
//! Recompute the actual residual after every correction, even at happy breakdown.

use super::super::arith::{ScaledVal, StackExactSum};
use super::{
    HallCtBudget, HallCtError, HallCtModel, HallCtStage, ScaledPairErr, check_finite,
    jacobian::Jacobian, try_vec_filled, whistler::Whistler,
};
use crate::portable;

type Row = [f64; 3];

/// Maximum number of Krylov directions retained by the Newton workspace.
pub const MAX_KRYLOV_DIMENSION: usize = 32;

pub(super) struct Linearization<'a> {
    pub model: &'a HallCtModel,
    pub timestep: f64,
    pub midpoint: &'a [[ScaledPairErr; 3]],
    pub rhs: &'a [[ScaledPairErr; 3]],
    pub trial: &'a [Row],
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Reference {
    MeanProduct,
    Background(f64),
}

impl Reference {
    // Fuse the guide calculation with loading the first Krylov vector
    // so both preconditioners use the same billed site pass.
    fn initialize(
        self,
        model: &HallCtModel,
        midpoint: &[[ScaledPairErr; 3]],
        rhs: &[[ScaledPairErr; 3]],
        first: &mut [Row],
    ) -> Result<Option<(f64, Row)>, HallCtError> {
        let sites = model.site_count() as u64;
        let mut guide = [0.0; 3];
        // Accumulate rounded midpoint fluxes exactly in background mode.
        // A uniform field then survives averaging independently of grid size.
        let mut flux_sum: [_; 3] = std::array::from_fn(|_| StackExactSum::new());
        let mut scale = 0.0_f64;
        let h = model.spacing();
        for (i, row) in first.iter_mut().enumerate() {
            let coefficient = match self {
                Reference::MeanProduct => model.hall_coefficient()[i],
                Reference::Background(k) => k,
            };
            for a in 0..3 {
                row[a] = rhs[i][a].to_f64_checked(HallCtStage::Solver)?;
                scale = scale.max(row[a].abs());
                if coefficient != 0.0 {
                    let m = midpoint[i][a].to_f64_checked(HallCtStage::Solver)?;
                    match self {
                        Reference::MeanProduct => guide[a] += coefficient * m,
                        Reference::Background(_) => flux_sum[a].add(m),
                    }
                }
            }
        }
        if scale == 0.0 {
            return Ok(None);
        }
        for a in 0..3 {
            guide[a] = match self {
                Reference::MeanProduct => {
                    finite(guide[a] / sites as f64 * h[a] / model.cell_volume())?
                }
                Reference::Background(k) => {
                    let mean = flux_sum[a].div_u64_to_f64(sites, HallCtStage::Solver)?;
                    let area = ScaledPairErr::from_f64(h[(a + 1) % 3])
                        .mul_scaled(ScaledVal::from_f64(h[(a + 2) % 3]));
                    ScaledPairErr::from_f64(mean)
                        .mul_scaled(ScaledVal::from_f64(k))
                        .div_exact(area)
                        .to_f64_checked(HallCtStage::Solver)?
                }
            };
        }
        Ok(Some((scale, guide)))
    }
}

#[derive(Clone, Debug)]
pub(super) struct Newton {
    reference: Reference,
    jacobian: Jacobian,
    inverse: Whistler,
    basis: Vec<Vec<Row>>,
    direction: Vec<Row>,
    products: u64,
}

fn finite(x: f64) -> Result<f64, HallCtError> {
    check_finite(x, HallCtStage::Solver)
}

fn norm(field: &[Row]) -> Result<f64, HallCtError> {
    finite(field.iter().flatten().map(|x| x * x).sum::<f64>().sqrt())
}

impl Newton {
    pub(super) fn new(
        model: &HallCtModel,
        dimension: usize,
        reference: Reference,
    ) -> Result<Self, HallCtError> {
        let sites = model.site_count();
        let mut basis = Vec::new();
        basis
            .try_reserve_exact(dimension + 1)
            .map_err(|_| HallCtError::Allocation)?;
        for _ in 0..=dimension {
            basis.push(try_vec_filled(sites, [0.0; 3])?);
        }
        Ok(Self {
            reference,
            jacobian: Jacobian::new(sites)?,
            inverse: Whistler::new(model)?,
            basis,
            direction: try_vec_filled(sites, [0.0; 3])?,
            products: 0,
        })
    }

    pub(super) fn reset(&mut self) {
        self.products = 0;
    }

    pub(super) fn products(&self) -> u64 {
        self.products
    }

    pub(super) fn propose(
        &mut self,
        system: Linearization<'_>,
        relaxation: f64,
        out: &mut [Row],
        budget: &mut HallCtBudget,
    ) -> Result<bool, HallCtError> {
        let Linearization {
            model,
            timestep,
            midpoint,
            rhs,
            trial,
        } = system;
        let sites = model.site_count() as u64;
        budget.charge(sites)?;
        let Some((scale, guide)) =
            self.reference
                .initialize(model, midpoint, rhs, &mut self.basis[0])?
        else {
            return Ok(false);
        };
        self.jacobian.linearize(model, midpoint, timestep, budget)?;
        budget.charge(sites)?;
        for x in self.basis[0].iter_mut().flatten() {
            *x /= scale;
        }
        budget.charge(sites)?;
        let beta = norm(&self.basis[0])?;
        let mut qr = Hessenberg::new(beta);
        let mut length = 0;
        let mut next_norm = beta;
        for j in 0..self.basis.len() - 1 {
            let (basis, tail) = self.basis.split_at_mut(j + 1);
            budget.charge(sites)?;
            for x in basis[j].iter_mut().flatten() {
                *x /= next_norm;
            }
            self.inverse.apply(
                model,
                timestep,
                guide,
                &basis[j],
                &mut self.direction,
                budget,
            )?;
            let next = &mut tail[0];
            self.jacobian.apply(model, &self.direction, next, budget)?;
            self.products += 1;

            // Two passes of modified Gram-Schmidt keep nearly dependent modes usable.
            let mut column = [0.0; MAX_KRYLOV_DIMENSION + 1];
            for _ in 0..2 {
                for (i, v) in basis.iter().enumerate() {
                    budget.charge(sites)?;
                    let dot = finite(
                        v.iter()
                            .flatten()
                            .zip(next.iter().flatten())
                            .map(|(x, y)| x * y)
                            .sum(),
                    )?;
                    column[i] += dot;
                    budget.charge(sites)?;
                    for (x, y) in v.iter().flatten().zip(next.iter_mut().flatten()) {
                        *y = (-dot).mul_add(*x, *y);
                    }
                }
            }
            budget.charge(sites)?;
            next_norm = norm(next)?;
            column[j + 1] = next_norm;
            if !qr.append(j, column)? {
                break;
            }
            length = j + 1;
            if next_norm == 0.0 || qr.rhs[length].abs() <= beta * 1e-10 {
                break;
            }
        }
        if length == 0 {
            return Ok(false);
        }
        qr.solve(length)?;
        // The fixed linear right inverse distributes over the sum. Reapply
        // it once instead of storing a second basis of transformed vectors.
        budget.charge(sites)?;
        self.direction.fill([0.0; 3]);
        for (q, &weight) in self.basis[..length].iter().zip(&qr.rhs) {
            budget.charge(sites)?;
            for (x, y) in q.iter().flatten().zip(self.direction.iter_mut().flatten()) {
                *y = weight.mul_add(*x, *y);
            }
        }
        self.inverse
            .apply(model, timestep, guide, &self.direction, out, budget)?;
        budget.charge(sites)?;
        let mut changed = false;
        for (x, y) in trial.iter().flatten().zip(out.iter_mut().flatten()) {
            *y = finite((*y * relaxation).mul_add(scale, *x))?;
            changed |= *x != *y;
        }
        Ok(changed)
    }
}

// Store R by column and rotate the projected right hand side as we go.
struct Hessenberg {
    columns: [[f64; MAX_KRYLOV_DIMENSION + 1]; MAX_KRYLOV_DIMENSION],
    rotations: [(f64, f64); MAX_KRYLOV_DIMENSION],
    rhs: [f64; MAX_KRYLOV_DIMENSION + 1],
}

impl Hessenberg {
    fn new(beta: f64) -> Self {
        let mut rhs = [0.0; MAX_KRYLOV_DIMENSION + 1];
        rhs[0] = beta;
        Self {
            columns: [[0.0; MAX_KRYLOV_DIMENSION + 1]; MAX_KRYLOV_DIMENSION],
            rotations: [(0.0, 0.0); MAX_KRYLOV_DIMENSION],
            rhs,
        }
    }

    fn append(
        &mut self,
        j: usize,
        mut col: [f64; MAX_KRYLOV_DIMENSION + 1],
    ) -> Result<bool, HallCtError> {
        for (i, &(c, s)) in self.rotations[..j].iter().enumerate() {
            (col[i], col[i + 1]) = (c * col[i] + s * col[i + 1], c * col[i + 1] - s * col[i]);
        }
        let diag = finite(portable::norm(&[col[j], col[j + 1]]))?;
        if diag == 0.0 {
            return Ok(false);
        }
        let (c, s) = (col[j] / diag, col[j + 1] / diag);
        self.rotations[j] = (c, s);
        col[j] = diag;
        self.columns[j] = col;
        self.rhs[j + 1] = -s * self.rhs[j];
        self.rhs[j] *= c;
        Ok(true)
    }

    fn solve(&mut self, length: usize) -> Result<(), HallCtError> {
        for j in (0..length).rev() {
            self.rhs[j] = finite(self.rhs[j] / self.columns[j][j])?;
            for i in 0..j {
                self.rhs[i] -= self.rhs[j] * self.columns[j][i];
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hall_ct::{HallCtGridLimits, HallCtSpec};

    #[test]
    fn background_guide_keeps_a_small_mean_across_cancellation() {
        let cap = HallCtGridLimits { max_sites: 4 };
        let model = HallCtSpec::uniform([1, 1, 4], [0.5, 1.0, 2.0], -2.0, 0.0, cap)
            .unwrap()
            .build(cap)
            .unwrap();
        let rhs = [[ScaledPairErr::from_f64(1.0); 3]; 4];
        // Both orders have mean flux 1. Weighting individual terms first
        // would overflow, and naive summation loses small terms.
        for samples in [
            [f64::MAX, 1.0, -f64::MAX, 3.0],
            [3.0, -f64::MAX, 1.0, f64::MAX],
        ] {
            let mid = samples.map(|x| [ScaledPairErr::from_f64(x); 3]);
            let (_, guide) = Reference::Background(-2.0)
                .initialize(&model, &mid, &rhs, &mut [[0.0; 3]; 4])
                .unwrap()
                .unwrap();
            assert_eq!(guide, [-1.0, -2.0, -4.0]);
        }
    }

    #[test]
    fn sparse_signed_guide_solve_fits_the_rank_bound() {
        let extents = [5, 4, 3];
        let cap = HallCtGridLimits { max_sites: 60 };
        let mut budget = HallCtBudget::new(10_000_000);
        let mut v = vec![[0.0; 3]; 60];
        for (i, x) in v.iter_mut().flatten().enumerate() {
            *x = (i as f64 * 1.25).cos();
        }
        for k in [-2.0, 0.0, 1.25] {
            let mut spec = HallCtSpec::uniform(extents, [0.5, 1.0, 2.0], k, 0.0, cap).unwrap();
            let midpoint = vec![[1.0, -2.0, 0.5].map(ScaledPairErr::from_f64); 60];
            for defects in 0..=3 {
                if defects != 0 {
                    spec.hall_coefficient[17 * defects] = 8.0 * defects as f64;
                }
                let model = spec.clone().build(cap).unwrap();
                let dimension = 2 * defects + 1;
                let mut solver = Newton::new(&model, dimension, Reference::Background(k)).unwrap();
                let mut jacobian = Jacobian::new(60).unwrap();
                let mut action = vec![[0.0; 3]; 60];
                jacobian
                    .linearize(&model, &midpoint, 1.0, &mut budget)
                    .unwrap();
                jacobian
                    .apply(&model, &v, &mut action, &mut budget)
                    .unwrap();
                let rhs: Vec<_> = action
                    .iter()
                    .map(|row| row.map(ScaledPairErr::from_f64))
                    .collect();
                let system = Linearization {
                    model: &model,
                    timestep: 1.0,
                    midpoint: &midpoint,
                    rhs: &rhs,
                    trial: &[[0.0; 3]; 60],
                };
                assert!(
                    solver
                        .propose(system, 1.0, &mut action, &mut budget)
                        .unwrap()
                );
                for (x, expected) in action.iter().flatten().zip(v.iter().flatten()) {
                    assert!(
                        (x - expected).abs() < 1e-8,
                        "k={k}, defects={defects}: {x} vs {expected}"
                    );
                }
            }
        }
    }

    #[test]
    fn one_direction_bills_both_transforms_and_reorthogonalization() {
        let limits = HallCtGridLimits { max_sites: 8 };
        let model = HallCtSpec::uniform([1, 1, 8], [1.0; 3], 1.0, 0.0, limits)
            .unwrap()
            .build(limits)
            .unwrap();
        let mut newton = Newton::new(&model, 1, Reference::MeanProduct).unwrap();
        let field = [[ScaledPairErr::from_f64(1.0); 3]; 8];
        let mut budget = HallCtBudget::new(u64::MAX);
        let system = Linearization {
            model: &model,
            timestep: 0.5,
            midpoint: &field,
            rhs: &field,
            trial: &[[0.0; 3]; 8],
        };
        assert!(
            newton
                .propose(system, 1.0, &mut [[0.0; 3]; 8], &mut budget)
                .unwrap()
        );
        let inverse = 3 + 2 * 3 * 3;
        let setup = 3 + 4;
        let arnoldi = 1 + inverse + 5 + 2 * 2 + 1;
        let update = 3 + inverse;
        assert_eq!(budget.spent(), 8 * (setup + arnoldi + update));
    }
}
