//! Right inverse of the constant-background midpoint Jacobian on the periodic grid.
//! All arithmetic here proposes corrections. Only the native residual accepts them.

use std::{
    array,
    f64::consts::PI,
    fmt,
    panic::{RefUnwindSafe, UnwindSafe},
    sync::Arc,
};

use rustfft::{Fft, FftPlanner, num_complex::Complex64};

use super::{HallCtBudget, HallCtError, HallCtModel, HallCtStage, check_finite, try_vec_filled};

// Only immutable RustFFT planner output can enter this wrapper. All mutable
// inputs and scratch live in the workspace and are overwritten on reuse.
#[derive(Clone)]
struct Plan(Arc<dyn Fft<f64>>);

impl RefUnwindSafe for Plan {}
impl UnwindSafe for Plan {}

#[derive(Clone)]
struct Axis {
    forward: Plan,
    inverse: Plan,
    phase: Vec<Complex64>,
}

impl Axis {
    fn new(planner: &mut FftPlanner<f64>, n: usize) -> Result<Self, HallCtError> {
        let mut phase = try_vec_filled(n, Complex64::ZERO)?;
        for (j, p) in phase.iter_mut().enumerate() {
            // Shift a lower face to the cell center. Represent the Nyquist zero exactly.
            *p = if j == n - j {
                Complex64::I
            } else {
                let mode = if j <= n / 2 {
                    j as f64
                } else {
                    -((n - j) as f64)
                };
                Complex64::cis(PI * mode / n as f64)
            };
        }
        Ok(Self {
            forward: Plan(planner.plan_fft_forward(n)),
            inverse: Plan(planner.plan_fft_inverse(n)),
            phase,
        })
    }
}

#[derive(Clone)]
pub(super) struct Whistler {
    axes: [Axis; 3],
    spectrum: Vec<[Complex64; 3]>,
    line: Vec<Complex64>,
    scratch: Vec<Complex64>,
}

impl fmt::Debug for Whistler {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Whistler")
            .field("sites", &self.spectrum.len())
            .finish_non_exhaustive()
    }
}

impl Whistler {
    pub(super) fn new(model: &HallCtModel) -> Result<Self, HallCtError> {
        let [nx, ny, nz] = model.extents();
        let mut planner = FftPlanner::new();
        let axes = [
            Axis::new(&mut planner, nx)?,
            Axis::new(&mut planner, ny)?,
            Axis::new(&mut planner, nz)?,
        ];
        let scratch_len = axes
            .iter()
            .map(|a| {
                a.forward
                    .0
                    .get_inplace_scratch_len()
                    .max(a.inverse.0.get_inplace_scratch_len())
            })
            .max()
            .unwrap_or(0);
        Ok(Self {
            axes,
            spectrum: try_vec_filled(model.site_count(), [Complex64::ZERO; 3])?,
            line: try_vec_filled(nx.max(ny).max(nz), Complex64::ZERO)?,
            scratch: try_vec_filled(scratch_len, Complex64::ZERO)?,
        })
    }

    fn transform(&mut self, inverse: bool, budget: &mut HallCtBudget) -> Result<(), HallCtError> {
        let sites = self.spectrum.len();
        let mut stride = 1;
        for axis in &self.axes {
            let n = axis.phase.len();
            if n == 1 {
                continue;
            }
            let fft = if inverse {
                &axis.inverse
            } else {
                &axis.forward
            };
            let line = &mut self.line[..n];
            for a in 0..3 {
                // Bill one logical butterfly pass per radix-two level, rounded up.
                budget.charge(
                    (sites as u64)
                        .checked_mul(u64::from((n - 1).ilog2() + 1))
                        .ok_or(HallCtError::SiteCountOverflow)?,
                )?;
                for slab in self.spectrum.chunks_exact_mut(n * stride) {
                    for offset in 0..stride {
                        for (j, x) in line.iter_mut().enumerate() {
                            *x = slab[offset + j * stride][a];
                        }
                        fft.0.process_with_scratch(line, &mut self.scratch);
                        for (j, &x) in line.iter().enumerate() {
                            slab[offset + j * stride][a] = x;
                        }
                    }
                }
            }
            stride *= n;
        }
        Ok(())
    }

    pub(super) fn apply(
        &mut self,
        model: &HallCtModel,
        dt: f64,
        guide: [f64; 3],
        input: &[[f64; 3]],
        out: &mut [[f64; 3]],
        budget: &mut HallCtBudget,
    ) -> Result<(), HallCtError> {
        let sites = model.site_count() as u64;
        let h = model.spacing();
        budget.charge(sites)?;
        for (x, row) in self.spectrum.iter_mut().zip(input) {
            *x = array::from_fn(|a| Complex64::from(row[a] * h[a]));
        }
        self.transform(false, budget)?;
        budget.charge(sites)?;
        for (i, x) in self.spectrum.iter_mut().enumerate().skip(1) {
            let q = model.coordinates(i).expect("workspace index");
            let phase = array::from_fn(|a| self.axes[a].phase[q[a]]);
            *x = inverse_mode(*x, phase, h, guide, dt / 2.0, model.resistivity());
        }
        self.transform(true, budget)?;
        budget.charge(sites)?;
        for (x, row) in self.spectrum.iter().zip(out) {
            for a in 0..3 {
                row[a] = check_finite(x[a].re / sites as f64 / h[a], HallCtStage::Solver)?;
            }
        }
        Ok(())
    }
}

// In cell-centered Hodge coordinates x_a = exp(i θ_a/2) h_a δflux_a, the
// transverse block is α I - β (n × ·). The longitudinal block is identity.
// The two transverse four-point gathers contribute the cofactor of
// diag(c_y c_z, c_z c_x, c_x c_y), where c_a = cos(θ_a/2).
fn inverse_mode(
    flux: [Complex64; 3],
    phase: [Complex64; 3],
    h: [f64; 3],
    guide: [f64; 3],
    half_dt: f64,
    eta: f64,
) -> [Complex64; 3] {
    let k: [f64; 3] = array::from_fn(|a| 2.0 * phase[a].im / h[a]);
    let length = k[0].hypot(k[1]).hypot(k[2]);
    let n = k.map(|v| v / length);
    let projection: f64 = (0..3).map(|a| guide[a] * phase[a].re * k[a]).sum();
    let alpha = 1.0 + half_dt * eta * length * length;
    let beta = half_dt * length * projection * phase[0].re * phase[1].re * phase[2].re;
    let radius = alpha.hypot(beta);
    let scale = (alpha / radius) / radius;
    let spin = (beta / radius) / radius;
    let x: [Complex64; 3] = array::from_fn(|a| flux[a] * phase[a]);
    let axial: Complex64 = (0..3).map(|a| x[a] * n[a]).sum();
    array::from_fn(|a| {
        let (j, k) = ((a + 1) % 3, (a + 2) % 3);
        let parallel = axial * n[a];
        let crossed = x[k] * n[j] - x[j] * n[k];
        (parallel + (x[a] - parallel) * scale + crossed * spin) * phase[a].conj()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hall_ct::{
        HallCtGridLimits, HallCtSpec, arith::ScaledPairErr, solver::jacobian::Jacobian,
    };

    #[test]
    fn inverse_of_uniform_oblique_jacobian_including_longitudinal_and_nyquist_modes() {
        for extents in [[3, 5, 7], [4, 6, 8], [1, 3, 5], [6, 1, 1], [1, 1, 1]] {
            let limits = HallCtGridLimits { max_sites: 512 };
            let h = [0.5, 0.75, 1.25];
            let coeff = -2.5;
            let model = HallCtSpec::uniform(extents, h, coeff, 0.0625, limits)
                .unwrap()
                .build(limits)
                .unwrap();
            let sites = model.site_count();
            let bg = [0.75, 1.25, -0.5];
            let mid = vec![
                array::from_fn(|a| ScaledPairErr::from_f64(
                    bg[a] * h[(a + 1) % 3] * h[(a + 2) % 3]
                ));
                sites
            ];
            let v: Vec<_> = (0..sites)
                .map(|i| array::from_fn(|a| ((17 * i + 11 * a + 1) as f64).cos()))
                .collect();
            let mut j = Jacobian::new(sites).unwrap();
            let mut p = Whistler::new(&model).unwrap();
            let mut budget = HallCtBudget::new(u64::MAX);
            let dt = 3.5;
            j.linearize(&model, &mid, dt, &mut budget).unwrap();
            let mut rhs = vec![[0.0; 3]; sites];
            let mut result = rhs.clone();
            j.apply(&model, &v, &mut rhs, &mut budget).unwrap();
            p.apply(
                &model,
                dt,
                bg.map(|x| coeff * x),
                &rhs,
                &mut result,
                &mut budget,
            )
            .unwrap();
            for (x, y) in result.iter().flatten().zip(v.iter().flatten()) {
                assert!((x - y).abs() < 1e-12, "{extents:?}: {x} vs {y}");
            }
        }
    }
}
