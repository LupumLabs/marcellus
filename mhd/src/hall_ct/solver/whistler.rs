//! Right inverse of the constant-background midpoint Jacobian on the periodic grid.
//! All arithmetic here proposes corrections. Only the native residual accepts them.

use std::array;

use num_complex::Complex64;

use super::{HallCtBudget, HallCtError, HallCtModel, HallCtStage, check_finite, try_vec_filled};
use crate::{
    hall_ct::fourier::{Direction, Fourier3},
    portable::{norm, sin_cos_turns},
};

#[derive(Clone, Debug)]
pub(super) struct Whistler {
    /// Shift from a lower face to the cell center, for each axis and mode.
    phases: [Vec<Complex64>; 3],
    fourier: Fourier3,
    spectrum: Vec<[Complex64; 3]>,
}

fn center_phases(n: usize) -> Result<Vec<Complex64>, HallCtError> {
    let mut phases = try_vec_filled(n, Complex64::ZERO)?;
    for (j, p) in phases.iter_mut().enumerate() {
        // Represent the Nyquist zero exactly.
        *p = if j == n - j {
            Complex64::I
        } else {
            let mode = if j <= n / 2 {
                j as f64
            } else {
                -((n - j) as f64)
            };
            let (sin, cos) = sin_cos_turns(mode / (2 * n) as f64);
            Complex64::new(cos, sin)
        };
    }
    Ok(phases)
}

impl Whistler {
    pub(super) fn new(model: &HallCtModel) -> Result<Self, HallCtError> {
        let [nx, ny, nz] = model.extents();
        Ok(Self {
            phases: [center_phases(nx)?, center_phases(ny)?, center_phases(nz)?],
            fourier: Fourier3::new([nx, ny, nz])?,
            spectrum: try_vec_filled(model.site_count(), [Complex64::ZERO; 3])?,
        })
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
        self.fourier.transform(
            Direction::Forward,
            &mut self.spectrum,
            [true; 3],
            Some(&mut *budget),
        )?;
        budget.charge(sites)?;
        for (i, x) in self.spectrum.iter_mut().enumerate().skip(1) {
            let q = model.coordinates(i).expect("workspace index");
            let phase = array::from_fn(|a| self.phases[a][q[a]]);
            *x = inverse_mode(*x, phase, h, guide, dt / 2.0, model.resistivity());
        }
        self.fourier.transform(
            Direction::Inverse,
            &mut self.spectrum,
            [true; 3],
            Some(&mut *budget),
        )?;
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
    let length = norm(&k);
    let n = k.map(|v| v / length);
    let projection: f64 = (0..3).map(|a| guide[a] * phase[a].re * k[a]).sum();
    let alpha = 1.0 + half_dt * eta * length * length;
    let beta = half_dt * length * projection * phase[0].re * phase[1].re * phase[2].re;
    let radius = norm(&[alpha, beta]);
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
