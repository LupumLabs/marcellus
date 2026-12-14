use super::*;
use crate::Complex64 as C;
use crate::cartesian::stokes3::solve::{Plans, checked_complex, complex_zeros, symbol, transform};

pub(super) struct Solved {
    pub(super) velocity: [Vec<f64>; 2],
    pub(super) pressure: [Vec<f64>; 2],
    pub(super) velocity_imaginary: [f64; 2],
    pub(super) pressure_imaginary: [f64; 2],
    pub(super) workspace_values: usize,
}
fn workspace(n: usize, line: usize, scratch: usize, limit: usize) -> Result<usize, Stokes3Error> {
    let requested = base_workspace(n)?
        .checked_add(
            line.checked_add(scratch)
                .and_then(|v| v.checked_mul(2))
                .ok_or(Stokes3Error::StorageOverflow)?,
        )
        .ok_or(Stokes3Error::StorageOverflow)?;
    if requested > limit {
        return Err(Stokes3Error::Storage { requested, limit });
    }
    Ok(requested)
}
/// Inverse-tableau solve. Every mode solves the actual coupled 2x2 stage block;
/// diffusion is never left in the outer Picard iteration.
pub(super) fn solve(
    op: &PeriodicStokes3,
    source: &[f64],
    effective: [&[f64]; 2],
    dt: f64,
    limit: usize,
    budget: &mut Stokes3Budget,
) -> Result<Solved, Error> {
    budget.charge(0)?;
    let shape = op.grid.shape();
    let n = op.grid.cells();
    let line_len = *shape.iter().max().expect("three axes");
    workspace(n, line_len, 0, limit)?;
    let plans = Plans::new(shape);
    let scratch_len = plans.scratch_len();
    let workspace_values = workspace(n, line_len, scratch_len, limit)?;
    let mut data = complex_zeros(n.checked_mul(8).ok_or(Stokes3Error::StorageOverflow)?)?;
    let mut line = complex_zeros(line_len)?;
    let mut scratch = complex_zeros(scratch_len)?;
    for stage in 0..2 {
        for face in 0..3 * n {
            budget.charge(1)?;
            data[(stage * 4) * n + face].re = round(Scaled::total([
                product(&[if stage == 0 { 4.0 } else { -4.0 }, source[face]]),
                product(&[2.0, dt, effective[stage][face]]),
            ]))?;
        }
        for block in data[stage * 4 * n..(stage * 4 + 3) * n].chunks_exact_mut(n) {
            transform(
                block,
                shape,
                &plans.forward,
                &mut line,
                &mut scratch,
                budget,
            )?;
        }
    }
    for cell in 0..n {
        budget.charge(1)?;
        let coordinate = op.grid.coordinates(cell).expect("admitted cell");
        let g = std::array::from_fn::<_, 3, _>(|a| {
            symbol(coordinate[a], shape[a], op.inverse_spacing[a])
        });
        let mu = finite(
            (0..3)
                .map(|a| {
                    let mode = coordinate[a].min(shape[a] - coordinate[a]);
                    let angle = std::f64::consts::PI * (mode as f64 / shape[a] as f64);
                    4.0 * op.rates[a] * angle.sin().powi(2)
                })
                .sum(),
            Stokes3Stage::Symbol,
        )?;
        let z = finite(2.0 * dt * mu, Stokes3Stage::Symbol)?;
        let determinant = finite(z * z + 8.0 * z + 24.0, Stokes3Stage::Symbol)?;
        if determinant < 24.0 {
            return Err(Error::Arithmetic);
        }
        if cell == 0 {
            data[3 * n] = C::new(0.0, 0.0);
            data[7 * n] = C::new(0.0, 0.0);
        } else {
            let lambda = finite(g.iter().map(C::norm_sqr).sum(), Stokes3Stage::Symbol)?;
            let denominator = finite(2.0 * dt * lambda, Stokes3Stage::Symbol)?;
            if lambda <= 0.0 || denominator <= 0.0 {
                return Err(Error::Arithmetic);
            }
            for stage in 0..2 {
                let offset = stage * 4 * n;
                let longitudinal: C = (0..3)
                    .map(|a| g[a].conj() * data[offset + a * n + cell])
                    .sum();
                let p = checked_complex(longitudinal / denominator)?;
                data[offset + 3 * n + cell] = p;
                for a in 0..3 {
                    data[offset + a * n + cell] =
                        checked_complex(data[offset + a * n + cell] - 2.0 * dt * g[a] * p)?;
                }
            }
        }
        for a in 0..3 {
            let q1 = data[a * n + cell];
            let q2 = data[(4 + a) * n + cell];
            data[a * n + cell] = checked_complex(((5.0 + z) * q1 - q2) / determinant)?;
            data[(4 + a) * n + cell] = checked_complex((9.0 * q1 + (3.0 + z) * q2) / determinant)?;
        }
    }
    for block in data.chunks_exact_mut(n) {
        transform(
            block,
            shape,
            &plans.inverse,
            &mut line,
            &mut scratch,
            budget,
        )?;
    }
    let mut velocity = [zeros(3 * n)?, zeros(3 * n)?];
    let mut pressure = [zeros(n)?, zeros(n)?];
    let mut velocity_imaginary = [0.0_f64; 2];
    let mut pressure_imaginary = [0.0_f64; 2];
    let normalization = 1.0 / n as f64;
    for stage in 0..2 {
        for (i, value) in data[stage * 4 * n..(stage + 1) * 4 * n].iter().enumerate() {
            budget.charge(1)?;
            let re = finite(value.re * normalization, Stokes3Stage::Transform)?;
            let im = finite(value.im * normalization, Stokes3Stage::Transform)?;
            if i < 3 * n {
                velocity_imaginary[stage] = velocity_imaginary[stage].max(im.abs());
                velocity[stage][i] = re;
            } else {
                pressure_imaginary[stage] = pressure_imaginary[stage].max(im.abs());
                pressure[stage][i - 3 * n] = re;
            }
        }
        let gauge = pressure[stage][0];
        for value in &mut pressure[stage] {
            budget.charge(1)?;
            *value = finite(*value - gauge, Stokes3Stage::Transform)?;
        }
    }
    Ok(Solved {
        velocity,
        pressure,
        velocity_imaginary,
        pressure_imaginary,
        workspace_values,
    })
}
