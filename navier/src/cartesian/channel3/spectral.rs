//! Horizontal transforms and genuinely coupled wall-normal stage systems.
//! The internal multiplier is scale*dt*p; only physical p is returned.
use super::{
    band::{Band, checked, complex_zeros},
    *,
};
use crate::Complex64 as C;
use rustfft::{Fft, FftPlanner};
use std::{f64::consts::TAU, sync::Arc};

pub(super) struct Solved {
    pub(super) pairs: Vec<(Vec<f64>, Vec<f64>)>,
    pub(super) imaginary: Vec<[f64; 2]>,
    pub(super) workspace: usize,
}
struct Plans {
    forward: [Arc<dyn Fft<f64>>; 2],
    inverse: [Arc<dyn Fft<f64>>; 2],
}
impl Plans {
    fn new(shape: [usize; 3]) -> Self {
        let mut p = FftPlanner::new();
        Self {
            forward: [p.plan_fft_forward(shape[0]), p.plan_fft_forward(shape[2])],
            inverse: [p.plan_fft_inverse(shape[0]), p.plan_fft_inverse(shape[2])],
        }
    }
    fn scratch(&self) -> usize {
        self.forward
            .iter()
            .chain(&self.inverse)
            .map(|p| p.get_inplace_scratch_len())
            .max()
            .unwrap_or(0)
    }
}

fn transform(
    data: &mut [C],
    shape: [usize; 3],
    rows: usize,
    plans: &[Arc<dyn Fft<f64>>; 2],
    line: &mut [C],
    scratch: &mut [C],
    budget: &mut ChannelBudget3,
) -> Result<(), Error> {
    let [nx, _, nz] = shape;
    for z in 0..nz {
        for y in 0..rows {
            budget.charge(1)?;
            let start = nx * (y + rows * z);
            plans[0].process_with_scratch(&mut data[start..start + nx], scratch);
            for v in &data[start..start + nx] {
                checked(*v)?;
            }
        }
    }
    for y in 0..rows {
        for x in 0..nx {
            budget.charge(1)?;
            for z in 0..nz {
                line[z] = data[x + nx * (y + rows * z)];
            }
            plans[1].process_with_scratch(&mut line[..nz], scratch);
            for z in 0..nz {
                data[x + nx * (y + rows * z)] = checked(line[z])?;
            }
        }
    }
    Ok(())
}
fn blocks(op: &ChannelStokes3) -> [(usize, usize); 3] {
    [
        (0, op.cells()),
        (op.cells(), op.layout.normal_faces()),
        (op.cells() + op.layout.normal_faces(), op.cells()),
    ]
}
fn velocities(
    data: &mut [C],
    op: &ChannelStokes3,
    plans: &[Arc<dyn Fft<f64>>; 2],
    line: &mut [C],
    scratch: &mut [C],
    budget: &mut ChannelBudget3,
) -> Result<(), Error> {
    for (comp, (offset, len)) in blocks(op).into_iter().enumerate() {
        transform(
            &mut data[offset..offset + len],
            op.shape(),
            op.shape()[1] - usize::from(comp == 1),
            plans,
            line,
            scratch,
            budget,
        )?;
    }
    Ok(())
}
fn index(op: &ChannelStokes3, comp: usize, j: usize, x: usize, z: usize) -> usize {
    let [nx, ny, _] = op.shape();
    let rows = ny - usize::from(comp == 1);
    blocks(op)[comp].0 + x + nx * (j + rows * z)
}
fn pressure_index(op: &ChannelStokes3, j: usize, x: usize, z: usize) -> usize {
    x + op.shape()[0] * (j + op.shape()[1] * z)
}
fn symbol(mode: usize, count: usize, inverse: f64) -> C {
    if mode == 0 {
        return C::new(0.0, 0.0);
    }
    if count.is_multiple_of(2) && mode == count / 2 {
        return C::new(-2.0 * inverse, 0.0);
    }
    let signed = if mode <= count / 2 {
        mode as f64
    } else {
        -((count - mode) as f64)
    };
    let theta = TAU * (signed / count as f64);
    C::new(
        -2.0 * (theta / 2.0).sin().powi(2) * inverse,
        theta.sin() * inverse,
    )
}
fn horizontal_loss(op: &ChannelStokes3, x: usize, z: usize) -> Result<f64, Error> {
    rounded(
        Scaled::total([
            product(&[
                4.0,
                op.rates[0],
                (TAU * x as f64 / op.shape()[0] as f64 / 2.0).sin().powi(2),
            ]),
            product(&[
                4.0,
                op.rates[2],
                (TAU * z as f64 / op.shape()[2] as f64 / 2.0).sin().powi(2),
            ]),
        ]),
        "horizontal viscous symbol",
    )
}
/// The last layer omits its exterior V unknown, including at ny=1.
fn row(ny: usize, stages: usize, j: usize, stage: usize, var: usize) -> usize {
    let width = if j + 1 == ny { 3 } else { 4 };
    4 * stages * j + width * stage + if width == 3 && var == 3 { 2 } else { var }
}
fn var(comp: usize) -> usize {
    [0, 2, 1][comp]
}
fn vertical(op: &ChannelStokes3, comp: usize, j: usize) -> (bool, bool, f64) {
    let axis = [Axis3::X, Axis3::Y, Axis3::Z][comp];
    let cell = op
        .layout
        .cell_index([0, j, 0])
        .expect("admitted channel row");
    let face = op
        .layout
        .face_index(cell, axis)
        .expect("stored component row");
    let back = op
        .layout
        .component_neighbor(face, Axis3::Y, false)
        .is_some();
    let ahead = op.layout.component_neighbor(face, Axis3::Y, true).is_some();
    let mut multiples = usize::from(back) + usize::from(ahead);
    for lower in [true, false] {
        multiples += match op.layout.wall(face, lower) {
            None => 0,
            Some(WallCoefficient3::One) => 1,
            Some(WallCoefficient3::Two) => 2,
        };
    }
    (back, ahead, multiples as f64)
}

#[allow(clippy::too_many_arguments)]
fn coupled(
    op: &ChannelStokes3,
    method: ChannelMethod3,
    lambda: f64,
    source: &[C],
    stages: &mut [Vec<C>],
    pressure: &mut [Vec<C>],
    x: usize,
    z: usize,
    budget: &mut ChannelBudget3,
) -> Result<(), Error> {
    let ny = op.shape()[1];
    let s = method.stages();
    let n = s * (4 * ny - 1);
    let b = 4 * s + 1;
    let mut a = Band::new(n, b)?;
    let mut rhs = complex_zeros(n)?;
    let gx = checked(symbol(x, op.shape()[0], op.inverse[0]))?;
    let gz = checked(symbol(z, op.shape()[2], op.inverse[2]))?;
    let h = horizontal_loss(op, x, z)?;
    for j in 0..ny {
        for (stage, stage_data) in stages.iter().enumerate() {
            for comp in 0..3 {
                if comp == 1 && j + 1 == ny {
                    continue;
                }
                let r = row(ny, s, j, stage, var(comp));
                let k = index(op, comp, j, x, z);
                budget.charge(1)?;
                rhs[r] = checked(method.source(stage) * source[k] + lambda * stage_data[k])?;
                for other in 0..s {
                    a.add(
                        r,
                        row(ny, s, j, other, var(comp)),
                        C::new(method.temporal(stage, other), 0.0),
                        budget,
                    )?;
                }
                let (back, ahead, multiple) = vertical(op, comp, j);
                let diagonal = rounded(
                    Scaled::total([
                        product(&[lambda, h]),
                        product(&[lambda, op.rates[1], multiple]),
                    ]),
                    "band viscous diagonal",
                )?;
                a.add(r, r, C::new(diagonal, 0.0), budget)?;
                let off = rounded(
                    product(&[-lambda, op.rates[1]]),
                    "band viscous off diagonal",
                )?;
                if back {
                    a.add(
                        r,
                        row(ny, s, j - 1, stage, var(comp)),
                        C::new(off, 0.0),
                        budget,
                    )?;
                }
                if ahead {
                    a.add(
                        r,
                        row(ny, s, j + 1, stage, var(comp)),
                        C::new(off, 0.0),
                        budget,
                    )?;
                }
                if comp == 1 {
                    a.add(
                        r,
                        row(ny, s, j, stage, 3),
                        C::new(-op.inverse[1], 0.0),
                        budget,
                    )?;
                    a.add(
                        r,
                        row(ny, s, j + 1, stage, 3),
                        C::new(op.inverse[1], 0.0),
                        budget,
                    )?;
                } else {
                    a.add(
                        r,
                        row(ny, s, j, stage, 3),
                        if comp == 0 { gx } else { gz },
                        budget,
                    )?;
                }
            }
            let r = row(ny, s, j, stage, 3);
            a.add(r, row(ny, s, j, stage, 0), -gx.conj(), budget)?;
            a.add(r, row(ny, s, j, stage, 1), -gz.conj(), budget)?;
            if j + 1 < ny {
                a.add(
                    r,
                    row(ny, s, j, stage, 2),
                    C::new(op.inverse[1], 0.0),
                    budget,
                )?;
            }
            if j > 0 {
                a.add(
                    r,
                    row(ny, s, j - 1, stage, 2),
                    C::new(-op.inverse[1], 0.0),
                    budget,
                )?;
            }
        }
    }
    a.factor(budget)?;
    a.solve(&mut rhs, budget)?;
    for j in 0..ny {
        for stage in 0..s {
            for comp in 0..3 {
                if comp != 1 || j + 1 < ny {
                    stages[stage][index(op, comp, j, x, z)] = rhs[row(ny, s, j, stage, var(comp))];
                }
            }
            pressure[stage][pressure_index(op, j, x, z)] = rhs[row(ny, s, j, stage, 3)];
        }
    }
    Ok(())
}

/// No division by a horizontal wave number. Continuity and zero wall-normal
/// velocity give V=0. Normal momentum determines the pressure differences.
fn zero_mode(
    op: &ChannelStokes3,
    method: ChannelMethod3,
    lambda: f64,
    source: &[C],
    stages: &mut [Vec<C>],
    pressure: &mut [Vec<C>],
    budget: &mut ChannelBudget3,
) -> Result<(), Error> {
    let ny = op.shape()[1];
    let s = method.stages();
    let n = s * ny;
    let mut a = Band::new(n, s)?;
    for j in 0..ny {
        for stage in 0..s {
            let r = s * j + stage;
            for other in 0..s {
                a.add(
                    r,
                    s * j + other,
                    C::new(method.temporal(stage, other), 0.0),
                    budget,
                )?;
            }
            let (back, ahead, multiple) = vertical(op, 0, j);
            let rate = rounded(product(&[lambda, op.rates[1]]), "zero-mode rate")?;
            a.add(
                r,
                r,
                C::new(finite(multiple * rate, "zero-mode diagonal")?, 0.0),
                budget,
            )?;
            if back {
                a.add(r, s * (j - 1) + stage, C::new(-rate, 0.0), budget)?;
            }
            if ahead {
                a.add(r, s * (j + 1) + stage, C::new(-rate, 0.0), budget)?;
            }
        }
    }
    a.factor(budget)?;
    let mut rhs = complex_zeros(n)?;
    for comp in [0, 2] {
        for j in 0..ny {
            for stage in 0..s {
                budget.charge(1)?;
                let k = index(op, comp, j, 0, 0);
                rhs[s * j + stage] =
                    checked(method.source(stage) * source[k] + lambda * stages[stage][k])?;
            }
        }
        a.solve(&mut rhs, budget)?;
        for j in 0..ny {
            for stage in 0..s {
                stages[stage][index(op, comp, j, 0, 0)] = rhs[s * j + stage];
            }
        }
    }
    for stage in 0..s {
        let mut q = C::new(0.0, 0.0);
        pressure[stage][pressure_index(op, 0, 0, 0)] = q;
        for j in 0..ny - 1 {
            budget.charge(1)?;
            let k = index(op, 1, j, 0, 0);
            q = checked(
                q + (method.source(stage) * source[k] + lambda * stages[stage][k]) / op.inverse[1],
            )?;
            stages[stage][k] = C::new(0.0, 0.0);
            pressure[stage][pressure_index(op, j + 1, 0, 0)] = q;
        }
    }
    Ok(())
}

pub(super) fn workspace(
    op: &ChannelStokes3,
    method: ChannelMethod3,
    scratch: usize,
) -> Result<usize, Error> {
    let s = method.stages();
    let b = 4 * s + 1;
    let n = s
        .checked_mul(
            op.shape()[1]
                .checked_mul(4)
                .and_then(|v| v.checked_sub(1))
                .ok_or(Error::StorageOverflow)?,
        )
        .ok_or(Error::StorageOverflow)?;
    let line = op.shape()[0].max(op.shape()[2]);
    (2 + 3 * s)
        .checked_mul(op.face_count())
        .and_then(|v| op.cells().checked_mul(3 * s).and_then(|w| v.checked_add(w)))
        .and_then(|v| n.checked_mul(6 * b + 5).and_then(|w| v.checked_add(w)))
        .and_then(|v| {
            line.checked_add(scratch)
                .and_then(|w| w.checked_mul(2))
                .and_then(|w| v.checked_add(w))
        })
        .and_then(|v| v.checked_add(4096))
        .ok_or(Error::StorageOverflow)
}

pub(super) fn solve(
    op: &ChannelStokes3,
    source: &[f64],
    forcing: &ChannelForcing3<'_>,
    dt: f64,
    limit: usize,
    budget: &mut ChannelBudget3,
) -> Result<Solved, Error> {
    let method = forcing.method();
    let s = method.stages();
    let lambda = finite(method.scale() * dt, "stage time scaling")?;
    let plans = Plans::new(op.shape());
    let scratch_len = plans.scratch();
    let workspace = storage(workspace(op, method, scratch_len)?, limit)?;
    let mut line = complex_zeros(op.shape()[0].max(op.shape()[2]))?;
    let mut scratch = complex_zeros(scratch_len)?;
    let mut initial = complex_zeros(op.face_count())?;
    for (k, &v) in source.iter().enumerate() {
        budget.charge(1)?;
        initial[k] = C::new(v, 0.0);
    }
    velocities(
        &mut initial,
        op,
        &plans.forward,
        &mut line,
        &mut scratch,
        budget,
    )?;
    let mut stages = Vec::new();
    let mut pressures = Vec::new();
    stages.try_reserve_exact(s).map_err(|_| Error::Allocation)?;
    pressures
        .try_reserve_exact(s)
        .map_err(|_| Error::Allocation)?;
    for stage in 0..s {
        let mut data = complex_zeros(op.face_count())?;
        for (k, &v) in forcing
            .at(stage)
            .expect("concrete stage")
            .values
            .iter()
            .enumerate()
        {
            budget.charge(1)?;
            data[k] = C::new(v, 0.0);
        }
        velocities(
            &mut data,
            op,
            &plans.forward,
            &mut line,
            &mut scratch,
            budget,
        )?;
        stages.push(data);
        pressures.push(complex_zeros(op.cells())?);
    }
    for z in 0..op.shape()[2] {
        for x in 0..op.shape()[0] {
            if x == 0 && z == 0 {
                zero_mode(
                    op,
                    method,
                    lambda,
                    &initial,
                    &mut stages,
                    &mut pressures,
                    budget,
                )?;
            } else {
                coupled(
                    op,
                    method,
                    lambda,
                    &initial,
                    &mut stages,
                    &mut pressures,
                    x,
                    z,
                    budget,
                )?;
            }
        }
    }
    drop(initial);
    let norm = finite(
        (op.shape()[0] * op.shape()[2]) as f64,
        "horizontal normalization",
    )?;
    let mut pairs = Vec::new();
    let mut imaginary = Vec::new();
    pairs.try_reserve_exact(s).map_err(|_| Error::Allocation)?;
    imaginary
        .try_reserve_exact(s)
        .map_err(|_| Error::Allocation)?;
    for stage in 0..s {
        velocities(
            &mut stages[stage],
            op,
            &plans.inverse,
            &mut line,
            &mut scratch,
            budget,
        )?;
        transform(
            &mut pressures[stage],
            op.shape(),
            op.shape()[1],
            &plans.inverse,
            &mut line,
            &mut scratch,
            budget,
        )?;
        let mut u = zeros(op.face_count())?;
        let mut p = zeros(op.cells())?;
        let mut im = [0.0_f64; 2];
        for (k, v) in stages[stage].iter().enumerate() {
            budget.charge(1)?;
            u[k] = rounded(
                Scaled::word(v.re).map(|v| v.div(Scaled::new(norm))),
                "inverse velocity",
            )?;
            im[0] = im[0].max(
                rounded(
                    Scaled::word(v.im).map(|v| v.div(Scaled::new(norm))),
                    "velocity imaginary",
                )?
                .abs(),
            );
        }
        for (k, v) in pressures[stage].iter().enumerate() {
            budget.charge(1)?;
            p[k] = rounded(
                Scaled::word(v.re).map(|v| v.div(Scaled::new(norm)).div(Scaled::new(lambda))),
                "physical pressure",
            )?;
            im[1] = im[1].max(
                rounded(
                    Scaled::word(v.im).map(|v| v.div(Scaled::new(norm)).div(Scaled::new(lambda))),
                    "pressure imaginary",
                )?
                .abs(),
            );
        }
        let reference = p[0];
        for v in &mut p {
            *v = rounded(Scaled::sum(*v, -reference), "pressure gauge")?;
        }
        pairs.push((u, p));
        imaginary.push(im);
    }
    Ok(Solved {
        pairs,
        imaginary,
        workspace,
    })
}

#[derive(Default)]
struct MixedCompatibility {
    sum: [[f64; 2]; 2],
    first: [[f64; 2]; 2],
}

pub(super) struct Corrected {
    pub solved: Solved,
    pub compatibility_sum: [[f64; 2]; 2],
    pub compatibility_first_row: [[f64; 2]; 2],
    pub inverse_horizontal_normalization: f64,
}

#[cfg(test)]
pub(super) struct CapturedCompatibility {
    pub sum: [[f64; 2]; 2],
    pub first: [[f64; 2]; 2],
    pub inverse_normalization: f64,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn correct(
    op: &ChannelStokes3,
    method: ChannelMethod3,
    momentum: &[Vec<f64>],
    divergence: &[Vec<f64>],
    dt: f64,
    limit: usize,
    budget: &mut ChannelBudget3,
    #[cfg(test)] mut capture: Option<&mut dyn FnMut(CapturedCompatibility)>,
) -> Result<Corrected, Error> {
    timestep(dt)?;
    let s = method.stages();
    let lambda = finite(method.scale() * dt, "correction time scaling")?;
    if momentum.len() != s || divergence.len() != s {
        return Err(Error::Dimensions);
    }
    let plans = Plans::new(op.shape());
    let scratch_len = plans.scratch();
    let workspace = storage(workspace(op, method, scratch_len)?, limit)?;
    let mut line = complex_zeros(op.shape()[0].max(op.shape()[2]))?;
    let mut scratch = complex_zeros(scratch_len)?;
    let mut stages = Vec::with_capacity(s);
    let mut pressure = Vec::with_capacity(s);
    for stage in 0..s {
        for (values, expected) in [
            (&momentum[stage], op.face_count()),
            (&divergence[stage], op.cells()),
        ] {
            if values.len() != expected {
                return Err(Error::Length {
                    expected,
                    actual: values.len(),
                });
            }
        }
        let mut u = complex_zeros(op.face_count())?;
        for (k, &value) in momentum[stage].iter().enumerate() {
            budget.charge(1)?;
            if !value.is_finite() {
                return Err(Error::Nonfinite(k));
            }
            u[k] = C::new(value, 0.0);
        }
        velocities(&mut u, op, &plans.forward, &mut line, &mut scratch, budget)?;
        let mut p = complex_zeros(op.cells())?;
        for (k, &value) in divergence[stage].iter().enumerate() {
            budget.charge(1)?;
            if !value.is_finite() {
                return Err(Error::Nonfinite(k));
            }
            p[k] = C::new(value, 0.0);
        }
        transform(
            &mut p,
            op.shape(),
            op.shape()[1],
            &plans.forward,
            &mut line,
            &mut scratch,
            budget,
        )?;
        stages.push(u);
        pressure.push(p);
    }
    let norm = finite(
        (op.shape()[0] * op.shape()[2]) as f64,
        "correction normalization",
    )?;
    let inverse_horizontal_normalization = rounded(
        Some(Scaled::ONE.div(Scaled::new(norm))),
        "correction inverse normalization",
    )?;
    let mut compatibility = MixedCompatibility::default();
    for z in 0..op.shape()[2] {
        for x in 0..op.shape()[0] {
            let record = coupled_mixed(
                op,
                method,
                lambda,
                &mut stages,
                &mut pressure,
                x,
                z,
                budget,
                #[cfg(test)]
                &mut capture,
                #[cfg(test)]
                inverse_horizontal_normalization,
            )?;
            if x == 0 && z == 0 {
                compatibility = record;
            }
        }
    }
    let mut pairs = Vec::with_capacity(s);
    let mut imaginary = Vec::with_capacity(s);
    for stage in 0..s {
        velocities(
            &mut stages[stage],
            op,
            &plans.inverse,
            &mut line,
            &mut scratch,
            budget,
        )?;
        transform(
            &mut pressure[stage],
            op.shape(),
            op.shape()[1],
            &plans.inverse,
            &mut line,
            &mut scratch,
            budget,
        )?;
        let mut u = zeros(op.face_count())?;
        let mut p = zeros(op.cells())?;
        let mut im = [0.0_f64; 2];
        for (k, value) in stages[stage].iter().enumerate() {
            budget.charge(1)?;
            u[k] = rounded(
                Scaled::word(value.re).map(|v| v.div(Scaled::new(norm))),
                "correction velocity",
            )?;
            im[0] = im[0].max(
                rounded(
                    Scaled::word(value.im).map(|v| v.div(Scaled::new(norm))),
                    "correction velocity imaginary",
                )?
                .abs(),
            );
        }
        for (k, value) in pressure[stage].iter().enumerate() {
            budget.charge(1)?;
            p[k] = rounded(
                Scaled::word(value.re).map(|v| v.div(Scaled::new(norm)).div(Scaled::new(lambda))),
                "correction physical pressure",
            )?;
            im[1] = im[1].max(
                rounded(
                    Scaled::word(value.im)
                        .map(|v| v.div(Scaled::new(norm)).div(Scaled::new(lambda))),
                    "correction pressure imaginary",
                )?
                .abs(),
            );
        }
        let gauge = p[0];
        for value in &mut p {
            budget.charge(1)?;
            *value = rounded(Scaled::sum(*value, -gauge), "correction pressure gauge")?;
        }
        pairs.push((u, p));
        imaginary.push(im);
    }
    Ok(Corrected {
        solved: Solved {
            pairs,
            imaginary,
            workspace,
        },
        compatibility_sum: compatibility.sum,
        compatibility_first_row: compatibility.first,
        inverse_horizontal_normalization,
    })
}

#[allow(clippy::too_many_arguments)]
fn coupled_mixed(
    op: &ChannelStokes3,
    method: ChannelMethod3,
    lambda: f64,
    stages: &mut [Vec<C>],
    pressure: &mut [Vec<C>],
    x: usize,
    z: usize,
    budget: &mut ChannelBudget3,
    #[cfg(test)] capture: &mut Option<&mut dyn FnMut(CapturedCompatibility)>,
    #[cfg(test)] inverse_horizontal_normalization: f64,
) -> Result<MixedCompatibility, Error> {
    let ny = op.shape()[1];
    let mut compatibility = MixedCompatibility::default();
    if x == 0 && z == 0 {
        for (stage, stage_pressure) in pressure.iter().enumerate() {
            let mut re = Sum::default();
            let mut im = Sum::default();
            for j in 0..ny {
                budget.charge(2)?;
                let v = stage_pressure[pressure_index(op, j, x, z)];
                re.add(Scaled::word(v.re));
                im.add(Scaled::word(v.im));
            }
            budget.charge(4)?;
            compatibility.sum[stage] = [re.read()?, im.read()?];
            let first = stage_pressure[pressure_index(op, 0, x, z)];
            compatibility.first[stage] = [first.re, first.im];
        }
        #[cfg(test)]
        if let Some(tap) = capture {
            tap(CapturedCompatibility {
                sum: compatibility.sum,
                first: compatibility.first,
                inverse_normalization: inverse_horizontal_normalization,
            });
        }
    }
    let s = method.stages();
    let n = s * (4 * ny - 1);
    let b = 4 * s + 1;
    let mut a = Band::new(n, b)?;
    let mut rhs = complex_zeros(n)?;
    let gx = checked(symbol(x, op.shape()[0], op.inverse[0]))?;
    let gz = checked(symbol(z, op.shape()[2], op.inverse[2]))?;
    let h = horizontal_loss(op, x, z)?;
    for j in 0..ny {
        for (stage, stage_data) in stages.iter().enumerate() {
            for comp in 0..3 {
                if comp == 1 && j + 1 == ny {
                    continue;
                }
                let r = row(ny, s, j, stage, var(comp));
                let k = index(op, comp, j, x, z);
                budget.charge(1)?;
                rhs[r] = checked(stage_data[k])?;
                for other in 0..s {
                    a.add(
                        r,
                        row(ny, s, j, other, var(comp)),
                        C::new(method.temporal(stage, other), 0.0),
                        budget,
                    )?;
                }
                let (back, ahead, multiple) = vertical(op, comp, j);
                let diagonal = rounded(
                    Scaled::total([
                        product(&[lambda, h]),
                        product(&[lambda, op.rates[1], multiple]),
                    ]),
                    "band viscous diagonal",
                )?;
                a.add(r, r, C::new(diagonal, 0.0), budget)?;
                let off = rounded(
                    product(&[-lambda, op.rates[1]]),
                    "band viscous off diagonal",
                )?;
                if back {
                    a.add(
                        r,
                        row(ny, s, j - 1, stage, var(comp)),
                        C::new(off, 0.0),
                        budget,
                    )?;
                }
                if ahead {
                    a.add(
                        r,
                        row(ny, s, j + 1, stage, var(comp)),
                        C::new(off, 0.0),
                        budget,
                    )?;
                }
                if comp == 1 {
                    a.add(
                        r,
                        row(ny, s, j, stage, 3),
                        C::new(-op.inverse[1], 0.0),
                        budget,
                    )?;
                    a.add(
                        r,
                        row(ny, s, j + 1, stage, 3),
                        C::new(op.inverse[1], 0.0),
                        budget,
                    )?;
                } else {
                    a.add(
                        r,
                        row(ny, s, j, stage, 3),
                        if comp == 0 { gx } else { gz },
                        budget,
                    )?;
                }
            }
            let r = row(ny, s, j, stage, 3);
            budget.charge(1)?;
            rhs[r] = checked(pressure[stage][pressure_index(op, j, x, z)])?;
            if x == 0 && z == 0 && j == 0 {
                rhs[r] = C::new(0.0, 0.0);
                a.add(r, r, C::new(1.0, 0.0), budget)?;
            } else {
                a.add(r, row(ny, s, j, stage, 0), -gx.conj(), budget)?;
                a.add(r, row(ny, s, j, stage, 1), -gz.conj(), budget)?;
                if j + 1 < ny {
                    a.add(
                        r,
                        row(ny, s, j, stage, 2),
                        C::new(op.inverse[1], 0.0),
                        budget,
                    )?;
                }
                if j > 0 {
                    a.add(
                        r,
                        row(ny, s, j - 1, stage, 2),
                        C::new(-op.inverse[1], 0.0),
                        budget,
                    )?;
                }
            }
        }
    }
    a.factor(budget)?;
    a.solve(&mut rhs, budget)?;
    for j in 0..ny {
        for stage in 0..s {
            for comp in 0..3 {
                if comp != 1 || j + 1 < ny {
                    stages[stage][index(op, comp, j, x, z)] = rhs[row(ny, s, j, stage, var(comp))];
                }
            }
            pressure[stage][pressure_index(op, j, x, z)] = rhs[row(ny, s, j, stage, 3)];
        }
    }
    Ok(compatibility)
}
