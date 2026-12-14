//! One mixed defect correction of an unfinished outer iteration.
use super::*;

pub(super) struct Defect {
    pub momentum: Vec<Vec<f64>>,
    pub divergence: Vec<Vec<f64>>,
    pub maximum_momentum: [f64; 2],
    pub maximum_divergence: [f64; 2],
}

pub(super) fn extra_workspace(op: &ChannelStokes3, method: ChannelMethod3) -> Result<usize, Error> {
    let s = method.stages();
    let sigma = std::mem::size_of::<Sum>().div_ceil(std::mem::size_of::<f64>());
    s.checked_mul(4)
        .and_then(|v| v.checked_mul(op.face_count()))
        .and_then(|v| {
            (sigma + 5)
                .checked_mul(s)
                .and_then(|q| q.checked_mul(op.cells()))
                .and_then(|q| v.checked_add(q))
        })
        .and_then(|v| v.checked_add(4096))
        .ok_or_else(|| ChannelError3::StorageOverflow.into())
}
pub(super) fn operations(op: &ChannelStokes3, method: ChannelMethod3) -> Result<u64, Error> {
    let s = method.stages() as u64;
    let m = u64::try_from(op.face_count()).map_err(|_| ChannelError3::StorageOverflow)?;
    let n = u64::try_from(op.cells()).map_err(|_| ChannelError3::StorageOverflow)?;
    let [nx, ny, nz] = op.shape().map(|v| v as u64);
    op.cost(method)?
        .worst_case_operations
        .checked_add(
            (2 + 8 * s)
                .checked_mul(m)
                .ok_or(ChannelError3::StorageOverflow)?,
        )
        .and_then(|v| (8 * s).checked_mul(n).and_then(|q| v.checked_add(q)))
        .and_then(|v| {
            nx.checked_add(nz)
                .and_then(|q| q.checked_mul(ny))
                .and_then(|q| q.checked_mul(s))
                .and_then(|q| v.checked_add(q))
        })
        .and_then(|v| (2 * s).checked_mul(ny).and_then(|q| v.checked_add(q)))
        .and_then(|v| v.checked_add(12 * s))
        .ok_or_else(|| ChannelError3::StorageOverflow.into())
}

fn viscous(op: &ChannelStokes3, u: &[f64], face: usize) -> Option<Scaled> {
    let mut sum = Sum::default();
    for axis in [Axis3::X, Axis3::Y, Axis3::Z] {
        for forward in [false, true] {
            if let Some(neighbor) = op.layout.component_neighbor(face, axis, forward) {
                sum.add(
                    Scaled::sum(u[neighbor], -u[face])
                        .map(|v| v.mul(Scaled::new(op.rates[axis.index()]))),
                );
            }
        }
    }
    for lower in [true, false] {
        if let Some(coefficient) = op.layout.wall(face, lower) {
            sum.add(product(&[
                -u[face],
                op.rates[1],
                match coefficient {
                    WallCoefficient3::One => 1.0,
                    WallCoefficient3::Two => 2.0,
                },
            ]));
        }
    }
    sum.0
}
fn gradient(op: &ChannelStokes3, p: &[f64], face: usize) -> Option<Scaled> {
    let f = op.layout.face(face).expect("stored face");
    Scaled::sum(p[f.head()], -p[f.tail()]).map(|v| v.mul(Scaled::new(op.inverse[f.axis().index()])))
}

// The error-free remainder decides whether the nearest sum needs one ulp up.
pub(super) fn imaginary_bound(a: f64, b: f64) -> Result<f64, Error> {
    let (large, small) = (a.max(b), a.min(b));
    let sum = finite(large + small, "refined imaginary bound")?;
    let remainder = small - (sum - large);
    Ok(finite(
        if remainder > 0.0 { sum.next_up() } else { sum },
        "refined imaginary bound",
    )?)
}

/// Complete velocity-unit momentum and cell-continuity RHS, rounded once.
pub(super) fn defect(
    op: &ChannelStokes3,
    source: &[f64],
    pairs: &[(Vec<f64>, Vec<f64>)],
    effective: &ChannelForcing3<'_>,
    dt: f64,
    budget: &mut ChannelBudget3,
) -> Result<Defect, Error> {
    let method = effective.method();
    let s = method.stages();
    let lambda = Scaled::new(dt).mul(Scaled::new(method.scale()));
    let mut result = Defect {
        momentum: Vec::with_capacity(s),
        divergence: Vec::with_capacity(s),
        maximum_momentum: [0.0; 2],
        maximum_divergence: [0.0; 2],
    };
    for (stage, (u, p)) in pairs.iter().enumerate() {
        let mut h = zeros(op.face_count())?;
        let mut sums = Vec::new();
        sums.try_reserve_exact(op.cells())
            .map_err(|_| ChannelError3::Allocation)?;
        sums.resize_with(op.cells(), Sum::default);
        let force = &effective.at(stage).expect("concrete stage").values;
        for (face, &value) in u.iter().enumerate() {
            budget.charge(1)?;
            let f = op.layout.face(face).expect("stored face");
            let flux = product(&[value, op.inverse[f.axis().index()]]);
            sums[f.tail()].add(flux);
            sums[f.head()].add(flux.map(Scaled::neg));
        }
        let mut d = zeros(op.cells())?;
        for (i, sum) in sums.iter().enumerate() {
            budget.charge(1)?;
            d[i] = rounded(sum.0.map(Scaled::neg), "refinement continuity RHS")?;
            result.maximum_divergence[stage] = result.maximum_divergence[stage].max(d[i].abs());
        }
        drop(sums);
        for face in 0..op.face_count() {
            budget.charge(1)?;
            let mut numerator = Sum::default();
            numerator.add(product(&[-method.source(stage), source[face]]));
            for (other, (v, _)) in pairs.iter().enumerate() {
                numerator.add(product(&[method.temporal(stage, other), v[face]]));
            }
            let spatial = Scaled::total([
                viscous(op, u, face).map(Scaled::neg),
                gradient(op, p, face),
                Scaled::word(-force[face]),
            ]);
            let value = Scaled::total([numerator.0, spatial.map(|v| v.mul(lambda))]);
            h[face] = rounded(value.map(Scaled::neg), "refinement momentum RHS")?;
            let r = rounded(value.map(|v| v.div(lambda)), "refinement linear defect")?;
            result.maximum_momentum[stage] = result.maximum_momentum[stage].max(r.abs());
        }
        result.momentum.push(h);
        result.divergence.push(d);
    }
    Ok(result)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn apply(
    op: &ChannelStokes3,
    source: &[f64],
    effective: &ChannelForcing3<'_>,
    solved: &mut spectral::Solved,
    original_before: [f64; 2],
    dt: f64,
    iteration: usize,
    workspace_limit: usize,
    budget: &mut ChannelBudget3,
    #[cfg(test)] capture: &mut Option<&mut dyn step::Capture>,
) -> Result<ChannelTransportRefinement3, Error> {
    budget.charge(0)?;
    let before = budget.remaining();
    let method = effective.method();
    let extra = extra_workspace(op, method)?;
    let limit = workspace_limit
        .checked_sub(extra)
        .ok_or(ChannelError3::StorageOverflow)?;
    let rhs = defect(op, source, &solved.pairs, effective, dt, budget)?;
    #[cfg(test)]
    if let Some(tap) = capture {
        tap.defect(
            iteration,
            &rhs.momentum,
            &rhs.divergence,
            rhs.maximum_momentum,
            rhs.maximum_divergence,
        );
    }
    let mut correction = {
        #[cfg(test)]
        let mut notify = |block: spectral::CapturedCompatibility| {
            if let Some(tap) = capture {
                tap.compatibility(
                    iteration,
                    block.sum,
                    block.first,
                    block.inverse_normalization,
                );
            }
        };
        spectral::correct(
            op,
            method,
            &rhs.momentum,
            &rhs.divergence,
            dt,
            limit,
            budget,
            #[cfg(test)]
            Some(&mut notify),
        )
    }
    .map_err(|error| match error {
        ChannelError3::Storage { requested, .. } => ChannelError3::Storage {
            requested: requested.saturating_add(extra),
            limit: workspace_limit,
        },
        other => other,
    })?;
    let peak = correction
        .solved
        .workspace
        .checked_add(extra)
        .ok_or(ChannelError3::StorageOverflow)?;
    let mut record = ChannelTransportRefinement3 {
        iteration,
        original_before,
        linear_before: rhs.maximum_momentum,
        divergence_before: rhs.maximum_divergence,
        compatibility_sum: correction.compatibility_sum,
        compatibility_first_row: correction.compatibility_first_row,
        compatibility_adjustment: correction.compatibility_sum.map(|v| v.map(|x| -x)),
        inverse_horizontal_normalization: correction.inverse_horizontal_normalization,
        workspace_values: peak,
        ..ChannelTransportRefinement3::default()
    };
    #[cfg(test)]
    if let Some(tap) = capture {
        tap.correction(iteration, &correction.solved.pairs);
        tap.refinement(step::CapturedRefinement::Correction, &record);
    }
    drop(rhs);
    for (stage, ((u, p), (du, dp))) in solved
        .pairs
        .iter_mut()
        .zip(&correction.solved.pairs)
        .enumerate()
    {
        for (value, &delta) in u.iter_mut().zip(du) {
            budget.charge(1)?;
            *value = rounded(Scaled::sum(*value, delta), "refined velocity")?;
        }
        for (value, &delta) in p.iter_mut().zip(dp) {
            budget.charge(1)?;
            *value = rounded(Scaled::sum(*value, delta), "refined pressure")?;
        }
        let gauge = p[0];
        for value in p {
            budget.charge(1)?;
            *value = rounded(Scaled::sum(*value, -gauge), "refined pressure gauge")?;
        }
        budget.charge(8)?;
        for axis in 0..2 {
            solved.imaginary[stage][axis] = imaginary_bound(
                solved.imaginary[stage][axis],
                correction.solved.imaginary[stage][axis],
            )?;
        }
    }
    correction.solved.pairs.clear();
    drop(correction);
    let after = defect(op, source, &solved.pairs, effective, dt, budget)?;
    record.linear_after = after.maximum_momentum;
    record.divergence_after = after.maximum_divergence;
    record.operations = before - budget.remaining();
    #[cfg(test)]
    if let Some(tap) = capture {
        tap.refinement(step::CapturedRefinement::Linear, &record);
    }
    Ok(record)
}
