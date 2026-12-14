use super::*;
use crate::reference::triple::{self, Term};
const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];
pub(in crate::cartesian::stokes3) fn average(a: f64, b: f64) -> Result<f64, Error> {
    round(
        Scaled::sum(a, b).map(|v| v.mul(Scaled::new(0.5))),
        CenteredTransport3Stage::Average,
    )
}
fn speed(grid: &Grid3, u: &[f64], alpha: usize, beta: Axis3, cell: usize) -> Result<f64, Error> {
    let head = grid
        .neighbor(cell, AXES[alpha], true)
        .expect("admitted cell");
    let offset = beta.index() * grid.cells();
    average(u[offset + cell], u[offset + head])
}
pub(in crate::cartesian::stokes3) fn check_cfl(
    op: &PeriodicStokes3,
    u: &[f64],
    dt: f64,
    theta: f64,
    iteration: usize,
    budget: &mut Stokes3Budget,
) -> Result<f64, Error> {
    let n = op.grid.cells();
    let mut maximum = 0.0_f64;
    for face in 0..op.grid.face_count() {
        budget.charge(1)?;
        let alpha = face / n;
        let cell = face % n;
        let mut terms = [Term {
            factors: [0; 3],
            subtract: false,
        }; 7];
        let mut reading = WorkSum::default();
        for beta in AXES {
            let back = op.grid.neighbor(cell, beta, false).expect("admitted cell");
            let positive = speed(&op.grid, u, alpha, beta, cell)?.max(0.0);
            let negative = (-speed(&op.grid, u, alpha, beta, back)?).max(0.0);
            for (side, value) in [positive, negative].into_iter().enumerate() {
                let inverse = op.inverse_spacing[beta.index()];
                terms[2 * beta.index() + side].factors =
                    [dt.to_bits(), inverse.to_bits(), value.to_bits()];
                reading.product(&[dt, inverse, value]);
            }
        }
        terms[6] = Term {
            factors: [theta.to_bits(), 1.0_f64.to_bits(), 1.0_f64.to_bits()],
            subtract: true,
        };
        let exact = triple::evaluate(&terms)?;
        if !exact.negative() && !exact.numerator().is_zero() {
            return Err(Error::Cfl {
                iteration,
                face,
                limit: theta,
                reading: reading.round().unwrap_or(f64::INFINITY),
            });
        }
        maximum = maximum.max(reading.round()?);
    }
    Ok(maximum)
}
/// One shared oriented centered transfer. Every value comes from one iterate.
pub(in crate::cartesian::stokes3) fn effective_force(
    op: &PeriodicStokes3,
    u: &[f64],
    external: &[f64],
    budget: &mut Stokes3Budget,
) -> Result<Vec<f64>, Error> {
    let n = op.grid.cells();
    let mut sums = Vec::new();
    sums.try_reserve_exact(op.grid.face_count())
        .map_err(|_| Stokes3Error::Allocation)?;
    sums.resize_with(op.grid.face_count(), WorkSum::default);
    for alpha in 0..3 {
        for beta in AXES {
            for cell in 0..n {
                budget.charge(1)?;
                let head = op.grid.neighbor(cell, beta, true).expect("admitted cell");
                let a = speed(&op.grid, u, alpha, beta, cell)?;
                let v = average(u[alpha * n + cell], u[alpha * n + head])?;
                let transfer = product(&[op.inverse_spacing[beta.index()], a, v]);
                accumulate(&mut sums[alpha * n + cell], transfer);
                accumulate(&mut sums[alpha * n + head], transfer.map(Scaled::neg));
            }
        }
    }
    let mut result = zeros(op.grid.face_count())?;
    for (i, value) in result.iter_mut().enumerate() {
        budget.charge(1)?;
        *value = round(
            Scaled::total([Scaled::word(external[i]), sums[i].0.map(Scaled::neg)]),
            CenteredTransport3Stage::Force,
        )?;
    }
    Ok(result)
}
pub(in crate::cartesian::stokes3) struct Row {
    pub(in crate::cartesian::stokes3) convection: Option<Scaled>,
    pub(in crate::cartesian::stokes3) divergence: Option<Scaled>,
}
/// Independently gathered candidate fluxes; no stale effective RHS is inspected.
pub(in crate::cartesian::stokes3) fn row(
    op: &PeriodicStokes3,
    u: &[f64],
    alpha: usize,
    cell: usize,
) -> Result<Row, Error> {
    row_with_coefficients(&op.grid, op.inverse_spacing, u, alpha, cell)
}

pub(super) fn row_with_coefficients(
    grid: &Grid3,
    inverse_spacing: [f64; 3],
    u: &[f64],
    alpha: usize,
    cell: usize,
) -> Result<Row, Error> {
    let n = grid.cells();
    let mut c = WorkSum::default();
    let mut d = WorkSum::default();
    for beta in AXES {
        let head = grid.neighbor(cell, beta, true).expect("admitted cell");
        let back = grid.neighbor(cell, beta, false).expect("admitted cell");
        let a = speed(grid, u, alpha, beta, cell)?;
        let b = speed(grid, u, alpha, beta, back)?;
        let inverse = inverse_spacing[beta.index()];
        c.product(&[
            inverse,
            a,
            average(u[alpha * n + cell], u[alpha * n + head])?,
        ]);
        c.product(&[
            -inverse,
            b,
            average(u[alpha * n + back], u[alpha * n + cell])?,
        ]);
        d.product(&[inverse, a]);
        d.product(&[-inverse, b]);
    }
    Ok(Row {
        convection: c.0,
        divergence: d.0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_closed_cfl_row_does_not_use_its_rounded_readout() {
        let op = PeriodicStokes3::new(
            Grid3::new(
                [3; 3],
                [3.0; 3],
                crate::cartesian::GridLimits {
                    cells: 27,
                    faces: 81,
                },
            )
            .unwrap(),
            0.25,
        )
        .unwrap();
        let mut u = vec![0.0; 81];
        u[..27].fill(1.0);
        assert_eq!(
            check_cfl(&op, &u, 0.25, 0.25, 0, &mut Stokes3Budget::new(81)).unwrap(),
            0.25
        );
        let below = f64::from_bits(0.25_f64.to_bits() - 1);
        assert!(matches!(
            check_cfl(&op, &u, 0.25, below, 0, &mut Stokes3Budget::new(81)),
            Err(Error::Cfl { .. })
        ));
        u[..27].fill(0.25);
        u[27..54].fill(2.0_f64.powi(-57));
        assert!(matches!(
            check_cfl(&op, &u, 1.0, 0.25, 0, &mut Stokes3Budget::new(81)),
            Err(Error::Cfl { reading: 0.25, .. })
        ));
    }
}
