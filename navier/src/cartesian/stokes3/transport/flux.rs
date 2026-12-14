use super::*;
use crate::reference::triple::{self, Term};

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

pub(super) fn average(a: f64, b: f64) -> Result<f64, MomentumTransport3Error> {
    round(
        Scaled::sum(a, b).map(|v| v.mul(Scaled::new(0.5))),
        MomentumTransport3Stage::Speed,
    )
}

/// Normal speed at the positive beta boundary of the alpha component's dual cell.
pub(super) fn speed(
    op: &PeriodicStokes3,
    source: &[f64],
    alpha: usize,
    beta: Axis3,
    cell: usize,
) -> Result<f64, MomentumTransport3Error> {
    let next_alpha = op
        .grid
        .neighbor(cell, AXES[alpha], true)
        .expect("admitted cell");
    let offset = beta.index() * op.grid.cells();
    average(source[offset + cell], source[offset + next_alpha])
}

pub(super) fn check_cfl(
    op: &PeriodicStokes3,
    source: &[f64],
    dt: f64,
    theta: f64,
    budget: &mut Stokes3Budget,
) -> Result<f64, MomentumTransport3Error> {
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
            let positive = speed(op, source, alpha, beta, cell)?.max(0.0);
            let negative = (-speed(op, source, alpha, beta, back)?).max(0.0);
            let inverse = op.inverse_spacing[beta.index()];
            for (side, value) in [positive, negative].into_iter().enumerate() {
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
            return Err(MomentumTransport3Error::Cfl {
                face,
                limit: theta,
                reading: reading.round().unwrap_or(f64::INFINITY),
            });
        }
        maximum = maximum.max(reading.round()?);
    }
    Ok(maximum)
}

pub(super) fn predict(
    op: &PeriodicStokes3,
    source: &[f64],
    dt: f64,
    budget: &mut Stokes3Budget,
) -> Result<Vec<f64>, MomentumTransport3Error> {
    let n = op.grid.cells();
    let mut sums = Vec::new();
    sums.try_reserve_exact(op.grid.face_count())
        .map_err(|_| Stokes3Error::Allocation)?;
    sums.resize_with(op.grid.face_count(), WorkSum::default);
    for alpha in 0..3 {
        for beta in AXES {
            for cell in 0..n {
                budget.charge(1)?;
                let next = op.grid.neighbor(cell, beta, true).expect("admitted cell");
                let a = speed(op, source, alpha, beta, cell)?;
                let donor = source[alpha * n + if a >= 0.0 { cell } else { next }];
                // One oriented flux, shared by the two incident component dual cells.
                let transfer = product(&[a, donor, op.inverse_spacing[beta.index()]]);
                accumulate(&mut sums[alpha * n + cell], transfer);
                accumulate(&mut sums[alpha * n + next], transfer.map(Scaled::neg));
            }
        }
    }
    let mut predictor = zeros(op.grid.face_count())?;
    for (i, value) in predictor.iter_mut().enumerate() {
        budget.charge(1)?;
        // Fixed-size arithmetic: do not invoke the optional BigInt output-
        // boundary fallback, whose allocation is outside this workspace law.
        *value = round(
            Scaled::total([
                Scaled::word(source[i]),
                sums[i].0.map(|v| v.mul(Scaled::new(dt)).neg()),
            ]),
            MomentumTransport3Stage::Predictor,
        )?;
    }
    Ok(predictor)
}

pub(super) struct Row {
    pub(super) convection: Option<Scaled>,
    pub(super) divergence: Option<Scaled>,
}

/// Independent gather of all six dual faces, rather than reading predictor accumulators.
pub(super) fn row(
    op: &PeriodicStokes3,
    source: &[f64],
    alpha: usize,
    cell: usize,
) -> Result<Row, MomentumTransport3Error> {
    let n = op.grid.cells();
    let mut convection = WorkSum::default();
    let mut divergence = WorkSum::default();
    for beta in AXES {
        let next = op.grid.neighbor(cell, beta, true).expect("admitted cell");
        let back = op.grid.neighbor(cell, beta, false).expect("admitted cell");
        let forward = speed(op, source, alpha, beta, cell)?;
        let backward = speed(op, source, alpha, beta, back)?;
        let inverse = op.inverse_spacing[beta.index()];
        convection.product(&[
            inverse,
            forward,
            source[alpha * n + if forward >= 0.0 { cell } else { next }],
        ]);
        convection.product(&[
            -inverse,
            backward,
            source[alpha * n + if backward >= 0.0 { back } else { cell }],
        ]);
        divergence.product(&[inverse, forward]);
        divergence.product(&[-inverse, backward]);
    }
    Ok(Row {
        convection: convection.0,
        divergence: divergence.0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn average_rescues_range_and_cfl_equality_is_exact() {
        assert_eq!(average(f64::MAX, f64::MAX).unwrap(), f64::MAX);
        assert_eq!(average(f64::MAX, -f64::MAX).unwrap(), 0.0);
        let grid = Grid3::new(
            [3; 3],
            [3.0; 3],
            crate::cartesian::GridLimits {
                cells: 27,
                faces: 81,
            },
        )
        .unwrap();
        let op = PeriodicStokes3::new(grid, 1.0).unwrap();
        let u = vec![1.0; 81];
        assert_eq!(
            check_cfl(&op, &u, 0.25, 0.75, &mut Stokes3Budget::new(81)).unwrap(),
            0.75
        );
        let smaller = f64::from_bits(0.75_f64.to_bits() - 1);
        assert!(matches!(
            check_cfl(&op, &u, 0.25, smaller, &mut Stokes3Budget::new(81)),
            Err(MomentumTransport3Error::Cfl { face: 0, .. })
        ));
        // A rounded outgoing sum equals theta while the exact stored-word sum
        // is strictly larger. This must refuse, rather than certify the display.
        let mut hidden = vec![0.0; 81];
        hidden[..27].fill(0.5);
        hidden[27..54].fill(2.0_f64.powi(-55));
        assert!(matches!(
            check_cfl(&op, &hidden, 1.0, 0.5, &mut Stokes3Budget::new(81)),
            Err(MomentumTransport3Error::Cfl {
                face: 0,
                reading: 0.5,
                ..
            })
        ));
        hidden[..27].fill(1.0);
        hidden[27..].fill(0.0);
        assert_eq!(
            check_cfl(&op, &hidden, 1.0, 1.0, &mut Stokes3Budget::new(81)).unwrap(),
            1.0
        );
    }
}
