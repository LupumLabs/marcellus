use super::*;
pub(super) fn assess(
    op: &PeriodicStokes3,
    source: &FaceVelocity3<'_>,
    velocity: &FaceVelocity3<'_>,
    pressure: &KinematicPressure3<'_>,
    external: &FaceAcceleration3<'_>,
    dt: f64,
    budget: &mut Stokes3Budget,
) -> Result<CenteredTransport3Diagnostics, Error> {
    let n = op.grid.cells();
    let volume = op.grid.cell_volume();
    let mut momentum = zeros(3 * n)?;
    let mut divergence = zeros(n)?;
    let mut maximum_divergence = 0.0_f64;
    let mut maximum_momentum = 0.0_f64;
    let mut inheritance = 0.0_f64;
    let mut means = [WorkSum::default(), WorkSum::default(), WorkSum::default()];
    let mut drift = [WorkSum::default(), WorkSum::default(), WorkSum::default()];
    let mut pmean = WorkSum::default();
    // source E, E, B, L rate, Q, |Q|, external, residual, |residual|, pressure, |pressure|.
    let mut sums = std::array::from_fn::<_, 11, _>(|_| WorkSum::default());
    for (cell, d) in divergence.iter_mut().enumerate() {
        budget.charge(1)?;
        *d = op.cell_divergence(&velocity.values, cell)?;
        maximum_divergence = maximum_divergence.max(d.abs());
        pmean.product(&[pressure.values[cell], 1.0 / n as f64]);
        sums[9].product(&[volume, dt, pressure.values[cell], *d]);
        sums[10].product(&[volume, dt, pressure.values[cell].abs(), d.abs()]);
    }
    for (face, r) in momentum.iter_mut().enumerate() {
        budget.charge(1)?;
        let alpha = face / n;
        let cell = face % n;
        let head = op
            .grid
            .neighbor(cell, [Axis3::X, Axis3::Y, Axis3::Z][alpha], true)
            .expect("admitted cell");
        let u = velocity.values[face];
        let u0 = source.values[face];
        let delta = Scaled::sum(u, -u0);
        let row = flux::row(op, &velocity.values, alpha, cell)?;
        let gradient = finite(
            (pressure.values[head] - pressure.values[cell]) * op.inverse_spacing[alpha],
            Stokes3Stage::Momentum,
        )?;
        *r = round(
            Scaled::total([
                delta.map(|v| v.div(Scaled::new(dt))),
                row.convection,
                Scaled::word(-op.face_viscous(&velocity.values, alpha, cell)?),
                Scaled::word(gradient),
                Scaled::word(-external.values[face]),
            ]),
            CenteredTransport3Stage::Assessment,
        )?;
        maximum_momentum = maximum_momentum.max(r.abs());
        let average = flux::average(divergence[cell], divergence[head])?;
        inheritance = inheritance.max(
            round(
                Scaled::total([row.divergence, Scaled::word(-average)]),
                CenteredTransport3Stage::Assessment,
            )?
            .abs(),
        );
        means[alpha].product(&[u, 1.0 / n as f64]);
        drift[alpha].product(&[volume, u]);
        drift[alpha].product(&[-volume, u0]);
        drift[alpha].product(&[-volume, dt, external.values[face]]);
        sums[0].product(&[volume, 0.5, u0, u0]);
        sums[1].product(&[volume, 0.5, u, u]);
        accumulate(
            &mut sums[2],
            delta.and_then(|d| product(&[volume, 0.5]).map(|w| w.mul(d).mul(d))),
        );
        for beta in [Axis3::X, Axis3::Y, Axis3::Z] {
            let next = op.grid.neighbor(cell, beta, true).expect("admitted cell");
            let jump = Scaled::sum(velocity.values[alpha * n + next], -u);
            accumulate(
                &mut sums[3],
                jump.and_then(|d| {
                    product(&[volume, op.rates[beta.index()]]).map(|w| w.mul(d).mul(d))
                }),
            );
        }
        let q = row
            .divergence
            .and_then(|d| product(&[volume, dt, 0.5, u, u]).map(|w| w.mul(d)));
        accumulate(&mut sums[4], q);
        accumulate(
            &mut sums[5],
            q.map(|q| if q.is_negative() { q.neg() } else { q }),
        );
        sums[6].product(&[volume, dt, u, external.values[face]]);
        sums[7].product(&[volume, dt, u, *r]);
        sums[8].product(&[volume, dt, u.abs(), r.abs()]);
    }
    let defect = Scaled::total(sums.iter().enumerate().filter_map(|(i, s)| match i {
        5 | 8 | 10 => None,
        0 | 6 | 7 | 9 => Some(s.0.map(Scaled::neg)),
        3 => Some(s.0.map(|v| v.mul(Scaled::new(dt)))),
        _ => Some(s.0),
    }));
    let work = CenteredTransport3Work {
        source_energy: sums[0].round()?,
        energy: sums[1].round()?,
        temporal_dissipation: sums[2].round()?,
        viscous_dissipation: sums[3].round()?,
        divergence_work: sums[4].round()?,
        absolute_divergence_work: sums[5].round()?,
        external_work: sums[6].round()?,
        residual_work: sums[7].round()?,
        absolute_residual_work: sums[8].round()?,
        pressure_work: sums[9].round()?,
        absolute_pressure_work: sums[10].round()?,
        defect: round(defect, CenteredTransport3Stage::Assessment)?,
    };
    let mut mean_velocity = [0.0; 3];
    let mut momentum_drift = [0.0; 3];
    for (out, sum) in mean_velocity.iter_mut().zip(means) {
        *out = sum.round()?;
    }
    for (out, sum) in momentum_drift.iter_mut().zip(drift) {
        *out = sum.round()?;
    }
    Ok(CenteredTransport3Diagnostics {
        momentum,
        divergence,
        maximum_momentum,
        maximum_divergence,
        mean_velocity,
        pressure_mean: pmean.round()?,
        velocity_imaginary: 0.0,
        pressure_imaginary: 0.0,
        divergence_inheritance: inheritance,
        momentum_drift,
        work,
    })
}
