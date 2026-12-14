use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn assess(
    op: &PeriodicStokes3,
    source: &FaceVelocity3<'_>,
    predictor: &FaceVelocity3<'_>,
    velocity: &FaceVelocity3<'_>,
    pressure: &KinematicPressure3<'_>,
    external: &FaceAcceleration3<'_>,
    dt: f64,
    linear: Stokes3Diagnostics,
    budget: &mut Stokes3Budget,
) -> Result<MomentumTransport3Diagnostics, MomentumTransport3Error> {
    let n = op.grid.cells();
    let volume = op.grid.cell_volume();
    let mut source_divergence = zeros(n)?;
    for (cell, d) in source_divergence.iter_mut().enumerate() {
        budget.charge(1)?;
        *d = op.cell_divergence(&source.values, cell)?;
    }
    let mut momentum = zeros(op.grid.face_count())?;
    let mut predictor_residual = zeros(op.grid.face_count())?;
    let mut divergence_inheritance = 0.0_f64;
    let mut drift = std::array::from_fn::<_, 3, _>(|_| WorkSum::default());
    // old, predictor, upwind, divergence, FE, predictor residual,
    // endpoint, BE, viscous rate, external, Stokes residual, pressure.
    let mut sums = std::array::from_fn::<_, 12, _>(|_| WorkSum::default());
    for face in 0..op.grid.face_count() {
        budget.charge(1)?;
        let alpha = face / n;
        let cell = face % n;
        let direction = [Axis3::X, Axis3::Y, Axis3::Z][alpha];
        let head = op
            .grid
            .neighbor(cell, direction, true)
            .expect("admitted cell");
        let u0 = source.values[face];
        let v = predictor.values[face];
        let u = velocity.values[face];
        let row = flux::row(op, &source.values, alpha, cell)?;
        let increment = Scaled::sum(v, -u0);
        let predictor_equation = Scaled::total([
            increment.map(|value| value.div(Scaled::new(dt))),
            row.convection,
        ]);
        predictor_residual[face] = round(predictor_equation, MomentumTransport3Stage::Assessment)?;
        let gradient = finite(
            (pressure.values[head] - pressure.values[cell]) * op.inverse_spacing[alpha],
            Stokes3Stage::Momentum,
        )?;
        momentum[face] = round(
            Scaled::total([
                Scaled::sum(u, -u0).map(|value| value.div(Scaled::new(dt))),
                row.convection,
                Scaled::word(-op.face_viscous(&velocity.values, alpha, cell)?),
                Scaled::word(gradient),
                Scaled::word(-external.values[face]),
            ]),
            MomentumTransport3Stage::Assessment,
        )?;
        let average = flux::average(source_divergence[cell], source_divergence[head])?;
        let inheritance = round(
            Scaled::total([row.divergence, Scaled::word(-average)]),
            MomentumTransport3Stage::Assessment,
        )?;
        divergence_inheritance = divergence_inheritance.max(inheritance.abs());
        sums[0].product(&[volume, 0.5, u0, u0]);
        sums[1].product(&[volume, 0.5, v, v]);
        accumulate(
            &mut sums[3],
            row.divergence
                .and_then(|d| product(&[volume, dt, 0.5, u0, u0]).map(|w| w.mul(d))),
        );
        accumulate(
            &mut sums[4],
            increment.map(|d| d.mul(d).mul(Scaled::new(volume)).mul(Scaled::new(0.5))),
        );
        sums[5].product(&[volume, dt, u0, predictor_residual[face]]);
        sums[6].product(&[volume, 0.5, u, u]);
        accumulate(
            &mut sums[7],
            Scaled::sum(u, -v).map(|d| d.mul(d).mul(Scaled::new(volume)).mul(Scaled::new(0.5))),
        );
        for beta in [Axis3::X, Axis3::Y, Axis3::Z] {
            let next = op.grid.neighbor(cell, beta, true).expect("admitted cell");
            let jump = Scaled::sum(velocity.values[alpha * n + next], -u);
            accumulate(
                &mut sums[8],
                jump.and_then(|d| {
                    product(&[volume, op.rates[beta.index()]]).map(|w| w.mul(d).mul(d))
                }),
            );
        }
        sums[9].product(&[volume, dt, u, external.values[face]]);
        sums[10].product(&[volume, dt, u, linear.momentum[face]]);
        drift[alpha].product(&[volume, u]);
        drift[alpha].product(&[-volume, u0]);
        drift[alpha].product(&[-volume, dt, external.values[face]]);
    }
    for alpha in 0..3 {
        for beta in [Axis3::X, Axis3::Y, Axis3::Z] {
            for cell in 0..n {
                budget.charge(1)?;
                let next = op.grid.neighbor(cell, beta, true).expect("admitted cell");
                let speed = flux::speed(op, &source.values, alpha, beta, cell)?;
                let jump = Scaled::sum(
                    source.values[alpha * n + next],
                    -source.values[alpha * n + cell],
                );
                accumulate(
                    &mut sums[2],
                    jump.and_then(|d| {
                        product(&[
                            volume,
                            dt,
                            0.5,
                            op.inverse_spacing[beta.index()],
                            speed.abs(),
                        ])
                        .map(|w| w.mul(d).mul(d))
                    }),
                );
            }
        }
    }
    for cell in 0..n {
        budget.charge(1)?;
        sums[11].product(&[volume, dt, pressure.values[cell], linear.divergence[cell]]);
    }
    let advection_change = Scaled::total([sums[1].0, sums[0].0.map(Scaled::neg)]);
    let advection_defect = Scaled::total([
        advection_change,
        sums[2].0,
        sums[3].0,
        sums[4].0.map(Scaled::neg),
        sums[5].0.map(Scaled::neg),
    ]);
    let defect = Scaled::total(sums.iter().enumerate().filter_map(|(i, sum)| match i {
        1 => None,
        0 | 4 | 5 | 9 | 10 | 11 => Some(sum.0.map(Scaled::neg)),
        8 => Some(sum.0.map(|v| v.mul(Scaled::new(dt)))),
        _ => Some(sum.0),
    }));
    let work = MomentumTransport3Work {
        source_energy: sums[0].round()?,
        predictor_energy: sums[1].round()?,
        energy: sums[6].round()?,
        advection_energy_change: round(advection_change, MomentumTransport3Stage::Assessment)?,
        upwind_dissipation: sums[2].round()?,
        divergence_work: sums[3].round()?,
        forward_euler_correction: sums[4].round()?,
        predictor_residual_work: sums[5].round()?,
        advection_defect: round(advection_defect, MomentumTransport3Stage::Assessment)?,
        temporal_dissipation: sums[7].round()?,
        viscous_dissipation: sums[8].round()?,
        external_work: sums[9].round()?,
        stokes_residual_work: sums[10].round()?,
        pressure_work: sums[11].round()?,
        defect: round(defect, MomentumTransport3Stage::Assessment)?,
    };
    let mut momentum_drift = [0.0; 3];
    for (out, sum) in momentum_drift.iter_mut().zip(drift) {
        *out = sum.round()?;
    }
    Ok(MomentumTransport3Diagnostics {
        linear,
        momentum,
        predictor_residual,
        source_divergence,
        divergence_inheritance,
        momentum_drift,
        work,
    })
}
