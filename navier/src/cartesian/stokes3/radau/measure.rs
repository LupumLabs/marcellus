use super::*;

fn numerator(y1: f64, y2: f64, u0: f64, i: usize) -> Option<Scaled> {
    let c = if i == 0 {
        [3.0, 1.0, -4.0]
    } else {
        [-9.0, 5.0, 4.0]
    };
    Scaled::total([
        product(&[c[0], y1]),
        product(&[c[1], y2]),
        product(&[c[2], u0]),
    ])
}
fn weighted(v: Option<Scaled>, factors: &[f64]) -> Option<Scaled> {
    v.and_then(|v| product(factors).map(|w| w.mul(v)))
}
pub(super) fn assess(
    op: &PeriodicStokes3,
    source: &FaceVelocity3<'_>,
    fields: [(&FaceVelocity3<'_>, &KinematicPressure3<'_>); 2],
    forcing: &RadauTransport3Forcing<'_>,
    dt: f64,
    budget: &mut Stokes3Budget,
) -> Result<RadauTransport3Diagnostics, Error> {
    let n = op.grid.cells();
    let volume = op.grid.cell_volume();
    let mut momentum = [zeros(3 * n)?, zeros(3 * n)?];
    let mut divergence = [zeros(n)?, zeros(n)?];
    let mut maximum_momentum = [0.0_f64; 2];
    let mut maximum_divergence = [0.0_f64; 2];
    let mut inheritance = [0.0_f64; 2];
    let mut reconstruction = [0.0_f64; 2];
    let mut derivative_rounding = [0.0_f64; 2];
    let mut means =
        std::array::from_fn::<_, 2, _>(|_| std::array::from_fn::<_, 3, _>(|_| WorkSum::default()));
    let mut pmeans = std::array::from_fn::<_, 2, _>(|_| WorkSum::default());
    let mut drift = std::array::from_fn::<_, 3, _>(|_| WorkSum::default());
    // L,Q,|Q|,external,residual,|residual|,pressure,|pressure|,|external|; dt*b weighted.
    let mut sw =
        std::array::from_fn::<_, 2, _>(|_| std::array::from_fn::<_, 9, _>(|_| WorkSum::default()));
    // E0,E2,T,derivative rounding work/absolute,residual rounding work/absolute.
    let mut sums = std::array::from_fn::<_, 7, _>(|_| WorkSum::default());
    for i in 0..2 {
        let (u, p) = fields[i];
        let b = WEIGHTS[i];
        for (cell, d) in divergence[i].iter_mut().enumerate() {
            budget.charge(1)?;
            *d = op.cell_divergence(u.as_slice(), cell)?;
            maximum_divergence[i] = maximum_divergence[i].max(d.abs());
            pmeans[i].product(&[p.values[cell], 1.0 / n as f64]);
            sw[i][6].product(&[volume, dt, b, p.values[cell], *d]);
            sw[i][7].product(&[volume, dt, b, p.values[cell].abs(), d.abs()]);
        }
    }
    let two_dt = Scaled::new(dt).mul(Scaled::new(2.0));
    for (face, &u0) in source.values.iter().enumerate() {
        let alpha = face / n;
        let cell = face % n;
        let head = op
            .grid
            .neighbor(cell, [Axis3::X, Axis3::Y, Axis3::Z][alpha], true)
            .expect("admitted cell");
        let y = [fields[0].0.values[face], fields[1].0.values[face]];
        let numerators = [numerator(y[0], y[1], u0, 0), numerator(y[0], y[1], u0, 1)];
        let k = [
            round(numerators[0].map(|v| v.div(two_dt)))?,
            round(numerators[1].map(|v| v.div(two_dt)))?,
        ];
        let recon = [
            Scaled::total([
                Scaled::word(y[0]),
                Scaled::word(-u0),
                Scaled::total([product(&[-5.0, dt, k[0]]), product(&[dt, k[1]])])
                    .map(|v| v.div(Scaled::new(12.0))),
            ]),
            Scaled::total([
                Scaled::word(y[1]),
                Scaled::word(-u0),
                product(&[-0.75, dt, k[0]]),
                product(&[-0.25, dt, k[1]]),
            ]),
        ];
        sums[0].product(&[volume, 0.5, u0, u0]);
        sums[1].product(&[volume, 0.5, y[1], y[1]]);
        let combo = Scaled::total([
            product(&[3.0, y[0]]),
            Scaled::word(-y[1]),
            product(&[-2.0, u0]),
        ]);
        accumulate(
            &mut sums[2],
            combo.and_then(|v| product(&[volume, 0.125]).map(|w| w.mul(v).mul(v))),
        );
        drift[alpha].product(&[volume, y[1]]);
        drift[alpha].product(&[-volume, u0]);
        for i in 0..2 {
            budget.charge(1)?;
            let (u, p) = fields[i];
            let b = WEIGHTS[i];
            let f = forcing.at(STAGES[i]).values[face];
            let row = centered::flux::row(op, u.as_slice(), alpha, cell)?;
            let gradient = finite(
                (p.values[head] - p.values[cell]) * op.inverse_spacing[alpha],
                Stokes3Stage::Momentum,
            )?;
            let spatial = Scaled::total([
                row.convection,
                Scaled::word(-op.face_viscous(u.as_slice(), alpha, cell)?),
                Scaled::word(gradient),
                Scaled::word(-f),
            ]);
            let h = Scaled::total([numerators[i], spatial.map(|v| v.mul(two_dt))]);
            let r = round(h.map(|v| v.div(two_dt)))?;
            momentum[i][face] = r;
            maximum_momentum[i] = maximum_momentum[i].max(r.abs());
            let h_round = Scaled::total([product(&[2.0, dt, r]), h.map(Scaled::neg)]);
            let k_round =
                Scaled::total([product(&[2.0, dt, k[i]]), numerators[i].map(Scaled::neg)]);
            derivative_rounding[i] =
                derivative_rounding[i].max(round(k_round.map(|v| v.div(two_dt)))?.abs());
            reconstruction[i] = reconstruction[i].max(round(recon[i])?.abs());
            let avg = centered::flux::average(divergence[i][cell], divergence[i][head])?;
            inheritance[i] = inheritance[i]
                .max(round(Scaled::total([row.divergence, Scaled::word(-avg)]))?.abs());
            means[i][alpha].product(&[y[i], 1.0 / n as f64]);
            drift[alpha].product(&[-volume, dt, b, f]);
            for beta in [Axis3::X, Axis3::Y, Axis3::Z] {
                let next = op.grid.neighbor(cell, beta, true).expect("admitted cell");
                let jump = Scaled::sum(u.values[alpha * n + next], -y[i]);
                accumulate(
                    &mut sw[i][0],
                    jump.and_then(|v| {
                        product(&[volume, dt, b, op.rates[beta.index()]]).map(|w| w.mul(v).mul(v))
                    }),
                );
            }
            let q = weighted(row.divergence, &[volume, dt, b, 0.5, y[i], y[i]]);
            accumulate(&mut sw[i][1], q);
            accumulate(&mut sw[i][2], q.map(abs));
            sw[i][3].product(&[volume, dt, b, y[i], f]);
            sw[i][8].product(&[volume, dt, b, y[i].abs(), f.abs()]);
            let wr = weighted(h, &[volume, 0.5, b, y[i]]);
            accumulate(&mut sw[i][4], wr);
            accumulate(&mut sw[i][5], wr.map(abs));
            let kw = weighted(k_round, &[volume, 0.5, b, y[i]]);
            accumulate(&mut sums[3], kw);
            accumulate(&mut sums[4], kw.map(abs));
            let rw = weighted(h_round, &[volume, 0.5, b, y[i]]);
            accumulate(&mut sums[5], rw);
            accumulate(&mut sums[6], rw.map(abs));
        }
    }
    let stage_work =
        std::array::from_fn::<_, 2, _>(|i| -> Result<RadauTransport3StageWork, Error> {
            Ok(RadauTransport3StageWork {
                viscous_loss: sw[i][0].round()?,
                divergence_work: sw[i][1].round()?,
                absolute_divergence_work: sw[i][2].round()?,
                external_work: sw[i][3].round()?,
                absolute_external_work: sw[i][8].round()?,
                residual_work: sw[i][4].round()?,
                absolute_residual_work: sw[i][5].round()?,
                pressure_work: sw[i][6].round()?,
                absolute_pressure_work: sw[i][7].round()?,
            })
        });
    let [a, b] = stage_work;
    let stage_work = [a?, b?];
    let totals = std::array::from_fn::<_, 9, _>(|j| Scaled::total([sw[0][j].0, sw[1][j].0]));
    let defect = Scaled::total([
        sums[0].0.map(Scaled::neg),
        sums[1].0,
        sums[2].0,
        totals[0],
        totals[1],
        totals[3].map(Scaled::neg),
        totals[4].map(Scaled::neg),
        totals[6].map(Scaled::neg),
    ]);
    let work = RadauTransport3Work {
        source_energy: sums[0].round()?,
        energy: sums[1].round()?,
        temporal_dissipation: sums[2].round()?,
        viscous_loss: round(totals[0])?,
        divergence_work: round(totals[1])?,
        absolute_divergence_work: round(totals[2])?,
        external_work: round(totals[3])?,
        absolute_external_work: round(totals[8])?,
        residual_work: round(totals[4])?,
        absolute_residual_work: round(totals[5])?,
        pressure_work: round(totals[6])?,
        absolute_pressure_work: round(totals[7])?,
        derivative_rounding_work: sums[3].round()?,
        absolute_derivative_rounding_work: sums[4].round()?,
        residual_rounding_work: sums[5].round()?,
        absolute_residual_rounding_work: sums[6].round()?,
        defect: round(defect)?,
    };
    let mut mean_velocity = [[0.0; 3]; 2];
    let mut pressure_mean = [0.0; 2];
    let mut momentum_drift = [0.0; 3];
    for i in 0..2 {
        pressure_mean[i] = pmeans[i].round()?;
        for a in 0..3 {
            mean_velocity[i][a] = means[i][a].round()?;
        }
    }
    for a in 0..3 {
        momentum_drift[a] = drift[a].round()?;
    }
    Ok(RadauTransport3Diagnostics {
        momentum,
        divergence,
        maximum_momentum,
        maximum_divergence,
        mean_velocity,
        pressure_mean,
        velocity_imaginary: [0.0; 2],
        pressure_imaginary: [0.0; 2],
        divergence_inheritance: inheritance,
        momentum_drift,
        stage_reconstruction: reconstruction,
        derivative_rounding,
        stage_work,
        work,
    })
}
