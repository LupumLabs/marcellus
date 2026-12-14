//! Fresh original-source nonlinear residuals and the complete physical ledger.
use super::super::measure::{derivative, divergence, gradient, viscous};
use super::*;

pub(super) fn assess(
    op: &ChannelStokes3,
    source: &[f64],
    stages: &[(&[f64], &[f64])],
    forcing: &ChannelForcing3<'_>,
    dt: f64,
    budget: &mut ChannelBudget3,
) -> Result<ChannelTransportDiagnostics3, Error> {
    let fields: [&[f64]; 2] = [
        &forcing.at(0).expect("concrete first stage").values,
        forcing.at(1).map_or(&[], |v| v.values.as_slice()),
    ];
    assess_fields(
        op,
        source,
        stages,
        forcing.method(),
        &fields[..forcing.method().stages()],
        dt,
        budget,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn assess_fields(
    op: &ChannelStokes3,
    source: &[f64],
    stages: &[(&[f64], &[f64])],
    method: ChannelMethod3,
    forcing: &[&[f64]],
    dt: f64,
    budget: &mut ChannelBudget3,
) -> Result<ChannelTransportDiagnostics3, Error> {
    let s = method.stages();
    let source_divergence = maximum(&divergence(op, source, budget)?);
    let endpoint = stages[s - 1].0;
    let mut old_energy = Sum::default();
    let mut energy = Sum::default();
    let mut temporal = Sum::default();
    let mut delta_momentum = [Sum::default(); 3];
    for (face, &old) in source.iter().enumerate() {
        budget.charge(1)?;
        let component = op.layout.face(face).expect("stored face").axis().index();
        old_energy.add(product(&[0.5, op.volume, old, old]));
        energy.add(product(&[0.5, op.volume, endpoint[face], endpoint[face]]));
        delta_momentum[component]
            .add(Scaled::sum(endpoint[face], -old).map(|v| v.mul(Scaled::new(op.volume))));
        let difference = match method {
            ChannelMethod3::BackwardEuler => Scaled::sum(endpoint[face], -old),
            ChannelMethod3::RadauIIA => Scaled::total([
                product(&[3.0, stages[0].0[face]]),
                Scaled::word(-endpoint[face]),
                product(&[-2.0, old]),
            ]),
        };
        temporal.add(difference.map(|v| {
            v.mul(v)
                .mul(Scaled::new(op.volume))
                .mul(Scaled::new(if s == 1 { 0.5 } else { 0.125 }))
        }));
    }
    let mut diagnostics = Vec::new();
    diagnostics
        .try_reserve_exact(s)
        .map_err(|_| ChannelError3::Allocation)?;
    let mut total = ChannelTransportWork3 {
        old_energy: old_energy.read()?,
        energy: energy.read()?,
        temporal_loss: temporal.read()?,
        ..ChannelTransportWork3::default()
    };
    let mut interior_total = Sum::default();
    let mut wall_total = Sum::default();
    let mut external_total = Sum::default();
    let mut abs_external_total = Sum::default();
    let mut residual_total = Sum::default();
    let mut abs_residual_total = Sum::default();
    let mut pressure_total = Sum::default();
    let mut abs_pressure_total = Sum::default();
    let mut divergence_total = Sum::default();
    let mut abs_divergence_total = Sum::default();
    let mut convection_total = Sum::default();
    let mut cut_total = [[Sum::default(); 3]; 2];
    let mut abs_cut_total = [[Sum::default(); 3]; 2];
    for (stage, &(u, p)) in stages.iter().enumerate() {
        let mut momentum = zeros(op.face_count())?;
        let divergence = divergence(op, u, budget)?;
        let weight = method.weight(stage);
        let mut interior = Sum::default();
        let mut wall = Sum::default();
        let mut wall_momentum = [[Sum::default(); 3]; 2];
        let mut pressure_momentum = [Sum::default(); 3];
        let mut external_momentum = [Sum::default(); 3];
        let mut residual_momentum = [Sum::default(); 3];
        let mut external = Sum::default();
        let mut abs_external = Sum::default();
        let mut residual = Sum::default();
        let mut abs_residual = Sum::default();
        let mut pressure = Sum::default();
        let mut abs_pressure = Sum::default();
        let mut reconstruction = 0.0_f64;
        let mut derivative_rounding = 0.0_f64;
        let mut residual_rounding = 0.0_f64;
        let mut inheritance = 0.0_f64;
        let mut divergence_work = Sum::default();
        let mut abs_divergence_work = Sum::default();
        let mut convection_work = Sum::default();
        let mut cut_reaction = [[Sum::default(); 3]; 2];
        let mut abs_cut_reaction = [[Sum::default(); 3]; 2];
        let mut abs_wall_momentum = [[Sum::default(); 3]; 2];
        let mut convection_momentum = [Sum::default(); 3];
        let force = forcing[stage];
        for face in 0..op.face_count() {
            budget.charge(1)?;
            let component = op.layout.face(face).expect("stored face").axis().index();
            let k = derivative(method, source[face], stages, face, stage, dt)?;
            let naive = match method {
                ChannelMethod3::BackwardEuler => (u[face] - source[face]) / dt,
                ChannelMethod3::RadauIIA => {
                    (method.temporal(stage, 0) * stages[0].0[face]
                        + method.temporal(stage, 1) * stages[1].0[face]
                        - method.source(stage) * source[face])
                        / (2.0 * dt)
                }
            };
            derivative_rounding = derivative_rounding
                .max(finite(naive - k, "derivative evaluation discrepancy")?.abs());
            let reconstruction_error = if s == 1 {
                Scaled::total([
                    Scaled::word(u[face]),
                    Scaled::word(-source[face]),
                    product(&[-dt, k]),
                ])
            } else {
                let k1 = derivative(method, source[face], stages, face, 0, dt)?;
                let k2 = derivative(method, source[face], stages, face, 1, dt)?;
                let combination = if stage == 0 {
                    Scaled::total([product(&[5.0, k1]), Scaled::word(-k2)])
                        .map(|v| v.div(Scaled::new(12.0)))
                } else {
                    Scaled::total([product(&[3.0, k1]), Scaled::word(k2)])
                        .map(|v| v.div(Scaled::new(4.0)))
                };
                Scaled::total([
                    Scaled::word(u[face]),
                    Scaled::word(-source[face]),
                    combination.map(|v| v.mul(Scaled::new(-dt))),
                ])
            };
            reconstruction =
                reconstruction.max(rounded(reconstruction_error, "stage reconstruction")?.abs());
            let row = flux::row(op, u, face)?;
            let decoded = op.layout.face(face).ok_or(ChannelError3::Dimensions)?;
            let inherited = Scaled::total([
                row.divergence,
                product(&[-0.5, divergence[decoded.tail()]]),
                product(&[-0.5, divergence[decoded.head()]]),
            ]);
            inheritance = inheritance.max(rounded(inherited, "dual divergence inheritance")?.abs());
            let q = product(&[dt, weight, 0.5, op.volume, u[face], u[face]])
                .and_then(|factor| row.divergence.map(|v| v.mul(factor)));
            divergence_work.add(q);
            abs_divergence_work.add(absolute(q));
            let cw = product(&[dt, weight, op.volume, u[face]])
                .and_then(|factor| row.convection.map(|v| v.mul(factor)));
            convection_work.add(cw);
            convection_momentum[component]
                .add(row.convection.map(|v| v.mul(Scaled::new(op.volume))));
            for side in 0..2 {
                cut_reaction[side][component].add(row.cut_reaction[side]);
                abs_cut_reaction[side][component].add(absolute(row.cut_reaction[side]));
            }
            let a = viscous(op, u, face)?;
            let g = gradient(op, p, face)?;
            let unscaled = rounded(
                Scaled::total([
                    Scaled::word(k),
                    row.convection,
                    Scaled::word(-a),
                    Scaled::word(g),
                    Scaled::word(-force[face]),
                ]),
                "unscaled original-source nonlinear residual",
            )?;
            let mut numerator = Sum::default();
            numerator.add(product(&[-method.source(stage), source[face]]));
            for (other, (velocity, _)) in stages.iter().enumerate() {
                numerator.add(product(&[method.temporal(stage, other), velocity[face]]));
            }
            let spatial = Scaled::total([
                row.convection,
                Scaled::word(-a),
                Scaled::word(g),
                Scaled::word(-force[face]),
            ]);
            let h = Scaled::total([
                numerator.0,
                spatial.map(|v| v.mul(Scaled::new(dt)).mul(Scaled::new(method.scale()))),
            ]);
            let r = rounded(
                h.map(|v| v.div(Scaled::new(dt)).div(Scaled::new(method.scale()))),
                "H-scaled original-source nonlinear residual",
            )?;
            residual_rounding = residual_rounding
                .max(finite(unscaled - r, "nonlinear residual evaluation discrepancy")?.abs());
            momentum[face] = r;
            let wf = product(&[dt, weight, op.volume, u[face], force[face]]);
            external.add(wf);
            abs_external.add(absolute(wf));
            let wr = product(&[dt, weight, op.volume, u[face], r]);
            residual.add(wr);
            abs_residual.add(absolute(wr));
            external_momentum[component].add(product(&[op.volume, force[face]]));
            residual_momentum[component].add(product(&[op.volume, r]));
            pressure_momentum[component].add(product(&[-op.volume, g]));
            for axis in [Axis3::X, Axis3::Y, Axis3::Z] {
                if let Some(neighbor) = op.layout.component_neighbor(face, axis, true)
                    && let Some(jump) = Scaled::sum(u[neighbor], -u[face])
                {
                    interior.add(Some(
                        jump.mul(jump)
                            .mul(Scaled::new(op.rates[axis.index()]))
                            .mul(Scaled::new(op.volume)),
                    ));
                }
            }
            for (lower, i) in [(true, 0), (false, 1)] {
                if let Some(coefficient) = op.layout.wall(face, lower) {
                    let c = match coefficient {
                        WallCoefficient3::One => 1.0,
                        WallCoefficient3::Two => 2.0,
                    };
                    wall.add(product(&[op.volume, c, op.rates[1], u[face], u[face]]));
                    wall_momentum[i][component].add(product(&[
                        -op.volume,
                        c,
                        op.rates[1],
                        u[face],
                    ]));
                    abs_wall_momentum[i][component].add(absolute(product(&[
                        -op.volume,
                        c,
                        op.rates[1],
                        u[face],
                    ])));
                }
            }
        }
        for cell in 0..op.cells() {
            budget.charge(1)?;
            let wp = product(&[dt, weight, op.volume, p[cell], divergence[cell]]);
            pressure.add(wp);
            abs_pressure.add(absolute(wp));
        }
        let mut work = ChannelStageWork3 {
            interior_dissipation: interior.read()?,
            wall_dissipation: wall.read()?,
            external_work: external.read()?,
            absolute_external_work: abs_external.read()?,
            residual_work: residual.read()?,
            absolute_residual_work: abs_residual.read()?,
            pressure_work: pressure.read()?,
            absolute_pressure_work: abs_pressure.read()?,
            ..ChannelStageWork3::default()
        };
        let mut nonlinear = ChannelTransportStageWork3::default();
        for a in 0..3 {
            work.external_momentum[a] = external_momentum[a].read()?;
            work.residual_momentum[a] = residual_momentum[a].read()?;
            work.pressure_momentum[a] = pressure_momentum[a].read()?;
            for (side, values) in wall_momentum.iter().enumerate() {
                work.wall_momentum[side][a] = values[a].read()?;
                nonlinear.absolute_wall_momentum[side][a] = abs_wall_momentum[side][a].read()?;
                nonlinear.cut_reaction[side][a] = cut_reaction[side][a].read()?;
                nonlinear.absolute_cut_reaction[side][a] = abs_cut_reaction[side][a].read()?;
                cut_total[side][a].add(
                    cut_reaction[side][a]
                        .0
                        .map(|v| v.mul(Scaled::new(dt)).mul(Scaled::new(weight))),
                );
                abs_cut_total[side][a].add(
                    abs_cut_reaction[side][a]
                        .0
                        .map(|v| v.mul(Scaled::new(dt)).mul(Scaled::new(weight))),
                );
            }
            nonlinear.cut_balance[a] = rounded(
                Scaled::total([
                    convection_momentum[a].0,
                    cut_reaction[0][a].0,
                    cut_reaction[1][a].0,
                ]),
                "represented cut momentum identity",
            )?;
            let transfer = Scaled::total([
                external_momentum[a].0,
                residual_momentum[a].0,
                pressure_momentum[a].0,
                wall_momentum[0][a].0,
                wall_momentum[1][a].0,
                cut_reaction[0][a].0,
                cut_reaction[1][a].0,
            ]);
            delta_momentum[a]
                .add(transfer.map(|v| v.mul(Scaled::new(-dt)).mul(Scaled::new(weight))));
        }
        interior_total.add(
            interior
                .0
                .map(|v| v.mul(Scaled::new(dt)).mul(Scaled::new(weight))),
        );
        wall_total.add(
            wall.0
                .map(|v| v.mul(Scaled::new(dt)).mul(Scaled::new(weight))),
        );
        external_total.add(external.0);
        abs_external_total.add(abs_external.0);
        residual_total.add(residual.0);
        abs_residual_total.add(abs_residual.0);
        pressure_total.add(pressure.0);
        abs_pressure_total.add(abs_pressure.0);
        nonlinear.flow = work;
        nonlinear.divergence_work = divergence_work.read()?;
        nonlinear.absolute_divergence_work = abs_divergence_work.read()?;
        nonlinear.convection_work = convection_work.read()?;
        nonlinear.convection_pairing_defect = rounded(
            Scaled::total([convection_work.0, divergence_work.0.map(Scaled::neg)]),
            "centered energy pairing",
        )?;
        divergence_total.add(divergence_work.0);
        abs_divergence_total.add(abs_divergence_work.0);
        convection_total.add(convection_work.0);
        diagnostics.push(ChannelTransportStageDiagnostics3 {
            flow: ChannelStageDiagnostics3 {
                momentum,
                divergence,
                velocity_imaginary: 0.0,
                pressure_imaginary: 0.0,
                pressure_gauge: p[0],
                work,
                reconstruction,
                derivative_rounding,
            },
            work: nonlinear,
            divergence_inheritance: inheritance,
            residual_rounding,
        });
    }
    total.interior_loss = interior_total.read()?;
    total.wall_loss = wall_total.read()?;
    total.external_work = external_total.read()?;
    total.absolute_external_work = abs_external_total.read()?;
    total.residual_work = residual_total.read()?;
    total.absolute_residual_work = abs_residual_total.read()?;
    total.pressure_work = pressure_total.read()?;
    total.absolute_pressure_work = abs_pressure_total.read()?;
    total.divergence_work = divergence_total.read()?;
    total.absolute_divergence_work = abs_divergence_total.read()?;
    total.convection_work = convection_total.read()?;
    total.convection_pairing_defect = rounded(
        Scaled::total([convection_total.0, divergence_total.0.map(Scaled::neg)]),
        "total centered energy pairing",
    )?;
    for side in 0..2 {
        for axis in 0..3 {
            total.cut_impulse[side][axis] = cut_total[side][axis].read()?;
            total.absolute_cut_impulse[side][axis] = abs_cut_total[side][axis].read()?;
        }
    }
    total.defect = rounded(
        Scaled::total([
            Scaled::word(total.energy),
            Scaled::word(-total.old_energy),
            Scaled::word(total.temporal_loss),
            Scaled::word(total.interior_loss),
            Scaled::word(total.wall_loss),
            Scaled::word(total.divergence_work),
            Scaled::word(-total.external_work),
            Scaled::word(-total.residual_work),
            Scaled::word(-total.pressure_work),
        ]),
        "complete work defect",
    )?;
    for (a, v) in delta_momentum.into_iter().enumerate() {
        total.momentum_defect[a] = v.read()?;
    }
    Ok(ChannelTransportDiagnostics3 {
        stages: diagnostics,
        source_divergence,
        work: total,
    })
}
