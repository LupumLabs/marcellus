use super::*;
use coordinates::Grid;
use resources::Harness;

#[derive(Debug)]
pub(super) struct Stage {
    pub residual: Vec<f64>,
    pub ordinary_residual: Vec<f64>,
    pub exact_momentum: exact::Maximum,
    pub derivative_discrepancy: f64,
    pub divergence: Vec<f64>,
    pub work: ChannelTransportStageWork3,
    pub inheritance: f64,
    pub reconstruction: f64,
}
#[derive(Debug)]
pub(super) struct Observation {
    pub stages: Vec<Stage>,
    pub work: ChannelTransportWork3,
    pub source_divergence: f64,
}
pub(super) fn derivative(
    method: ChannelMethod3,
    source: &[f64],
    u: &[&[f64]],
    i: usize,
    k: usize,
    dt: f64,
) -> f64 {
    if stages(method) == 1 {
        (u[0][k] - source[k]) / dt
    } else {
        ([[3.0, 1.0], [-9.0, 5.0]][i][0] * u[0][k]
            + [[3.0, 1.0], [-9.0, 5.0]][i][1] * u[1][k]
            + [-4.0, 4.0][i] * source[k])
            / (2.0 * dt)
    }
}
pub(super) fn discrepancy(ordinary: f64, exact_readout: f64) -> f64 {
    let difference = (ordinary - exact_readout).abs();
    // Infinity marks an unavailable finite comparison, including inf-inf.
    if difference.is_nan() {
        f64::INFINITY
    } else {
        difference
    }
}

pub(super) fn exact_numerator(
    method: ChannelMethod3,
    old: f64,
    u: &[&[f64]],
    i: usize,
    k: usize,
    w: &exact::Work,
) -> exact::D {
    if stages(method) == 1 {
        w.word(u[0][k]).sub(&w.word(old))
    } else {
        let [a, b, c] = [[3, 1, -4], [-9, 5, 4]][i];
        w.word(u[0][k])
            .integer(a)
            .add(&w.word(u[1][k]).integer(b))
            .add(&w.word(old).integer(c))
    }
}
pub(super) fn exact_h(
    numerator: &exact::D,
    spatial: &coordinates::ExactSpatial,
    force: f64,
    denominator: &exact::D,
    w: &exact::Work,
) -> exact::D {
    let spatial = spatial
        .convection
        .sub(&spatial.viscous)
        .add(&spatial.gradient)
        .sub(&w.word(force));
    numerator.add(&denominator.mul(&spatial))
}

pub(super) fn assess(
    g: Grid,
    method: ChannelMethod3,
    old: &[f64],
    pairs: &[(&[f64], &[f64])],
    forcing: &[&[f64]],
    dt: f64,
    h: &mut Harness,
) -> Observation {
    let s = stages(method);
    assert_eq!(pairs.len(), s);
    assert_eq!(forcing.len(), s);
    h.admit((8 + 11 * s) * g.m + (3 + 4 * s) * g.n);
    let source_divergence = maximum(&g.divergence(old, h));
    let endpoint = pairs[s - 1].0;
    let mut total = ChannelTransportWork3::default();
    let mut momentum = [0.0; 3];
    let u = pairs.iter().map(|v| v.0).collect::<Vec<_>>();
    g.each(|k, a, _| {
        h.rows(1);
        total.old_energy += 0.5 * g.volume * old[k] * old[k];
        total.energy += 0.5 * g.volume * endpoint[k] * endpoint[k];
        momentum[a] += g.volume * (endpoint[k] - old[k]);
        total.temporal_loss += if s == 1 {
            0.5 * g.volume * (u[0][k] - old[k]).powi(2)
        } else {
            g.volume / 8.0 * (3.0 * u[0][k] - u[1][k] - 2.0 * old[k]).powi(2)
        };
    });
    let mut observed = Vec::with_capacity(s);
    for i in 0..s {
        let (v, p) = pairs[i];
        let factor = dt * if s == 1 { 1.0 } else { [0.75, 0.25][i] };
        let div = g.divergence(v, h);
        let (c, dual, cut) = g.convection(v, h);
        let lap = g.viscous(v, h);
        let grad = g.gradient(p, h);
        let (interior, wall, wall_momentum, absolute_wall_momentum) = g.loss(v, h);
        let mut residual = h.zeros(g.m);
        let mut ordinary_residual = h.zeros(g.m);
        assert!(dt.is_finite() && dt > 0.0);
        let denominator = h.exact.word(dt).integer(if s == 1 { 1 } else { 2 });
        let mut exact_momentum = exact::Maximum::new(denominator.copy());
        let mut derivative_discrepancy = 0.0_f64;
        let mut work = ChannelTransportStageWork3::default();
        work.flow.interior_dissipation = interior;
        work.flow.wall_dissipation = wall;
        work.flow.wall_momentum = wall_momentum;
        work.absolute_wall_momentum = absolute_wall_momentum;
        work.cut_reaction = cut;
        work.absolute_cut_reaction = cut.map(|v| v.map(f64::abs));
        let (mut inheritance, mut reconstruction) = (0.0_f64, 0.0_f64);
        g.each(|k, a, q| {
            h.rows(1);
            let kdot = derivative(method, old, &u, i, k, dt);
            ordinary_residual[k] = kdot + c[k] - lap[k] + grad[k] - forcing[i][k];
            h.rows(1);
            let numerator = exact_numerator(method, old[k], &u, i, k, &h.exact);
            let spatial = g.exact_spatial(v, p, a, q, &h.exact);
            let scaled = exact_h(&numerator, &spatial, forcing[i][k], &denominator, &h.exact);
            residual[k] = scaled.quotient(&denominator);
            derivative_discrepancy =
                derivative_discrepancy.max(discrepancy(kdot, numerator.quotient(&denominator)));
            exact_momentum.update(scaled, k);
            inheritance = inheritance.max((dual[k] - g.inherited(&div, a, q)).abs());
            let reconstruct = if s == 1 {
                old[k] + dt * kdot
            } else {
                let k1 = derivative(method, old, &u, 0, k, dt);
                let k2 = derivative(method, old, &u, 1, k, dt);
                old[k]
                    + dt * if i == 0 {
                        (5.0 * k1 - k2) / 12.0
                    } else {
                        (3.0 * k1 + k2) / 4.0
                    }
            };
            reconstruction = reconstruction.max((v[k] - reconstruct).abs());
            let qwork = factor * g.volume * 0.5 * dual[k] * v[k] * v[k];
            work.divergence_work += qwork;
            work.absolute_divergence_work += qwork.abs();
            work.convection_work += factor * g.volume * v[k] * c[k];
            let wf = factor * g.volume * v[k] * forcing[i][k];
            let wr = factor * g.volume * v[k] * residual[k];
            work.flow.external_work += wf;
            work.flow.absolute_external_work += wf.abs();
            work.flow.residual_work += wr;
            work.flow.absolute_residual_work += wr.abs();
            work.flow.external_momentum[a] += g.volume * forcing[i][k];
            work.flow.residual_momentum[a] += g.volume * residual[k];
            work.flow.pressure_momentum[a] -= g.volume * grad[k];
            work.cut_balance[a] += g.volume * c[k];
        });
        for k in 0..g.n {
            h.rows(1);
            let wp = factor * g.volume * p[k] * div[k];
            work.flow.pressure_work += wp;
            work.flow.absolute_pressure_work += wp.abs();
        }
        work.convection_pairing_defect = work.convection_work - work.divergence_work;
        for (a, momentum) in momentum.iter_mut().enumerate() {
            work.cut_balance[a] += cut[0][a] + cut[1][a];
            *momentum -= factor
                * (work.flow.external_momentum[a]
                    + work.flow.residual_momentum[a]
                    + work.flow.pressure_momentum[a]
                    + wall_momentum[0][a]
                    + wall_momentum[1][a]
                    + cut[0][a]
                    + cut[1][a]);
            for (side, cut) in cut.iter().enumerate() {
                total.cut_impulse[side][a] += factor * cut[a];
                total.absolute_cut_impulse[side][a] += factor * cut[a].abs();
            }
        }
        total.interior_loss += factor * interior;
        total.wall_loss += factor * wall;
        total.divergence_work += work.divergence_work;
        total.absolute_divergence_work += work.absolute_divergence_work;
        total.convection_work += work.convection_work;
        total.external_work += work.flow.external_work;
        total.absolute_external_work += work.flow.absolute_external_work;
        total.residual_work += work.flow.residual_work;
        total.absolute_residual_work += work.flow.absolute_residual_work;
        total.pressure_work += work.flow.pressure_work;
        total.absolute_pressure_work += work.flow.absolute_pressure_work;
        observed.push(Stage {
            residual,
            ordinary_residual,
            exact_momentum,
            derivative_discrepancy,
            divergence: div,
            work,
            inheritance,
            reconstruction,
        });
    }
    total.convection_pairing_defect = total.convection_work - total.divergence_work;
    total.momentum_defect = momentum;
    total.defect = total.energy - total.old_energy
        + total.temporal_loss
        + total.interior_loss
        + total.wall_loss
        + total.divergence_work
        - total.external_work
        - total.residual_work
        - total.pressure_work;
    Observation {
        stages: observed,
        work: total,
        source_divergence,
    }
}

pub(super) fn compare(o: &Observation, d: &ChannelTransportDiagnostics3, tolerance: f64) {
    close(d.source_divergence, o.source_divergence, tolerance);
    assert_eq!(o.stages.len(), d.stages().len());
    for (a, b) in o.stages.iter().zip(d.stages()) {
        for (&a, &b) in a.residual.iter().zip(b.momentum_residual()) {
            close(b, a, tolerance);
        }
        for (&a, &b) in a.divergence.iter().zip(b.divergence()) {
            close(b, a, tolerance);
        }
        close(b.divergence_inheritance, a.inheritance, tolerance);
        close(b.flow().reconstruction, a.reconstruction, tolerance);
        let (x, y) = (&a.work, &b.work);
        let (f, g) = (&x.flow, &y.flow);
        for (a, b) in [
            (x.divergence_work, y.divergence_work),
            (x.absolute_divergence_work, y.absolute_divergence_work),
            (x.convection_work, y.convection_work),
            (x.convection_pairing_defect, y.convection_pairing_defect),
            (f.interior_dissipation, g.interior_dissipation),
            (f.wall_dissipation, g.wall_dissipation),
            (f.external_work, g.external_work),
            (f.absolute_external_work, g.absolute_external_work),
            (f.residual_work, g.residual_work),
            (f.absolute_residual_work, g.absolute_residual_work),
            (f.pressure_work, g.pressure_work),
            (f.absolute_pressure_work, g.absolute_pressure_work),
        ] {
            close(b, a, tolerance);
        }
        for axis in 0..3 {
            for (a, b) in [
                (f.external_momentum[axis], g.external_momentum[axis]),
                (f.residual_momentum[axis], g.residual_momentum[axis]),
                (f.pressure_momentum[axis], g.pressure_momentum[axis]),
                (x.cut_balance[axis], y.cut_balance[axis]),
            ] {
                close(b, a, tolerance);
            }
            for side in 0..2 {
                for (a, b) in [
                    (f.wall_momentum[side][axis], g.wall_momentum[side][axis]),
                    (x.cut_reaction[side][axis], y.cut_reaction[side][axis]),
                    (
                        x.absolute_cut_reaction[side][axis],
                        y.absolute_cut_reaction[side][axis],
                    ),
                    (
                        x.absolute_wall_momentum[side][axis],
                        y.absolute_wall_momentum[side][axis],
                    ),
                ] {
                    close(b, a, tolerance);
                }
            }
        }
    }
    compare_work(&o.work, &d.work, tolerance);
}
pub(super) fn compare_work(x: &ChannelTransportWork3, y: &ChannelTransportWork3, t: f64) {
    for (a, b) in [
        (x.old_energy, y.old_energy),
        (x.energy, y.energy),
        (x.temporal_loss, y.temporal_loss),
        (x.interior_loss, y.interior_loss),
        (x.wall_loss, y.wall_loss),
        (x.divergence_work, y.divergence_work),
        (x.absolute_divergence_work, y.absolute_divergence_work),
        (x.convection_work, y.convection_work),
        (x.convection_pairing_defect, y.convection_pairing_defect),
        (x.external_work, y.external_work),
        (x.absolute_external_work, y.absolute_external_work),
        (x.residual_work, y.residual_work),
        (x.absolute_residual_work, y.absolute_residual_work),
        (x.pressure_work, y.pressure_work),
        (x.absolute_pressure_work, y.absolute_pressure_work),
        (x.defect, y.defect),
    ] {
        close(b, a, t);
    }
    for a in 0..3 {
        close(y.momentum_defect[a], x.momentum_defect[a], t);
        for side in 0..2 {
            close(y.cut_impulse[side][a], x.cut_impulse[side][a], t);
            close(
                y.absolute_cut_impulse[side][a],
                x.absolute_cut_impulse[side][a],
                t,
            );
        }
    }
}
