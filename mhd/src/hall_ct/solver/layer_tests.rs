//! Check the line certificate against the native three-dimensional Hall action.

use super::jacobian::Jacobian;
use crate::{
    certs::hall::layer::{Layer, Parameters, produce},
    hall_ct::{HallCtBudget, HallCtGridLimits, HallCtModel, HallCtSpec, arith::ScaledPairErr},
};
use std::array;

const F: f64 = 0.125;
const K: f64 = 0.5;
const P: Parameters = Parameters {
    numerator: 3,
    denominator: 65_536,
    guide: -65_536,
    aspect: 2,
};

fn exact_line() -> [Layer; 5] {
    // Manufactured midpoint. The signed guide factor numerator * guide / q is -3.
    [
        (-3, -10, 6, 2, 0),
        (0, 13, 2, -2, 2),
        (1, 6, -2, 0, 1),
        (-1, 25, 1, 1, -2),
        (2, -34, -7, -1, -1),
    ]
    .map(|(material, initial_y, initial_z, trial_y, trial_z)| Layer {
        material,
        initial_y,
        initial_z,
        trial_y,
        trial_z,
    })
}

fn spec(line: &[Layer]) -> HallCtSpec {
    let extents = [line.len(), 3, 4];
    HallCtSpec {
        extents,
        spacing: [0.5, 0.25, 2.0],
        hall_coefficient: (0..extents.iter().product())
            .map(|s| K * f64::from(line[s % line.len()].material))
            .collect(),
        resistivity: 0.0,
    }
}

fn build(spec: HallCtSpec) -> HallCtModel {
    let max_sites = spec.hall_coefficient.len();
    HallCtModel::new(spec, HallCtGridLimits { max_sites }).unwrap()
}

// J(guide) u is the linear guide action. For the quadratic Hall term,
// J(guide + u/2) u gives the full midpoint action even without layer symmetry.
fn residual_norm(model: &HallCtModel, line: &[Layer], fraction: f64) -> f64 {
    let sites = model.site_count();
    let [dx, dy, dz] = model.spacing();
    let area = [dy * dz, dz * dx, dx * dy];
    let dt = 8.0 * dx * dx * f64::from(P.numerator) / (K * F * f64::from(P.denominator));
    let guide = [f64::from(P.guide), -131_072.0, 32_768.0];
    let mut mid = Vec::with_capacity(sites);
    let mut trial = Vec::with_capacity(sites);
    for row in line.iter().cycle().take(sites) {
        let u = [0.0, f64::from(row.trial_y), f64::from(row.trial_z)];
        trial.push(array::from_fn(|a| F * area[a] * u[a]));
        mid.push(array::from_fn(|a| {
            ScaledPairErr::from_f64(F * area[a] * (guide[a] + fraction * u[a]))
        }));
    }
    let mut budget = HallCtBudget::new(u64::MAX);
    let mut jac = Jacobian::new(sites).unwrap();
    jac.linearize(model, &mid, dt, &mut budget).unwrap();
    let mut out = vec![[0.0; 3]; sites];
    jac.apply(model, &trial, &mut out, &mut budget).unwrap();
    let mut sum = 0.0;
    for (flux, row) in out.iter().zip(line.iter().cycle()) {
        let initial = [0.0, f64::from(row.initial_y), f64::from(row.initial_z)];
        for a in 0..3 {
            sum += (flux[a] / area[a] - F * initial[a]).powi(2);
        }
    }
    sum.sqrt()
}

#[test]
fn signed_layers_match_the_oblique_guide_and_full_native_midpoint() {
    let mut line = exact_line();
    let model = build(spec(&line));
    assert_eq!(produce(P, &line).unwrap().radius, 0);
    for fraction in [0.0, 0.5] {
        assert!(residual_norm(&model, &line, fraction) < 1e-12);
    }

    // Perturb both sides of the periodic seam. The exact midpoint above
    // still solves the same problem, so the endpoint error is known.
    line[0].trial_y += 1;
    line[4].trial_z -= 2;
    let bounds = produce(P, &line).unwrap();
    let [_, ny, nz] = model.extents();
    let scale = F * ((ny * nz) as f64).sqrt();
    let q = f64::from(P.denominator);
    let expected = scale * (bounds.residual_sq as f64).sqrt() / q;
    assert!(expected > 0.0);
    for fraction in [0.0, 0.5] {
        let native = residual_norm(&model, &line, fraction);
        assert!(
            (native - expected).abs() <= 1e-12 * expected,
            "{native} vs {expected}"
        );
    }
    let error = 2.0 * scale * 5.0_f64.sqrt();
    assert!(error <= 2.0 * scale * bounds.radius as f64 / q);
}

#[test]
fn sampling_one_line_misses_a_tangential_material_jump() {
    let line = exact_line();
    let mut altered = spec(&line);
    // Preserve the sampled line and reverse the sign in just one adjacent strip.
    for k in &mut altered.hall_coefficient[line.len()..2 * line.len()] {
        *k = -*k;
    }
    assert_eq!(produce(P, &line).unwrap().radius, 0);
    let defect = residual_norm(&build(altered), &line, 0.5);
    assert!(defect > 1.0, "unseen transverse defect {defect}");
}

#[test]
fn omitting_the_normal_guide_falsely_predicts_a_stationary_field() {
    let mut line = exact_line();
    for row in &mut line {
        row.trial_y = row.initial_y;
        row.trial_z = row.initial_z;
    }
    let omitted = Parameters { guide: 0, ..P };
    assert_eq!(produce(omitted, &line).unwrap().radius, 0);
    let defect = residual_norm(&build(spec(&line)), &line, 0.5);
    assert!(defect > 100.0, "unseen guide defect {defect}");
}

#[test]
fn hall_checkerboard_is_not_stationary_with_resistivity() {
    let line = [1, -1, 1, -1].map(|y| Layer {
        material: 1,
        initial_y: y,
        trial_y: y,
        initial_z: 0,
        trial_z: 0,
    });
    assert_eq!(produce(P, &line).unwrap().radius, 0);
    let mut grid = spec(&line);
    assert_eq!(residual_norm(&build(grid.clone()), &line, 0.5), 0.0);
    grid.resistivity = 1.0;
    let model = build(grid);
    // The centered Hall current vanishes, but the positive Laplacian
    // eigenvalue is 4/dx² on this mode.
    let dx = model.spacing()[0];
    let half_step = 4.0 * dx * dx * f64::from(P.numerator) / (K * F * f64::from(P.denominator));
    let expected = 4.0 * half_step * F * (model.site_count() as f64).sqrt() / (dx * dx);
    assert!((residual_norm(&model, &line, 0.5) - expected).abs() <= 1e-14 * expected);
}

#[test]
fn curl_margin_does_not_control_a_divergent_displacement() {
    // On the unit 4 × 1 × 1 grid flux equals density. The weighted current
    // is constant, so every curl has margin one. The varying normal
    // component below makes the displacement inadmissible as a root difference.
    let line = [(1, -1), (1, 1), (-1, 1), (-1, -1)].map(|(material, y)| Layer {
        material,
        initial_y: y,
        trial_y: y,
        initial_z: 0,
        trial_z: 0,
    });
    let p = Parameters {
        numerator: 1,
        denominator: 1,
        guide: 0,
        aspect: 1,
    };
    let bounds = produce(p, &line).unwrap();
    assert_eq!((bounds.radius, bounds.margin), (0, 2));
    let model = build(HallCtSpec {
        extents: [4, 1, 1],
        spacing: [1.0; 3],
        hall_coefficient: line.iter().map(|r| f64::from(r.material)).collect(),
        resistivity: 0.0,
    });
    let mid = line.map(|r| [0.0, f64::from(r.trial_y), 0.0].map(ScaledPairErr::from_f64));
    let direction = [[0., 0., -1.], [2., 0., 1.], [0., 0., 1.], [-2., 0., -1.]];
    let mut budget = HallCtBudget::new(u64::MAX);
    let mut jac = Jacobian::new(4).unwrap();
    jac.linearize(&model, &mid, 8.0, &mut budget).unwrap();
    let mut out = [[0.0; 3]; 4];
    jac.apply(&model, &direction, &mut out, &mut budget)
        .unwrap();
    let work: f64 = direction
        .into_iter()
        .flatten()
        .zip(out.into_iter().flatten())
        .map(|(v, jv)| v * jv)
        .sum();
    assert_eq!(work, -4.0);
}
