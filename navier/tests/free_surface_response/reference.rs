//! Independent higher-degree reference: generated quadrature/Legendre recurrence,
//! mass-inverted ODE and forward Radau tableau. No native basis/solver calls.
use super::*;

#[path = "reference/pressure_enclosure.rs"]
pub(crate) mod pressure_enclosure;

pub struct Reference {
    n: usize,
    h: f64,
    rho: f64,
    mu: f64,
    integer_wave: [i32; 2],
    wave: [f64; 2],
    square: f64,
    restoring: f64,
    solver: ReferenceSolver,
    dt: f64,
    pub values: [Vec<f64>; 2],
    source: [Vec<f64>; 2],
    stages: [[Vec<f64>; 2]; 2],
    rates: [[Vec<f64>; 2]; 2],
    forcing: [[Vec<f64>; 2]; 2],
}

struct InvertedMass {
    inverse_p: Vec<Vec<f64>>,
    inverse_t: Vec<Vec<f64>>,
    generator: Vec<Vec<f64>>,
    factor: Vec<Vec<f64>>,
    pivots: Vec<usize>,
}

enum ReferenceSolver {
    Inverted(InvertedMass),
    Original(OriginalMass),
}

#[derive(Debug)]
pub struct CellHistory<'a> {
    pub source: &'a [Vec<f64>; 2],
    pub stages: &'a [[Vec<f64>; 2]; 2],
    pub rates: &'a [[Vec<f64>; 2]; 2],
    pub forcing: &'a [[Vec<f64>; 2]; 2],
    pub carry: &'a [Vec<f64>; 2],
}

#[derive(Debug)]
pub struct AssemblyView<'a> {
    pub mass: &'a [Vec<f64>],
    pub linear: &'a [Vec<f64>],
    pub stage_factor_diagonal: Vec<f64>,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct TransferDefects {
    pub source: [Defect; 3],
    pub carry_stage: [Defect; 3],
    pub carry_observation: [Defect; 3],
}

#[derive(Clone, Copy, Debug, Default)]
pub struct HistoryMaximum {
    pub absolute: f64,
    pub term_scale: f64,
    pub absolute_at: [usize; 4], // cell, stage, phase, row
    pub scaled: f64,
    pub scaled_at: [usize; 4],
}

impl HistoryMaximum {
    fn include(&mut self, cell: usize, defect: Defect) {
        if defect.absolute > self.absolute {
            self.absolute = defect.absolute;
            self.term_scale = defect.term_scale;
            self.absolute_at = [
                cell,
                defect.absolute_at[0],
                defect.absolute_at[1],
                defect.absolute_at[2],
            ];
        }
        if defect.scaled > self.scaled {
            self.scaled = defect.scaled;
            self.scaled_at = [
                cell,
                defect.scaled_at[0],
                defect.scaled_at[1],
                defect.scaled_at[2],
            ];
        }
    }
}

#[derive(Debug, Default)]
pub struct HistoryAudit {
    pub cells: usize,
    pub stage: [HistoryMaximum; 3],
    pub weak: [HistoryMaximum; 3],
    pub source: [HistoryMaximum; 3],
    pub carry_stage: [HistoryMaximum; 3],
    pub carry_observation: [HistoryMaximum; 3],
}

impl HistoryAudit {
    pub fn observe(&mut self, cell: usize, diagnostic: &Diagnostic, transfer: TransferDefects) {
        assert_eq!(cell, self.cells);
        for sector in 0..3 {
            self.stage[sector].include(cell, diagnostic.stage_consistency[sector]);
            self.weak[sector].include(cell, diagnostic.mass_form[sector]);
            self.source[sector].include(cell, transfer.source[sector]);
            self.carry_stage[sector].include(cell, transfer.carry_stage[sector]);
            self.carry_observation[sector].include(cell, transfer.carry_observation[sector]);
        }
        self.cells += 1;
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Field {
    pub height: f64,
    pub gradient: [f64; 2],
    pub velocity: [f64; 3],
    pub pressure: f64,
    pub shear: [f64; 2],
    pub normal: f64,
}

/// Absolute defect and the sum of absolute contributing terms at its worst
/// row, plus the largest term-scaled defect. Indices are [stage, phase, row].
/// A scaled defect is a consistency diagnostic, not a condition estimate.
#[derive(Clone, Copy, Debug, Default)]
pub struct Defect {
    pub absolute: f64,
    pub term_scale: f64,
    pub absolute_at: [usize; 3],
    pub scaled: f64,
    pub scaled_at: [usize; 3],
}

impl Defect {
    fn observe(&mut self, residual: f64, scale: f64, at: [usize; 3]) {
        assert!(residual.is_finite() && scale.is_finite() && scale >= 0.0);
        let absolute = residual.abs();
        let scaled = if scale == 0.0 {
            assert_eq!(absolute, 0.0);
            0.0
        } else {
            absolute / scale
        };
        if absolute > self.absolute {
            self.absolute = absolute;
            self.term_scale = scale;
            self.absolute_at = at;
        }
        if scaled > self.scaled {
            self.scaled = scaled;
            self.scaled_at = at;
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Diagnostic {
    pub viscous_pressure: f64,
    /// Signed inertial contribution; pressure is viscous + inertial.
    pub inertial_pressure: f64,
    pub normal_viscous: f64,
    pub restoration: f64,
    pub applied_normal: f64,
    pub top_load_defect: f64,
    pub highest_poloidal: [f64; 2],
    /// Sector order: poloidal, transverse, height; units m/s, m²/s, m.
    pub stage_consistency: [Defect; 3],
    /// Sector order: poloidal, transverse, kinematic; units Pa, Pa/m, m/s.
    pub mass_form: [Defect; 3],
}

pub const PRESSURE_MOMENTS: usize = 25;

/// All entries use E=(sqrt(2) cos, sqrt(2) sin), whose horizontal-mean phase
/// mass is one. The three independently integrated paths have units Pa.
#[derive(Clone, Copy, Debug, Default)]
pub struct PressureMoment {
    pub mixed: f64,
    pub original: f64,
    pub residual: f64,
    pub term_scale: f64,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct MixedMoments {
    pub values: [[PressureMoment; 2]; PRESSURE_MOMENTS],
}

#[derive(Clone, Copy, Debug)]
pub struct PressurePerturbation {
    pub phase: usize,
    pub degree: usize,
    pub amplitude: f64,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct MixedPoint {
    pub pressure: Phase,
    pub normal: Phase,
    pub shear: [Phase; 2],
    pub momentum: [Phase; 3],
    pub mixed_pressure: Phase,
    pub mixed_normal: Phase,
    pub mixed_momentum: [Phase; 3],
    pub restoration: Phase,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct OriginalPoint {
    pub pressure: Phase,
    pub normal: Phase,
    pub shear: [Phase; 2],
    pub momentum: [Phase; 3],
    pub restoration: Phase,
}

#[derive(Clone, Copy, Debug)]
pub struct PressureTerm {
    pub viscous: f64,
    pub inertial: f64,
}

#[derive(Clone, Copy, Debug, Default)]
struct PhaseJet {
    w: f64,
    wr: f64,
    wrr: f64,
    wrrr: f64,
    wrrrr: f64,
    wt: f64,
    wrt: f64,
    wrrt: f64,
    b: f64,
    br: f64,
    brr: f64,
    bt: f64,
}

/// ell_j is orthonormal in dr, psi_j=integral_0^r ell_j. Endpoint values are
/// exact so a zero top lift is not inferred from cancellation of Legendre terms.
fn pressure_test(j: usize, r: f64) -> (f64, f64) {
    assert!(j < PRESSURE_MOMENTS && (0.0..=1.0).contains(&r));
    let p = legendre(j + 1, 2.0 * r - 1.0);
    let scale = ((2 * j + 1) as f64).sqrt();
    let primitive = if j == 0 {
        r
    } else if r == 0.0 || r == 1.0 {
        0.0
    } else {
        (p[j + 1] - p[j - 1]) / (2.0 * scale)
    };
    (scale * p[j], primitive)
}

fn pressure_shift(perturbation: Option<PressurePerturbation>, phase: usize, r: f64) -> [f64; 2] {
    let Some(perturbation) = perturbation else {
        return [0.0; 2];
    };
    assert!(perturbation.phase < 2 && perturbation.degree < PRESSURE_MOMENTS);
    assert!(perturbation.amplitude.is_finite());
    if phase != perturbation.phase {
        return [0.0; 2];
    }
    let p = differentiated_legendre(perturbation.degree, 2.0 * r - 1.0)[perturbation.degree];
    let scale = perturbation.amplitude * ((2 * perturbation.degree + 1) as f64).sqrt();
    [scale * p[0], 2.0 * scale * p[1]]
}

impl Field {
    pub fn accumulate(&mut self, other: Self) {
        self.height += other.height;
        for j in 0..2 {
            self.gradient[j] += other.gradient[j];
            self.shear[j] += other.shear[j];
        }
        for j in 0..3 {
            self.velocity[j] += other.velocity[j];
        }
        self.pressure += other.pressure;
        self.normal += other.normal;
    }

    pub fn components(self) -> [f64; 10] {
        [
            self.height,
            self.gradient[0],
            self.gradient[1],
            self.velocity[0],
            self.velocity[1],
            self.velocity[2],
            self.pressure,
            self.shear[0],
            self.shear[1],
            self.normal,
        ]
    }
}

fn legendre(n: usize, x: f64) -> Vec<f64> {
    let mut p = vec![1.0; n + 1];
    if n > 0 {
        p[1] = x;
    }
    for j in 1..n {
        p[j + 1] = ((2 * j + 1) as f64 * x * p[j] - j as f64 * p[j - 1]) / (j + 1) as f64;
    }
    p
}
fn shape(i: usize, r: f64, transverse: bool) -> [f64; 3] {
    if transverse && i == 0 {
        return [r, 1.0, 0.0];
    }
    if !transverse && i == 0 {
        return [r * r, 2.0 * r, 2.0];
    }
    if !transverse && i == 1 {
        return [r * r * (r - 1.0), r * (3.0 * r - 2.0), 6.0 * r - 2.0];
    }
    let p = legendre(i + 2, 2.0 * r - 1.0);
    let first = (p[i + 1] - p[i - 1]) / (2 * (2 * i + 1)) as f64;
    if transverse {
        [first, p[i], 0.0]
    } else {
        let second = ((p[i + 2] - p[i]) / (2 * (2 * i + 3)) as f64
            - (p[i] - p[i - 2]) / (2 * (2 * i - 1)) as f64)
            / (2 * (2 * i + 1)) as f64;
        [second, first, p[i]]
    }
}

fn differentiated_legendre(n: usize, x: f64) -> Vec<[f64; 3]> {
    let mut p = vec![[1.0, 0.0, 0.0]; n + 1];
    if n > 0 {
        p[1] = [x, 1.0, 0.0];
    }
    for j in 1..n {
        let a = (2 * j + 1) as f64;
        let b = j as f64;
        let d = (j + 1) as f64;
        p[j + 1] = [
            (a * x * p[j][0] - b * p[j - 1][0]) / d,
            (a * (p[j][0] + x * p[j][1]) - b * p[j - 1][1]) / d,
            (a * (2.0 * p[j][1] + x * p[j][2]) - b * p[j - 1][2]) / d,
        ];
    }
    p
}

fn shape_jet(i: usize, r: f64, transverse: bool) -> [f64; 5] {
    let base = shape(i, r, transverse);
    if i == 0 {
        return [base[0], base[1], base[2], 0.0, 0.0];
    }
    if !transverse && i == 1 {
        return [base[0], base[1], base[2], 6.0, 0.0];
    }
    let p = differentiated_legendre(i, 2.0 * r - 1.0)[i];
    if transverse {
        [base[0], base[1], 2.0 * p[1], 4.0 * p[2], 0.0]
    } else {
        [base[0], base[1], base[2], 2.0 * p[1], 4.0 * p[2]]
    }
}

#[test]
fn differentiated_recurrence_has_independent_low_degree_and_endpoint_controls() {
    for r in [0.0_f64, 0.25, 0.5, 1.0] {
        let jet = shape_jet(2, r, false);
        close(jet[0], r * r * (1.0 - r).powi(2) / 2.0, 1e-14);
        close(jet[2], 1.0 - 6.0 * r + 6.0 * r * r, 1e-14);
        close(jet[3], 12.0 * r - 6.0, 1e-14);
        close(jet[4], 12.0, 1e-14);
        let transverse = shape_jet(1, r, true);
        close(transverse[0], r * r - r, 1e-14);
        close(transverse[1], 2.0 * r - 1.0, 1e-14);
        close(transverse[2], 2.0, 1e-14);
    }
    for degree in [2, 5, 11] {
        let endpoint = differentiated_legendre(degree, 1.0)[degree];
        close(endpoint[1], (degree * (degree + 1)) as f64 / 2.0, 1e-14);
        close(
            endpoint[2],
            ((degree - 1) * degree * (degree + 1) * (degree + 2)) as f64 / 8.0,
            1e-14,
        );
    }
}

#[test]
fn forward_rate_extension_interpolates_its_retained_stages() {
    let mut reference = Reference::new(parameters(), 0, 6, 0.125);
    let load = Traction {
        normal: [0.02, -0.01],
        shear: [[0.003, 0.004], [-0.002, 0.001]],
    };
    reference.advance(Traction::ZERO, load);
    for (s, theta) in [1.0 / 3.0, 1.0].into_iter().enumerate() {
        let field = reference.readout(theta, [0.0, 0.0], 1.0);
        close(
            field.height,
            2.0_f64.sqrt() * reference.stages[s][0][12],
            2e-13,
        );
        close(
            field.velocity[2],
            2.0_f64.sqrt() * reference.stages[s][0][0],
            2e-13,
        );
    }
}

#[test]
fn retained_cell_diagnostic_checks_units_rest_and_detects_rate_corruption() {
    let mut reference = Reference::new(parameters(), 0, 6, 0.125);
    reference.advance(Traction::ZERO, Traction::ZERO);
    let zero = reference.diagnostic(Traction::ZERO, Traction::ZERO, 1.0, [0.125, 0.0]);
    for defect in zero.stage_consistency.into_iter().chain(zero.mass_form) {
        assert_eq!(defect.absolute, 0.0);
        assert_eq!(defect.scaled, 0.0);
    }
    assert_eq!(zero.viscous_pressure + zero.inertial_pressure, 0.0);
    assert_eq!(zero.top_load_defect, 0.0);
    let start = Traction {
        normal: [0.02, -0.01],
        shear: [[0.003, 0.004], [-0.002, 0.001]],
    };
    let end = Traction {
        normal: [-0.01, 0.03],
        shear: [[0.002, -0.001], [0.004, -0.003]],
    };
    reference.advance(start, end);
    let diagnostic = reference.diagnostic(start, end, 1.0, [0.125, 0.0]);
    let field = reference.readout(1.0, [0.125, 0.0], 1.0);
    close(
        diagnostic.viscous_pressure + diagnostic.inertial_pressure,
        field.pressure,
        1e-14,
    );
    close(
        diagnostic.normal_viscous - field.pressure,
        field.normal,
        1e-14,
    );
    close(diagnostic.restoration, 1.098 * field.height, 1e-14);
    close(diagnostic.applied_normal, end.normal.iter().sum(), 1e-14);
    close(
        diagnostic.top_load_defect,
        field.normal + 1.098 * field.height - diagnostic.applied_normal,
        1e-14,
    );
    assert_eq!(diagnostic.highest_poloidal.len(), 2);
    for defect in diagnostic
        .stage_consistency
        .into_iter()
        .chain(diagnostic.mass_form)
    {
        assert!(defect.scaled < 1e-8, "{defect:?}");
    }
    // Deliberate retained-rate corruption must register in every sector. This
    // is a diagnostic control, not a change to the reference stepping method.
    for i in [0, reference.n, 2 * reference.n] {
        reference.rates[1][0][i] += 0.125;
    }
    let corrupt = reference.diagnostic(start, end, 1.0, [0.125, 0.0]);
    for defect in corrupt
        .stage_consistency
        .into_iter()
        .chain(corrupt.mass_form)
    {
        assert!(defect.absolute > 1e-6, "{defect:?}");
    }
}

#[cfg(test)]
fn calibrated(a: f64, b: f64, term_scale: f64) {
    let allowance = 1e-11 + 512.0 * f64::EPSILON * term_scale;
    assert!(
        (a - b).abs() <= allowance,
        "{a:.17e} vs {b:.17e}; scale={term_scale:.17e} allowance={allowance:.17e}"
    );
}

#[cfg(test)]
fn check_mixed_paths(coarse: MixedMoments, fine: MixedMoments) {
    for (a, b) in coarse
        .values
        .iter()
        .flatten()
        .zip(fine.values.iter().flatten())
    {
        calibrated(a.mixed - a.original, a.residual, a.term_scale);
        calibrated(b.mixed - b.original, b.residual, b.term_scale);
        let scale = a.term_scale + b.term_scale;
        calibrated(a.mixed, b.mixed, scale);
        calibrated(a.original, b.original, scale);
        calibrated(a.residual, b.residual, scale);
    }
}

#[test]
fn mixed_lift_has_explicit_phase_mass_and_exact_primitive_endpoints() {
    let mean_cos_square = 0.5_f64;
    close(2.0_f64.sqrt().powi(2) * mean_cos_square, 1.0, 1e-15);
    for j in 0..PRESSURE_MOMENTS {
        assert_eq!(pressure_test(j, 0.0).1, 0.0);
        assert_eq!(pressure_test(j, 1.0).1, if j == 0 { 1.0 } else { 0.0 });
    }
    for r in [0.0, 0.25, 0.5, 1.0] {
        close(pressure_test(0, r).0, 1.0, 1e-15);
        close(pressure_test(0, r).1, r, 1e-15);
        close(pressure_test(1, r).1, 3.0_f64.sqrt() * (r * r - r), 1e-15);
        close(
            pressure_test(2, r).1,
            5.0_f64.sqrt() * (2.0 * r.powi(3) - 3.0 * r * r + r),
            1e-15,
        );
    }
}

#[test]
fn mixed_rest_and_normal_load_do_not_self_validate_pressure() {
    let reference = Reference::new(parameters(), 0, 6, 1.0 / 65_536.0);
    let zero = reference.mixed_moments(1.0, Traction::ZERO, 40, None);
    for value in zero.values.into_iter().flatten() {
        assert_eq!(
            [
                value.mixed,
                value.original,
                value.residual,
                value.term_scale
            ],
            [0.0; 4]
        );
    }
    let zero_point = reference.mixed_point(1.0, 1.0, &zero, None);
    assert_eq!(zero_point.momentum, [[0.0; 2]; 3]);
    assert_eq!(zero_point.mixed_momentum, [[0.0; 2]; 3]);
    let load = Traction {
        normal: [0.03, -0.02],
        shear: [[0.0; 2]; 2],
    };
    let moments = reference.mixed_moments(1.0, load, 40, None);
    check_mixed_paths(reference.mixed_moments(1.0, load, 32, None), moments);
    for (j, values) in moments.values.iter().enumerate() {
        for (phase, value) in values.iter().enumerate() {
            let expected = if j == 0 { -load.normal[phase] } else { 0.0 };
            assert_eq!(value.mixed, expected);
            assert_eq!(value.residual, expected);
            assert_eq!(value.original, 0.0);
        }
    }
    let point = reference.mixed_point(1.0, 1.0, &moments, None);
    assert_eq!(point.pressure, [0.0; 2]);
    assert_eq!(point.momentum, [[0.0; 2]; 3]);
    assert_eq!(point.mixed_normal, load.normal); // Imposed, not accuracy evidence.
    assert_eq!(point.mixed_momentum[2], [0.0; 2]);
    assert!(
        point.mixed_momentum[..2]
            .iter()
            .flatten()
            .any(|value| value.abs() > 0.01)
    );
}

#[cfg(test)]
fn monomial_mixed_fixture() -> (Reference, Traction, f64, f64, f64) {
    let parameters = Parameters::new([1.7, 1.3, 0.23, 0.9, 0.17, 0.63]).unwrap();
    let mut reference = Reference::new(parameters, 0, 6, 0.125);
    let (a, at, height) = (0.07, -0.012, 0.015);
    reference.source[0][0] = a - reference.dt * at;
    reference.source[0][2 * reference.n] = height;
    for stage in &mut reference.rates {
        stage[0][0] = at;
    }
    let load = Traction {
        normal: [0.031, -0.011],
        shear: [[0.0; 2]; 2],
    };
    (reference, load, a, at, height)
}

#[test]
fn mixed_nonunit_monomial_has_hand_computed_pressure_and_work_moments() {
    let (reference, load, a, at, height) = monomial_mixed_fixture();
    let moments = reference.mixed_moments(1.0, load, 40, None);
    check_mixed_paths(reference.mixed_moments(1.0, load, 32, None), moments);
    let h = reference.h;
    let q = reference.square * h * h;
    assert_ne!(h, 1.0);
    assert_ne!(q, 1.0);
    let c = reference.mu * a / h + reference.rho * h * at / q;
    for (j, values) in moments.values.iter().enumerate() {
        let expected = match j {
            0 => -c,
            1 => -c / 3.0_f64.sqrt(),
            _ => 0.0,
        };
        calibrated(values[0].original, expected, values[0].term_scale);
    }
    let expected_m0 = reference.rho * h * at / 4.0
        + reference.mu * a / h * (3.0 + q / 4.0)
        + reference.restoring * height
        - load.normal[0];
    calibrated(
        moments.values[0][0].mixed,
        expected_m0,
        moments.values[0][0].term_scale,
    );
    for r in [0.0, 0.25, 0.5, 1.0] {
        let point = reference.mixed_point(1.0, r, &moments, None);
        calibrated(point.pressure[0], -2.0 * c * r, c.abs());
        calibrated(
            point.normal[0],
            4.0 * reference.mu * a * r / h + 2.0 * c * r,
            c.abs(),
        );
        calibrated(
            point.mixed_momentum[2][0] * h,
            0.0,
            moments.values.iter().map(|v| v[0].term_scale).sum(),
        );
        let terms = reference.pressure_terms(1.0, r);
        calibrated(
            terms[0]
                .iter()
                .map(|term| term.viscous + term.inertial)
                .sum(),
            point.pressure[0],
            c.abs(),
        );
    }
}

#[test]
fn mixed_pressure_perturbation_changes_original_momentum_and_not_the_mixed_work() {
    let (reference, load, _, _, _) = monomial_mixed_fixture();
    let perturbation = PressurePerturbation {
        phase: 1,
        degree: 3,
        amplitude: 0.041,
    };
    let original = reference.mixed_moments(1.0, load, 40, None);
    let shifted = reference.mixed_moments(1.0, load, 40, Some(perturbation));
    check_mixed_paths(
        reference.mixed_moments(1.0, load, 32, Some(perturbation)),
        shifted,
    );
    for j in 0..PRESSURE_MOMENTS {
        for phase in 0..2 {
            let a = original.values[j][phase];
            let b = shifted.values[j][phase];
            assert_eq!(a.mixed, b.mixed);
            let delta = if j == perturbation.degree && phase == perturbation.phase {
                perturbation.amplitude
            } else {
                0.0
            };
            calibrated(b.original - a.original, delta, a.term_scale + b.term_scale);
            calibrated(b.residual - a.residual, -delta, a.term_scale + b.term_scale);
        }
    }
    let a = reference.mixed_point(1.0, 1.0, &original, None);
    let b = reference.mixed_point(1.0, 1.0, &shifted, Some(perturbation));
    assert_eq!(a.mixed_pressure, b.mixed_pressure);
    assert_eq!(a.mixed_momentum, b.mixed_momentum);
    assert!(
        a.momentum
            .iter()
            .flatten()
            .zip(b.momentum.iter().flatten())
            .any(|(a, b)| (a - b).abs() > 0.01)
    );
    calibrated(
        b.normal[1] - a.normal[1],
        -perturbation.amplitude * 7.0_f64.sqrt(),
        1.0,
    );
}

#[test]
fn mixed_degree20_high_moments_and_top_bubble_inertia_are_zero() {
    let mut reference = Reference::new(parameters(), 0, 20, 1.0 / 65_536.0);
    let index = 19;
    let (coefficient, rate) = (0.002, -0.003);
    reference.source[0][index] = coefficient - reference.dt * rate;
    for stage in &mut reference.rates {
        stage[0][index] = rate;
    }
    let moments = reference.mixed_moments(1.0, Traction::ZERO, 40, None);
    check_mixed_paths(
        reference.mixed_moments(1.0, Traction::ZERO, 32, None),
        moments,
    );
    for j in [23, 24] {
        for moment in &moments.values[j] {
            calibrated(moment.mixed, 0.0, moment.term_scale);
        }
    }
    let terms = reference.pressure_terms(1.0, 1.0);
    let q = reference.square * reference.h.powi(2);
    calibrated(
        terms[0][index].viscous,
        reference.mu / (reference.h * q) * (index * (index + 1)) as f64 * coefficient,
        1.0,
    );
    assert_eq!(terms[0][index].inertial, 0.0);
}
fn quadrature(n: usize) -> Vec<(f64, f64)> {
    let mut out = Vec::new();
    for i in 0..n {
        let mut x = (std::f64::consts::PI * (i as f64 + 0.75) / (n as f64 + 0.5)).cos();
        for _ in 0..20 {
            let p = legendre(n, x);
            let d = n as f64 * (x * p[n] - p[n - 1]) / (x * x - 1.0);
            let change = p[n] / d;
            x -= change;
            if change.abs() < 2e-16 {
                break;
            }
        }
        let p = legendre(n, x);
        let d = n as f64 * (x * p[n] - p[n - 1]) / (x * x - 1.0);
        out.push(((x + 1.0) / 2.0, 1.0 / ((1.0 - x * x) * d * d)));
    }
    out
}
fn invert(a: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let n = a.len();
    let mut x = vec![vec![0.0; 2 * n]; n];
    for i in 0..n {
        x[i][..n].copy_from_slice(&a[i]);
        x[i][n + i] = 1.0;
    }
    for k in 0..n {
        let pivot = (k..n)
            .max_by(|&i, &j| x[i][k].abs().total_cmp(&x[j][k].abs()))
            .unwrap();
        x.swap(k, pivot);
        let d = x[k][k];
        assert!(d != 0.0);
        for value in &mut x[k] {
            *value /= d;
        }
        let pivot_row = x[k].clone();
        for (i, row) in x.iter_mut().enumerate() {
            if i != k {
                let d = row[k];
                for (coefficient, upper) in row.iter_mut().zip(&pivot_row) {
                    *coefficient -= d * upper;
                }
            }
        }
    }
    x.into_iter().map(|row| row[n..].to_vec()).collect()
}
fn factor(mut a: Vec<Vec<f64>>) -> (Vec<Vec<f64>>, Vec<usize>) {
    let n = a.len();
    let mut pivots = Vec::new();
    for k in 0..n {
        let pivot = (k..n)
            .max_by(|&i, &j| a[i][k].abs().total_cmp(&a[j][k].abs()))
            .unwrap();
        pivots.push(pivot);
        a.swap(k, pivot);
        for i in k + 1..n {
            a[i][k] /= a[k][k];
            for j in k + 1..n {
                a[i][j] -= a[i][k] * a[k][j];
            }
        }
    }
    (a, pivots)
}
fn solve(a: &[Vec<f64>], pivots: &[usize], mut b: Vec<f64>) -> Vec<f64> {
    for (k, &pivot) in pivots.iter().enumerate() {
        b.swap(k, pivot);
    }
    for i in 0..b.len() {
        for j in 0..i {
            b[i] -= a[i][j] * b[j];
        }
    }
    for i in (0..b.len()).rev() {
        for j in i + 1..b.len() {
            b[i] -= a[i][j] * b[j];
        }
        b[i] /= a[i][i];
    }
    b
}

const FORWARD_RADAU: [[f64; 2]; 2] = [[5.0 / 12.0, -1.0 / 12.0], [0.75, 0.25]];

struct RateCell {
    stages: [Vec<f64>; 2],
    rates: [Vec<f64>; 2],
}

/// Unscaled original-mass rate system. No inverse mass or generator enters
/// either its block matrix or right side. This helper also drives the scalar
/// unequal-force control below.
struct OriginalRateSystem {
    mass: Vec<Vec<f64>>,
    linear: Vec<Vec<f64>>,
    factor: Vec<Vec<f64>>,
    pivots: Vec<usize>,
    dt: f64,
}

impl OriginalRateSystem {
    fn new(mass: Vec<Vec<f64>>, linear: Vec<Vec<f64>>, dt: f64) -> Self {
        let size = mass.len();
        assert!(size > 0 && 2 * size <= 90 && dt.is_finite() && dt > 0.0);
        assert_eq!(linear.len(), size);
        assert!(
            mass.iter()
                .chain(&linear)
                .all(|row| row.len() == size && row.iter().all(|v| v.is_finite()))
        );
        let mut matrix = vec![vec![0.0; 2 * size]; 2 * size];
        for s in 0..2 {
            for t in 0..2 {
                for i in 0..size {
                    for j in 0..size {
                        matrix[s * size + i][t * size + j] =
                            (if s == t { mass[i][j] } else { 0.0 })
                                - dt * FORWARD_RADAU[s][t] * linear[i][j];
                    }
                }
            }
        }
        let (factor, pivots) = factor(matrix);
        assert!(factor.iter().flatten().all(|v| v.is_finite()));
        assert!((0..2 * size).all(|i| factor[i][i] != 0.0));
        Self {
            mass,
            linear,
            factor,
            pivots,
            dt,
        }
    }

    fn advance(&self, source: &[f64], forcing: [Vec<f64>; 2]) -> RateCell {
        let size = self.mass.len();
        assert_eq!(source.len(), size);
        assert!(forcing.iter().all(|force| force.len() == size));
        let mut rhs = vec![0.0; 2 * size];
        for s in 0..2 {
            for i in 0..size {
                rhs[s * size + i] = self.linear[i]
                    .iter()
                    .zip(source)
                    .map(|(l, y)| l * y)
                    .sum::<f64>()
                    + forcing[s][i];
            }
        }
        let solved = solve(&self.factor, &self.pivots, rhs);
        assert!(solved.iter().all(|v| v.is_finite()));
        let rates: [Vec<f64>; 2] =
            std::array::from_fn(|s| solved[s * size..(s + 1) * size].to_vec());
        let stages = std::array::from_fn(|s| {
            (0..size)
                .map(|i| {
                    source[i]
                        + self.dt
                            * (FORWARD_RADAU[s][0] * rates[0][i]
                                + FORWARD_RADAU[s][1] * rates[1][i])
                })
                .collect()
        });
        RateCell { stages, rates }
    }
}

struct OriginalMass {
    n: usize,
    h: f64,
    wave: [f64; 2],
    square: f64,
    system: OriginalRateSystem,
}

impl OriginalMass {
    fn new(parameters: Parameters, mode: usize, n: usize, dt: f64) -> Self {
        assert!((2..=22).contains(&n));
        let [h, rho, mu, g, gamma, k0] = parameters.values();
        let wave = WAVES[mode].map(|integer| k0 * f64::from(integer));
        let square = wave.iter().map(|k| k * k).sum::<f64>();
        let relative = square * h * h;
        let size = 2 * n + 1;
        let mut mass = vec![vec![0.0; size]; size];
        let mut linear = mass.clone();
        // Physical weak-form assembly independent of the inverse-mass builder.
        // M/L stay in their original mixed row units; no equilibration occurs.
        for (r, weight) in quadrature(40) {
            let vertical: Vec<_> = (0..n).map(|i| shape(i, r, false)).collect();
            let transverse: Vec<_> = (0..n).map(|i| shape(i, r, true)).collect();
            for (i, a) in vertical.iter().enumerate() {
                for (j, b) in vertical.iter().enumerate() {
                    mass[i][j] += rho * h * weight * (a[0] * b[0] + a[1] * b[1] / relative);
                    linear[i][j] -= mu / h
                        * weight
                        * (4.0 * a[1] * b[1]
                            + (a[2] + relative * a[0]) * (b[2] + relative * b[0]) / relative);
                    let t = transverse[i];
                    let u = transverse[j];
                    mass[n + i][n + j] += rho * h * square * weight * t[0] * u[0];
                    linear[n + i][n + j] -=
                        mu * square / h * weight * (t[1] * u[1] + relative * t[0] * u[0]);
                }
            }
        }
        mass[2 * n][2 * n] = 1.0; // eta_t=w_top, row units m/s.
        let (bulk, surface) = linear.split_at_mut(2 * n);
        for (i, row) in bulk[..n].iter_mut().enumerate() {
            let top = shape(i, 1.0, false)[0];
            row[2 * n] = -(rho * g + gamma * square) * top;
            surface[0][i] = top;
        }
        let system = OriginalRateSystem::new(mass, linear, dt);
        Self {
            n,
            h,
            wave,
            square,
            system,
        }
    }

    fn force(&self, load: Traction, phase: usize) -> Vec<f64> {
        let mut force = vec![0.0; 2 * self.n + 1];
        let longitudinal = (if phase == 0 { -1.0 } else { 1.0 })
            * (self.wave[0] * load.shear[0][1 - phase] + self.wave[1] * load.shear[1][1 - phase])
            / (self.square * self.h);
        let transverse = -self.wave[1] * load.shear[0][phase] + self.wave[0] * load.shear[1][phase];
        for i in 0..self.n {
            let top = shape(i, 1.0, false);
            force[i] = load.normal[phase] * top[0] + longitudinal * top[1];
            force[self.n + i] = transverse * shape(i, 1.0, true)[0];
        }
        force
    }
}

#[test]
fn original_mass_rate_block_has_hand_solved_nonzero_source_and_unequal_forces() {
    let system = OriginalRateSystem::new(vec![vec![2.0]], vec![vec![-3.0]], 0.2);
    let cell = system.advance(&[0.8], [vec![0.7], vec![-0.4]]);
    // [9/4,-1/20;9/20,43/20] k = [-17/10,-14/5].
    close(cell.rates[0][0], -253.0 / 324.0, 2e-14);
    close(cell.rates[1][0], -41.0 / 36.0, 2e-14);
    close(cell.stages[0][0], 916.0 / 1215.0, 2e-14);
    close(cell.stages[1][0], 169.0 / 270.0, 2e-14);
}

#[test]
fn original_mass_rest_and_history_are_exact() {
    let mut reference = Reference::new_original_mass(parameters(), 0, 4, 1.0 / 64.0);
    assert!(reference.original_assembly().is_some());
    assert!(reference.operator_finite());
    let mut previous = reference.values.clone();
    let mut audit = HistoryAudit::default();
    for cell in 0..3 {
        reference.advance(Traction::ZERO, Traction::ZERO);
        let diagnostic = reference.diagnostic(Traction::ZERO, Traction::ZERO, 1.0, [0.125, 0.0]);
        audit.observe(cell, &diagnostic, reference.transfer_defects(&previous));
        previous = reference.values.clone();
        let history = reference.cell_history();
        assert!(
            history
                .source
                .iter()
                .chain(history.carry)
                .flatten()
                .all(|v| *v == 0.0)
        );
        assert!(
            history
                .stages
                .iter()
                .chain(history.rates)
                .chain(history.forcing)
                .flatten()
                .flatten()
                .all(|v| *v == 0.0)
        );
        let point = reference.original_point(1.0, 1.0);
        assert_eq!(point.pressure, [0.0; 2]);
        assert_eq!(point.momentum, [[0.0; 2]; 3]);
    }
    assert_eq!(audit.cells, 3);
    assert!(
        audit
            .stage
            .iter()
            .chain(&audit.weak)
            .chain(&audit.source)
            .chain(&audit.carry_stage)
            .chain(&audit.carry_observation)
            .all(|d| d.absolute == 0.0 && d.scaled == 0.0)
    );
}

#[test]
fn original_mass_nonunit_weak_entries_and_forces_follow_physical_top_traces() {
    let parameters = Parameters::new([2.0, 1.4, 0.3, 0.9, 0.2, 0.5]).unwrap();
    let mass = OriginalMass::new(parameters, 2, 4, 1.0 / 64.0);
    // q²=1.25,Q=5; beta0=r² and chi0=r give these integrals by hand.
    close(
        mass.system.mass[0][0],
        1.4 * 2.0 * (1.0 / 5.0 + 4.0 / 15.0),
        2e-13,
    );
    close(mass.system.mass[4][4], 1.4 * 2.0 * 1.25 / 3.0, 2e-13);
    close(mass.system.linear[0][0], -1.27, 2e-13);
    close(mass.system.linear[4][4], -0.5, 2e-13);
    close(mass.system.linear[0][8], -1.51, 2e-13);
    assert_eq!(mass.system.linear[8][0], 1.0);
    assert_eq!(mass.system.mass[8][8], 1.0);
    let load = Traction {
        normal: [0.7, -0.2],
        shear: [[0.06, 0.03], [-0.02, 0.08]],
    };
    let forces = [mass.force(load, 0), mass.force(load, 1)];
    for (phase, expected) in [[0.624, -0.038, -0.07], [-0.192, 0.004, 0.01]]
        .into_iter()
        .enumerate()
    {
        for (index, value) in [0, 1, 4].into_iter().zip(expected) {
            close(forces[phase][index], value, 2e-14);
        }
        for index in [2, 3, 5, 6, 7, 8] {
            assert_eq!(forces[phase][index], 0.0);
        }
    }
    let mut direct = Reference::new_original_mass(parameters, 2, 4, 1.0 / 64.0);
    let mut inverted = Reference::new(parameters, 2, 4, 1.0 / 64.0);
    direct.advance(load, Traction::ZERO);
    inverted.advance(load, Traction::ZERO);
    let history = direct.cell_history();
    for (phase, force) in forces.iter().enumerate() {
        for (i, &value) in force.iter().enumerate() {
            close(history.forcing[0][phase][i], 2.0 * value / 3.0, 2e-13);
            assert_eq!(history.forcing[1][phase][i], 0.0);
        }
    }
    for r in [0.0, 0.25, 0.5, 1.0] {
        let a = direct.readout(1.0, [0.125, 0.0], r).components();
        let b = inverted.readout(1.0, [0.125, 0.0], r).components();
        for (a, b) in a.into_iter().zip(b) {
            close(a, b, 2e-12);
        }
        let point = direct.original_point(1.0, r);
        assert!(point.momentum.iter().flatten().all(|v| v.is_finite()));
    }
}

#[test]
fn original_mass_history_audit_retains_early_rate_and_transfer_corruption() {
    let load = Traction {
        normal: [0.02, -0.01],
        shear: [[0.003, 0.004], [-0.002, 0.001]],
    };
    for original_mass in [false, true] {
        let mut reference = if original_mass {
            Reference::new_original_mass(parameters(), 0, 4, 1.0 / 64.0)
        } else {
            Reference::new(parameters(), 0, 4, 1.0 / 64.0)
        };
        let mut previous = reference.values.clone();
        let mut audit = HistoryAudit::default();
        for cell in 0..5 {
            reference.advance(load, load);
            if cell == 1 {
                reference.rates[1][0][0] += 0.5;
                reference.source[0][1] += 0.125;
                reference.values[0][0] -= 0.25;
            }
            let diagnostic = reference.diagnostic(load, load, 1.0, [0.125, 0.0]);
            let transfer = reference.transfer_defects(&previous);
            audit.observe(cell, &diagnostic, transfer);
            previous = reference.values.clone();
            if cell == 4 {
                assert!(diagnostic.stage_consistency[0].absolute < 1e-10);
                assert!(transfer.source[0].absolute < 1e-10);
                assert!(transfer.carry_stage[0].absolute < 1e-10);
            }
        }
        for maximum in [
            audit.stage[0],
            audit.weak[0],
            audit.source[0],
            audit.carry_stage[0],
            audit.carry_observation[0],
        ] {
            assert!(maximum.absolute > 1e-4, "{maximum:?}");
            assert_eq!(maximum.absolute_at[0], 1);
        }
        assert_eq!(audit.cells, 5);
    }
}

impl Reference {
    pub fn new(parameters: Parameters, mode: usize, n: usize, dt: f64) -> Self {
        let [h, rho, mu, g, gamma, k0] = parameters.values();
        let wave = [
            k0 * f64::from(WAVES[mode][0]),
            k0 * f64::from(WAVES[mode][1]),
        ];
        let square = wave[0] * wave[0] + wave[1] * wave[1];
        let mut mp = vec![vec![0.0; n]; n];
        let mut ap = mp.clone();
        let mut mt = mp.clone();
        let mut at = mp.clone();
        for (r, w) in quadrature(40) {
            for i in 0..n {
                for j in 0..n {
                    let a = shape(i, r, false);
                    let b = shape(j, r, false);
                    let t = shape(i, r, true);
                    let u = shape(j, r, true);
                    mp[i][j] += w * rho * h * (a[0] * b[0] + a[1] * b[1] / (square * h * h));
                    ap[i][j] += w * mu / h
                        * (4.0 * a[1] * b[1]
                            + (a[2] + square * h * h * a[0]) * (b[2] + square * h * h * b[0])
                                / (square * h * h));
                    mt[i][j] += w * rho * h * square * t[0] * u[0];
                    at[i][j] += w * mu * square / h * (t[1] * u[1] + square * h * h * t[0] * u[0]);
                }
            }
        }
        let inverse_p = invert(&mp);
        let inverse_t = invert(&mt);
        let size = 2 * n + 1;
        let mut generator = vec![vec![0.0; size]; size];
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    generator[i][j] -= inverse_p[i][k] * ap[k][j];
                    generator[n + i][n + j] -= inverse_t[i][k] * at[k][j];
                }
            }
            generator[i][2 * n] = -inverse_p[i][0] * (rho * g + gamma * square);
        }
        generator[2 * n][0] = 1.0;
        let table = [[5.0 / 12.0, -1.0 / 12.0], [0.75, 0.25]];
        let mut matrix = vec![vec![0.0; 2 * size]; 2 * size];
        for s in 0..2 {
            for t in 0..2 {
                for i in 0..size {
                    for j in 0..size {
                        matrix[s * size + i][t * size + j] =
                            if s == t && i == j { 1.0 } else { 0.0 }
                                - dt * table[s][t] * generator[i][j];
                    }
                }
            }
        }
        let (factor, pivots) = factor(matrix);
        Self {
            n,
            h,
            rho,
            mu,
            integer_wave: WAVES[mode],
            wave,
            square,
            restoring: rho * g + gamma * square,
            solver: ReferenceSolver::Inverted(InvertedMass {
                inverse_p,
                inverse_t,
                generator,
                factor,
                pivots,
            }),
            dt,
            values: [vec![0.0; size], vec![0.0; size]],
            source: [vec![0.0; size], vec![0.0; size]],
            stages: std::array::from_fn(|_| std::array::from_fn(|_| vec![0.0; size])),
            rates: std::array::from_fn(|_| std::array::from_fn(|_| vec![0.0; size])),
            forcing: std::array::from_fn(|_| std::array::from_fn(|_| vec![0.0; size])),
        }
    }

    pub fn new_original_mass(parameters: Parameters, mode: usize, n: usize, dt: f64) -> Self {
        let original_mass = OriginalMass::new(parameters, mode, n, dt);
        let [h, rho, mu, g, gamma, _] = parameters.values();
        let wave = original_mass.wave;
        let square = original_mass.square;
        let size = 2 * n + 1;
        // No legacy constructor/factorization or inverse mass is used here.
        Self {
            n,
            h,
            rho,
            mu,
            integer_wave: WAVES[mode],
            wave,
            square,
            restoring: rho * g + gamma * square,
            solver: ReferenceSolver::Original(original_mass),
            dt,
            values: std::array::from_fn(|_| vec![0.0; size]),
            source: std::array::from_fn(|_| vec![0.0; size]),
            stages: std::array::from_fn(|_| std::array::from_fn(|_| vec![0.0; size])),
            rates: std::array::from_fn(|_| std::array::from_fn(|_| vec![0.0; size])),
            forcing: std::array::from_fn(|_| std::array::from_fn(|_| vec![0.0; size])),
        }
    }

    pub fn original_assembly(&self) -> Option<AssemblyView<'_>> {
        let ReferenceSolver::Original(mass) = &self.solver else {
            return None;
        };
        Some(AssemblyView {
            mass: &mass.system.mass,
            linear: &mass.system.linear,
            stage_factor_diagonal: (0..mass.system.factor.len())
                .map(|i| mass.system.factor[i][i])
                .collect(),
        })
    }

    pub fn operator_finite(&self) -> bool {
        match &self.solver {
            ReferenceSolver::Original(mass) => mass
                .system
                .mass
                .iter()
                .chain(&mass.system.linear)
                .chain(&mass.system.factor)
                .flatten()
                .all(|v| v.is_finite()),
            ReferenceSolver::Inverted(inverted) => inverted
                .generator
                .iter()
                .chain(&inverted.factor)
                .flatten()
                .all(|v| v.is_finite()),
        }
    }

    pub fn cell_history(&self) -> CellHistory<'_> {
        CellHistory {
            source: &self.source,
            stages: &self.stages,
            rates: &self.rates,
            forcing: &self.forcing,
            carry: &self.values,
        }
    }

    pub fn transfer_defects(&self, previous: &[Vec<f64>; 2]) -> TransferDefects {
        assert!(previous.iter().all(|v| v.len() == 2 * self.n + 1));
        let mut result = TransferDefects::default();
        for (phase, prior) in previous.iter().enumerate() {
            for (i, &expected) in prior.iter().enumerate() {
                let sector = if i < self.n {
                    0
                } else if i < 2 * self.n {
                    1
                } else {
                    2
                };
                let source = self.source[phase][i];
                let carry = self.values[phase][i];
                let stage = self.stages[1][phase][i];
                let reconstructed = self.coefficient(phase, i, 1.0);
                result.source[sector].observe(
                    source - expected,
                    source.abs() + expected.abs(),
                    [0, phase, i],
                );
                result.carry_stage[sector].observe(
                    carry - stage,
                    carry.abs() + stage.abs(),
                    [1, phase, i],
                );
                let scale = carry.abs()
                    + source.abs()
                    + self.dt
                        * (0.75 * self.rates[0][phase][i].abs()
                            + 0.25 * self.rates[1][phase][i].abs());
                result.carry_observation[sector].observe(
                    carry - reconstructed,
                    scale,
                    [1, phase, i],
                );
            }
        }
        result
    }

    fn advance_original_mass(&mut self, start: Traction, end: Traction) {
        let ReferenceSolver::Original(mass) = &self.solver else {
            unreachable!("original mass dispatch");
        };
        let mut first = Traction::ZERO;
        for p in 0..2 {
            first.normal[p] = (2.0 * start.normal[p] + end.normal[p]) / 3.0;
            for j in 0..2 {
                first.shear[j][p] = (2.0 * start.shear[j][p] + end.shear[j][p]) / 3.0;
            }
        }
        for phase in 0..2 {
            self.source[phase].copy_from_slice(&self.values[phase]);
            let forcing = [mass.force(first, phase), mass.force(end, phase)];
            for (s, force) in forcing.iter().enumerate() {
                self.forcing[s][phase].copy_from_slice(force);
            }
            let cell = mass.system.advance(&self.source[phase], forcing);
            for s in 0..2 {
                self.stages[s][phase].copy_from_slice(&cell.stages[s]);
                self.rates[s][phase].copy_from_slice(&cell.rates[s]);
            }
            self.values[phase].copy_from_slice(&cell.stages[1]);
        }
    }
    fn force(&self, load: Traction, phase: usize) -> Vec<f64> {
        let ReferenceSolver::Inverted(inverted) = &self.solver else {
            unreachable!("inverse mass forcing");
        };
        let n = self.n;
        let mut out = vec![0.0; 2 * n + 1];
        let l = (if phase == 0 { -1.0 } else { 1.0 })
            * (self.wave[0] * load.shear[0][1 - phase] + self.wave[1] * load.shear[1][1 - phase])
            / (self.square * self.h);
        let t = -self.wave[1] * load.shear[0][phase] + self.wave[0] * load.shear[1][phase];
        for i in 0..n {
            out[i] = inverted.inverse_p[i][0] * (load.normal[phase] + 2.0 * l)
                + inverted.inverse_p[i][1] * l;
            out[n + i] = inverted.inverse_t[i][0] * t;
        }
        out
    }
    pub fn advance(&mut self, start: Traction, end: Traction) {
        if matches!(&self.solver, ReferenceSolver::Original(_)) {
            self.advance_original_mass(start, end);
            return;
        }
        let ReferenceSolver::Inverted(inverted) = &self.solver else {
            unreachable!("inverse mass dispatch");
        };
        let table = [[5.0 / 12.0, -1.0 / 12.0], [0.75, 0.25]];
        let size = self.values[0].len();
        let mut first = Traction::ZERO;
        for p in 0..2 {
            first.normal[p] = (2.0 * start.normal[p] + end.normal[p]) / 3.0;
            for j in 0..2 {
                first.shear[j][p] = (2.0 * start.shear[j][p] + end.shear[j][p]) / 3.0;
            }
        }
        for p in 0..2 {
            self.source[p].copy_from_slice(&self.values[p]);
            let f = [self.force(first, p), self.force(end, p)];
            for (s, force) in f.iter().enumerate() {
                self.forcing[s][p].copy_from_slice(force);
            }
            let mut rhs = vec![0.0; 2 * size];
            for s in 0..2 {
                for i in 0..size {
                    rhs[s * size + i] = self.values[p][i]
                        + self.dt * (table[s][0] * f[0][i] + table[s][1] * f[1][i]);
                }
            }
            let solved = solve(&inverted.factor, &inverted.pivots, rhs);
            for s in 0..2 {
                self.stages[s][p].copy_from_slice(&solved[s * size..(s + 1) * size]);
                for (i, &force) in f[s][..size].iter().enumerate() {
                    self.rates[s][p][i] = force
                        + inverted.generator[i]
                            .iter()
                            .zip(&self.stages[s][p])
                            .map(|(a, y)| a * y)
                            .sum::<f64>();
                }
            }
            self.values[p].copy_from_slice(&solved[size..]);
        }
    }
    pub fn height(&self) -> Phase {
        [self.values[0][2 * self.n], self.values[1][2 * self.n]]
    }
    pub fn shear_velocity(&self) -> [Phase; 2] {
        let mut out = [[0.0; 2]; 2];
        for p in [0, 1] {
            let l = (if p == 0 { 1.0 } else { -1.0 })
                * (2.0 * self.values[1 - p][0] + self.values[1 - p][1])
                / (self.square * self.h);
            let t = self.values[p][self.n];
            out[0][p] = self.wave[0] * l - self.wave[1] * t;
            out[1][p] = self.wave[1] * l + self.wave[0] * t;
        }
        out
    }
    pub fn shear_stress(&self) -> [Phase; 2] {
        let mut out = [[0.0; 2]; 2];
        for p in [0, 1] {
            let mut curvature = 0.0;
            let mut td = 0.0;
            for i in 0..self.n {
                curvature += shape(i, 1.0, false)[2] * self.values[1 - p][i];
                td += shape(i, 1.0, true)[1] * self.values[p][self.n + i];
            }
            let l = (if p == 0 { 1.0 } else { -1.0 })
                * (curvature / (self.h * self.h) + self.square * self.values[1 - p][0])
                / self.square;
            out[0][p] = self.mu * (self.wave[0] * l - self.wave[1] * td / self.h);
            out[1][p] = self.mu * (self.wave[1] * l + self.wave[0] * td / self.h);
        }
        out
    }
    pub fn generator_finite(&self) -> bool {
        match &self.solver {
            ReferenceSolver::Inverted(inverted) => {
                inverted.generator.iter().flatten().all(|v| v.is_finite())
            }
            ReferenceSolver::Original(_) => false, // This formulation has no generator.
        }
    }

    fn coefficient(&self, phase: usize, index: usize, theta: f64) -> f64 {
        self.source[phase][index]
            + self.dt
                * ((1.5 * theta - 0.75 * theta * theta) * self.rates[0][phase][index]
                    + (0.75 * theta * theta - 0.5 * theta) * self.rates[1][phase][index])
    }

    fn rate_coefficient(&self, phase: usize, index: usize, theta: f64) -> f64 {
        1.5 * (1.0 - theta) * self.rates[0][phase][index]
            + (1.5 * theta - 0.5) * self.rates[1][phase][index]
    }

    fn phase_jet(&self, phase: usize, theta: f64, r: f64) -> PhaseJet {
        let mut jet = PhaseJet::default();
        for i in 0..self.n {
            let vertical = shape_jet(i, r, false);
            let transverse = shape_jet(i, r, true);
            let w = self.coefficient(phase, i, theta);
            let wt = self.rate_coefficient(phase, i, theta);
            let b = self.coefficient(phase, self.n + i, theta);
            jet.w += vertical[0] * w;
            jet.wr += vertical[1] * w;
            jet.wrr += vertical[2] * w;
            jet.wrrr += vertical[3] * w;
            jet.wrrrr += vertical[4] * w;
            jet.wt += vertical[0] * wt;
            jet.wrt += vertical[1] * wt;
            jet.wrrt += vertical[2] * wt;
            jet.b += transverse[0] * b;
            jet.br += transverse[1] * b;
            jet.brr += transverse[2] * b;
            jet.bt += transverse[0] * self.rate_coefficient(phase, self.n + i, theta);
        }
        jet
    }

    fn pressure_jet(
        &self,
        jet: PhaseJet,
        phase: usize,
        r: f64,
        perturbation: Option<PressurePerturbation>,
    ) -> [f64; 2] {
        let relative = self.square * self.h * self.h;
        let shift = pressure_shift(perturbation, phase, r);
        [
            self.mu / self.h * (jet.wrrr / relative - jet.wr)
                - self.rho * self.h / relative * jet.wrt
                + shift[0],
            self.mu / self.h.powi(2) * (jet.wrrrr / relative - jet.wrr)
                - self.rho / relative * jet.wrrt
                + shift[1] / self.h,
        ]
    }

    fn momentum(&self, jets: [PhaseJet; 2], pressure: Phase, pressure_dz: Phase) -> [Phase; 3] {
        let relative = self.square * self.h * self.h;
        let mut longitudinal = [0.0; 2];
        let mut transverse = [0.0; 2];
        let mut result = [[0.0; 2]; 3];
        for p in 0..2 {
            let jet = jets[p];
            longitudinal[p] = self.rho * self.h / relative * jet.wrt
                - self.mu / (self.h * relative) * (jet.wrrr - relative * jet.wr)
                + pressure[p];
            transverse[p] =
                self.rho * jet.bt - self.mu / self.h.powi(2) * (jet.brr - relative * jet.b);
            result[2][p] = self.rho * jet.wt
                - self.mu / self.h.powi(2) * (jet.wrr - relative * jet.w)
                + pressure_dz[p];
        }
        let turn = [longitudinal[1], -longitudinal[0]];
        for p in 0..2 {
            result[0][p] = self.wave[0] * turn[p] - self.wave[1] * transverse[p];
            result[1][p] = self.wave[1] * turn[p] + self.wave[0] * transverse[p];
        }
        result
    }

    /// Original pressure and all Cartesian momentum components, with no mixed
    /// reconstruction or top-balance pressure substitution.
    pub fn original_point(&self, theta: f64, r: f64) -> OriginalPoint {
        assert!((0.0..=1.0).contains(&theta) && (0.0..=1.0).contains(&r));
        let jets = std::array::from_fn(|p| self.phase_jet(p, theta, r));
        let pressures: [[f64; 2]; 2] =
            std::array::from_fn(|p| self.pressure_jet(jets[p], p, r, None));
        let pressure = pressures.map(|v| v[0]);
        let pressure_dz = pressures.map(|v| v[1]);
        let longitudinal =
            jets.map(|jet| (jet.wrr / self.h.powi(2) + self.square * jet.w) / self.square);
        let turn = [longitudinal[1], -longitudinal[0]];
        OriginalPoint {
            pressure,
            normal: std::array::from_fn(|p| 2.0 * self.mu / self.h * jets[p].wr - pressure[p]),
            shear: [
                std::array::from_fn(|p| {
                    self.mu * (self.wave[0] * turn[p] - self.wave[1] * jets[p].br / self.h)
                }),
                std::array::from_fn(|p| {
                    self.mu * (self.wave[1] * turn[p] + self.wave[0] * jets[p].br / self.h)
                }),
            ],
            momentum: self.momentum(jets, pressure, pressure_dz),
            restoration: std::array::from_fn(|p| {
                self.restoring * self.coefficient(p, 2 * self.n, theta)
            }),
        }
    }

    /// A^-1 horizontal pairings in the sqrt(2)-normalized real basis. With
    /// theta=ell_j E_p and Btheta=e3*h*psi_j E_p, M(Btheta)/h is a pressure
    /// moment in Pa. Original bulk force is zero. No path infers g from M-c.
    pub fn mixed_moments(
        &self,
        theta: f64,
        load: Traction,
        points: usize,
        perturbation: Option<PressurePerturbation>,
    ) -> MixedMoments {
        assert!((0.0..=1.0).contains(&theta) && (2..=22).contains(&self.n));
        assert!(points == 32 || points == 40);
        let relative = self.square * self.h * self.h;
        let mut result = MixedMoments::default();
        for (r, weight) in quadrature(points) {
            let tests: Vec<_> = (0..PRESSURE_MOMENTS).map(|j| pressure_test(j, r)).collect();
            let jets = std::array::from_fn::<_, 2, _>(|p| self.phase_jet(p, theta, r));
            let pressures =
                std::array::from_fn::<_, 2, _>(|p| self.pressure_jet(jets[p], p, r, perturbation));
            for (j, &(ell, psi)) in tests.iter().enumerate() {
                for (p, out) in result.values[j].iter_mut().enumerate() {
                    let jet = jets[p];
                    let [pressure, pressure_dz] = pressures[p];
                    let vertical_residual = self.rho * jet.wt
                        - self.mu / self.h.powi(2) * (jet.wrr - relative * jet.w)
                        + pressure_dz;
                    let m = [
                        self.rho * self.h * jet.wt * psi,
                        self.mu / self.h * (jet.wrr + relative * jet.w) * psi,
                        2.0 * self.mu / self.h * jet.wr * ell,
                    ];
                    let c = pressure * ell;
                    let g = self.h * vertical_residual * psi;
                    out.mixed += weight * m.iter().sum::<f64>();
                    out.original += weight * c;
                    out.residual += weight * g;
                    out.term_scale +=
                        weight * (m.map(f64::abs).iter().sum::<f64>() + c.abs() + g.abs());
                }
            }
        }
        for p in 0..2 {
            let jet = self.phase_jet(p, theta, 1.0);
            let top_pressure = self.pressure_jet(jet, p, 1.0, perturbation)[0];
            let restoration = self.restoring * self.coefficient(p, 2 * self.n, theta);
            let defect =
                2.0 * self.mu / self.h * jet.wr - top_pressure + restoration - load.normal[p];
            for (j, values) in result.values.iter_mut().enumerate() {
                let psi_top = pressure_test(j, 1.0).1;
                let m = (restoration - load.normal[p]) * psi_top;
                let g = defect * psi_top;
                let out = &mut values[p];
                out.mixed += m;
                out.residual += g;
                out.term_scale += m.abs() + g.abs();
                assert!(
                    [out.mixed, out.original, out.residual, out.term_scale]
                        .iter()
                        .all(|v| v.is_finite())
                );
            }
        }
        result
    }

    /// Reconstruct only the finite mixed polynomial from its complete moments.
    /// Its top normal balance and vertical momentum are imposed identities,
    /// not evidence of pressure accuracy. Both full Cartesian residuals remain.
    pub fn mixed_point(
        &self,
        theta: f64,
        r: f64,
        moments: &MixedMoments,
        perturbation: Option<PressurePerturbation>,
    ) -> MixedPoint {
        assert!((0.0..=1.0).contains(&theta) && (0.0..=1.0).contains(&r));
        let jets = std::array::from_fn(|p| self.phase_jet(p, theta, r));
        let pressures: [[f64; 2]; 2] =
            std::array::from_fn(|p| self.pressure_jet(jets[p], p, r, perturbation));
        let pressure = pressures.map(|jet| jet[0]);
        let pressure_dz = pressures.map(|jet| jet[1]);
        let p = differentiated_legendre(PRESSURE_MOMENTS - 1, 2.0 * r - 1.0);
        let mut mixed_pressure = [0.0; 2];
        let mut mixed_dz = [0.0; 2];
        for (j, polynomial) in p.iter().enumerate() {
            let scale = ((2 * j + 1) as f64).sqrt();
            for phase in 0..2 {
                mixed_pressure[phase] += moments.values[j][phase].mixed * scale * polynomial[0];
                mixed_dz[phase] +=
                    moments.values[j][phase].mixed * scale * 2.0 / self.h * polynomial[1];
            }
        }
        let normal_viscous = jets.map(|jet| 2.0 * self.mu / self.h * jet.wr);
        let longitudinal_strain =
            jets.map(|jet| (jet.wrr / self.h.powi(2) + self.square * jet.w) / self.square);
        let turn = [longitudinal_strain[1], -longitudinal_strain[0]];
        MixedPoint {
            pressure,
            normal: std::array::from_fn(|phase| normal_viscous[phase] - pressure[phase]),
            shear: [
                std::array::from_fn(|phase| {
                    self.mu * (self.wave[0] * turn[phase] - self.wave[1] * jets[phase].br / self.h)
                }),
                std::array::from_fn(|phase| {
                    self.mu * (self.wave[1] * turn[phase] + self.wave[0] * jets[phase].br / self.h)
                }),
            ],
            momentum: self.momentum(jets, pressure, pressure_dz),
            mixed_pressure,
            mixed_normal: std::array::from_fn(|phase| {
                normal_viscous[phase] - mixed_pressure[phase]
            }),
            mixed_momentum: self.momentum(jets, mixed_pressure, mixed_dz),
            restoration: std::array::from_fn(|phase| {
                self.restoring * self.coefficient(phase, 2 * self.n, theta)
            }),
        }
    }

    pub fn pressure_terms(&self, theta: f64, r: f64) -> [Vec<PressureTerm>; 2] {
        let relative = self.square * self.h * self.h;
        std::array::from_fn(|phase| {
            (0..self.n)
                .map(|i| {
                    let jet = shape_jet(i, r, false);
                    PressureTerm {
                        viscous: self.mu / self.h
                            * (jet[3] / relative - jet[1])
                            * self.coefficient(phase, i, theta),
                        inertial: -self.rho * self.h / relative
                            * jet[1]
                            * self.rate_coefficient(phase, i, theta),
                    }
                })
                .collect()
        })
    }

    /// Inspect only the retained cell. Direct weak-form quadrature bypasses
    /// the mass inverses and generator used by the forward stage solve.
    pub fn diagnostic(
        &self,
        start: Traction,
        end: Traction,
        theta: f64,
        turns: [f64; 2],
    ) -> Diagnostic {
        assert!((0.0..=1.0).contains(&theta));
        let n = self.n;
        let q = self.square * self.h * self.h;
        let table = [[5.0 / 12.0, -1.0 / 12.0], [0.75, 0.25]];
        let mut consistency = [Defect::default(); 3];
        let mut mass_form = [Defect::default(); 3];
        for (s, row) in table.iter().enumerate() {
            let c = if s == 0 { 1.0 / 3.0 } else { 1.0 };
            for p in 0..2 {
                for i in 0..2 * n + 1 {
                    let a = self.dt * row[0] * self.rates[0][p][i];
                    let b = self.dt * row[1] * self.rates[1][p][i];
                    let stage = self.stages[s][p][i];
                    let source = self.source[p][i];
                    let sector = if i < n {
                        0
                    } else if i < 2 * n {
                        1
                    } else {
                        2
                    };
                    consistency[sector].observe(
                        stage - source - a - b,
                        stage.abs() + source.abs() + a.abs() + b.abs(),
                        [s, p, i],
                    );
                }
                let mut residual_p = vec![0.0; n];
                let mut residual_t = vec![0.0; n];
                let mut scale_p = vec![0.0; n];
                let mut scale_t = vec![0.0; n];
                for (r, weight) in quadrature(40) {
                    let poloidal: Vec<_> = (0..n).map(|i| shape(i, r, false)).collect();
                    let transverse: Vec<_> = (0..n).map(|i| shape(i, r, true)).collect();
                    let mut w = [0.0; 3];
                    let mut wt = [0.0; 2];
                    let mut b = [0.0; 2];
                    let mut bt = 0.0;
                    for j in 0..n {
                        for d in 0..3 {
                            w[d] += poloidal[j][d] * self.stages[s][p][j];
                        }
                        for d in 0..2 {
                            wt[d] += poloidal[j][d] * self.rates[s][p][j];
                            b[d] += transverse[j][d] * self.stages[s][p][n + j];
                        }
                        bt += transverse[j][0] * self.rates[s][p][n + j];
                    }
                    for i in 0..n {
                        let a = poloidal[i];
                        let t = transverse[i];
                        let terms_p = [
                            weight * self.rho * self.h * wt[0] * a[0],
                            weight * self.rho * self.h * wt[1] * a[1] / q,
                            weight * self.mu / self.h * 4.0 * w[1] * a[1],
                            weight * self.mu / self.h * (w[2] + q * w[0]) * (a[2] + q * a[0]) / q,
                        ];
                        let terms_t = [
                            weight * self.rho * self.h * self.square * bt * t[0],
                            weight * self.mu * self.square / self.h * b[1] * t[1],
                            weight * self.mu * self.square / self.h * q * b[0] * t[0],
                        ];
                        residual_p[i] += terms_p.iter().sum::<f64>();
                        scale_p[i] += terms_p.map(f64::abs).iter().sum::<f64>();
                        residual_t[i] += terms_t.iter().sum::<f64>();
                        scale_t[i] += terms_t.map(f64::abs).iter().sum::<f64>();
                    }
                }
                let shear = |j: usize, phase: usize| {
                    (1.0 - c) * start.shear[j][phase] + c * end.shear[j][phase]
                };
                let normal = (1.0 - c) * start.normal[p] + c * end.normal[p];
                let longitudinal = (if p == 0 { -1.0 } else { 1.0 })
                    * (self.wave[0] * shear(0, 1 - p) + self.wave[1] * shear(1, 1 - p))
                    / (self.square * self.h);
                let transverse = -self.wave[1] * shear(0, p) + self.wave[0] * shear(1, p);
                for i in 0..n {
                    let top = shape(i, 1.0, false);
                    let restoration = self.restoring * self.stages[s][p][2 * n] * top[0];
                    let force_p = normal * top[0] + longitudinal * top[1];
                    let force_t = transverse * shape(i, 1.0, true)[0];
                    mass_form[0].observe(
                        residual_p[i] + restoration - force_p,
                        scale_p[i] + restoration.abs() + force_p.abs(),
                        [s, p, i],
                    );
                    mass_form[1].observe(
                        residual_t[i] - force_t,
                        scale_t[i] + force_t.abs(),
                        [s, p, n + i],
                    );
                }
                let height_rate = self.rates[s][p][2 * n];
                let top_w = self.stages[s][p][0];
                mass_form[2].observe(
                    height_rate - top_w,
                    height_rate.abs() + top_w.abs(),
                    [s, p, 2 * n],
                );
            }
        }
        let angle = 2.0
            * std::f64::consts::PI
            * (f64::from(self.integer_wave[0]) * turns[0]
                + f64::from(self.integer_wave[1]) * turns[1]);
        let phase = [2.0_f64.sqrt() * angle.cos(), 2.0_f64.sqrt() * angle.sin()];
        let cardinal = [1.5 * (1.0 - theta), 1.5 * theta - 0.5];
        let mut viscous_pressure = 0.0;
        let mut inertial_pressure = 0.0;
        let mut applied_normal = 0.0;
        for (p, &component) in phase.iter().enumerate() {
            let mut radial = 0.0;
            let mut third = 0.0;
            let mut radial_rate = 0.0;
            for i in 0..n {
                let jet = shape_jet(i, 1.0, false);
                radial += jet[1] * self.coefficient(p, i, theta);
                third += jet[3] * self.coefficient(p, i, theta);
                radial_rate += jet[1]
                    * (cardinal[0] * self.rates[0][p][i] + cardinal[1] * self.rates[1][p][i]);
            }
            viscous_pressure += component * self.mu / self.h * (third / q - radial);
            inertial_pressure -= component * self.rho * self.h / q * radial_rate;
            applied_normal += component * ((1.0 - theta) * start.normal[p] + theta * end.normal[p]);
        }
        let field = self.readout(theta, turns, 1.0);
        let restoration = self.restoring * field.height;
        Diagnostic {
            viscous_pressure,
            inertial_pressure,
            normal_viscous: field.normal + field.pressure,
            restoration,
            applied_normal,
            top_load_defect: field.normal + restoration - applied_normal,
            highest_poloidal: std::array::from_fn(|p| self.coefficient(p, n - 1, theta)),
            stage_consistency: consistency,
            mass_form,
        }
    }

    /// Direct physical endpoint integrals, in J/m² of normalized patch area.
    /// The generated quadrature and recurrence are independent of native energy.
    pub fn energy(&self, points: usize) -> [f64; 2] {
        assert!((self.n + 2..=64).contains(&points));
        let mut result = [0.0; 2];
        for p in 0..2 {
            result[1] += 0.5 * self.restoring * self.values[p][2 * self.n].powi(2);
            for (r, weight) in quadrature(points) {
                let mut w = 0.0;
                let mut wr = 0.0;
                let mut b = 0.0;
                for i in 0..self.n {
                    let poloidal = shape(i, r, false);
                    w += poloidal[0] * self.values[p][i];
                    wr += poloidal[1] * self.values[p][i];
                    b += shape(i, r, true)[0] * self.values[p][self.n + i];
                }
                result[0] += 0.5
                    * weight
                    * self.rho
                    * self.h
                    * (w * w + wr * wr / (self.square * self.h * self.h) + self.square * b * b);
            }
        }
        result
    }

    /// Boundary work of the actual reconstructed cell, in J/m². This integrates
    /// prescribed traction against independent top velocity traces. It neither
    /// completes an energy balance nor infers viscous dissipation from one.
    pub fn boundary_work(&self, start: Traction, end: Traction, points: usize) -> [f64; 3] {
        assert!((3..=8).contains(&points));
        let mut result = [0.0; 3];
        for (theta, weight) in quadrature(points) {
            for p in 0..2 {
                let other = 1 - p;
                let wr_other =
                    2.0 * self.coefficient(other, 0, theta) + self.coefficient(other, 1, theta);
                let longitudinal =
                    (if p == 0 { 1.0 } else { -1.0 }) * wr_other / (self.square * self.h);
                let transverse = self.coefficient(p, self.n, theta);
                let normal_load = (1.0 - theta) * start.normal[p] + theta * end.normal[p];
                result[0] += self.dt * weight * normal_load * self.coefficient(p, 0, theta);
                for j in 0..2 {
                    let shear = (1.0 - theta) * start.shear[j][p] + theta * end.shear[j][p];
                    let perpendicular = if j == 0 { -self.wave[1] } else { self.wave[0] };
                    result[1] += self.dt * weight * shear * self.wave[j] * longitudinal;
                    result[2] += self.dt * weight * shear * perpendicular * transverse;
                }
            }
        }
        result
    }

    /// Integrate the forward-tableau stage rates with collocation cardinal
    /// polynomials. This does not use native receipt interpolation or basis code.
    pub fn readout(&self, theta: f64, turns: [f64; 2], depth: f64) -> Field {
        let integrals = [
            1.5 * theta - 0.75 * theta * theta,
            0.75 * theta * theta - 0.5 * theta,
        ];
        let cardinal = [1.5 * (1.0 - theta), 1.5 * theta - 0.5];
        let coefficient = |phase: usize, index: usize| {
            self.source[phase][index]
                + self.dt
                    * (integrals[0] * self.rates[0][phase][index]
                        + integrals[1] * self.rates[1][phase][index])
        };
        let derivative = |phase: usize, index: usize| {
            cardinal[0] * self.rates[0][phase][index] + cardinal[1] * self.rates[1][phase][index]
        };
        let angle = 2.0
            * std::f64::consts::PI
            * (f64::from(self.integer_wave[0]) * turns[0]
                + f64::from(self.integer_wave[1]) * turns[1]);
        let phase = [2.0_f64.sqrt() * angle.cos(), 2.0_f64.sqrt() * angle.sin()];
        let mut w = [[0.0; 4]; 2];
        let mut wt_dr = [0.0; 2];
        let mut b = [[0.0; 2]; 2];
        let mut height = [0.0; 2];
        for p in 0..2 {
            height[p] = coefficient(p, 2 * self.n);
            for i in 0..self.n {
                let poloidal = shape_jet(i, depth, false);
                let transverse = shape_jet(i, depth, true);
                for d in 0..4 {
                    w[p][d] += poloidal[d] * coefficient(p, i);
                }
                wt_dr[p] += poloidal[1] * derivative(p, i);
                for d in 0..2 {
                    b[p][d] += transverse[d] * coefficient(p, self.n + i);
                }
            }
        }
        let value = |a: [f64; 2]| a[0] * phase[0] + a[1] * phase[1];
        let horizontal_derivative = |a: [f64; 2]| a[1] * phase[0] - a[0] * phase[1];
        let longitudinal = horizontal_derivative([w[0][1], w[1][1]]) / (self.square * self.h);
        let transverse = value([b[0][0], b[1][0]]);
        let longitudinal_strain = horizontal_derivative([
            w[0][2] / self.h.powi(2) + self.square * w[0][0],
            w[1][2] / self.h.powi(2) + self.square * w[1][0],
        ]) / self.square;
        let transverse_strain = value([b[0][1], b[1][1]]) / self.h;
        let mut pressure = [0.0; 2];
        for p in 0..2 {
            let acceleration = wt_dr[p] / (self.square * self.h);
            let laplacian =
                (w[p][3] / self.h.powi(3) - self.square * w[p][1] / self.h) / self.square;
            pressure[p] = self.mu * laplacian - self.rho * acceleration;
        }
        let pressure = value(pressure);
        Field {
            height: value(height),
            gradient: self.wave.map(|k| k * horizontal_derivative(height)),
            velocity: [
                self.wave[0] * longitudinal - self.wave[1] * transverse,
                self.wave[1] * longitudinal + self.wave[0] * transverse,
                value([w[0][0], w[1][0]]),
            ],
            pressure,
            shear: [
                self.mu * (self.wave[0] * longitudinal_strain - self.wave[1] * transverse_strain),
                self.mu * (self.wave[1] * longitudinal_strain + self.wave[0] * transverse_strain),
            ],
            normal: 2.0 * self.mu * value([w[0][1], w[1][1]]) / self.h - pressure,
        }
    }
}
