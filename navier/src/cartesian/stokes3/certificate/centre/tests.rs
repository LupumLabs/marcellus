use super::super::bernstein::{
    BERNSTEIN_SCHEMA, BernsteinBounds, BernsteinReference, BernsteinReferenceData, ControlScale,
    PhysicalSupport,
};
use super::super::energy::CentreRow;
use super::super::tests::{big, other_problem, problem, r};
use super::*;
use crate::cartesian::RationalTurn3;
use num_rational::BigRational;
use std::num::NonZeroU64;

fn float(value: &CertificateRational) -> f64 {
    let x = big(value);
    let scale = BigRational::from_integer(10_i64.pow(15).into());
    let scaled = (x * scale).round().to_integer();
    scaled.to_string().parse::<f64>().unwrap() * 1e-15
}

fn sigma() -> CertificateRational {
    r(1, 50)
}

fn datum_centre() -> SteadyCentre {
    let problem = problem();
    SteadyCentre::new(&problem, EnergyCentre::datum(&problem).unwrap(), &sigma()).unwrap()
}

/// The datum's rows `(l, v, q)` in binary64.
fn datum_rows() -> Vec<([i64; 3], [f64; 3], f64)> {
    let problem = problem();
    problem
        .modes()
        .iter()
        .map(|mode| {
            let sine = mode.sine();
            let l = sine.frequency().map(i64::from);
            let v = sine
                .velocity()
                .map(|v| v.numerator() as f64 / v.denominator() as f64);
            let k = [l[0] as f64 / 2.0, l[1] as f64 / 3.0, l[2] as f64 / 5.0];
            let q = std::f64::consts::TAU * k.iter().map(|x| x * x).sum::<f64>().sqrt();
            (l, v, q)
        })
        .collect()
}

fn speed(v: [f64; 3]) -> f64 {
    v.iter().map(|x| x * x).sum::<f64>().sqrt()
}

/// `||Pi B(U, U)||_2 = 0.746132490633` (binary64), since `nu A U = g`; the
/// datum lives at `q <= 7` (`max q = 6.742`), so `r_U` lives at `q <= 14`.
#[test]
fn the_datum_residual_is_its_convection() {
    let centre = datum_centre();
    let residual = float(centre.residual_upper());
    println!("||Pi B(U, U)||_2 upper {residual:.12}");
    assert!((residual - 0.746_132_490_633).abs() < 1e-11);
    assert_eq!(centre.support_radius(), 7);
    assert_eq!(centre.residual_support(), 14);
    assert_eq!(centre.residual_tail(100), Some(CertificateRational::zero()));
    assert_eq!(centre.residual_tail(14), Some(CertificateRational::zero()));
    assert_eq!(centre.residual_tail(13), None);
    // Six signed inputs, 36 ordered pairs, none parallel and none at the mean
    // but the 6 conjugate pairs; half land on positive outputs.
    assert_eq!(centre.pairs(), 12);
    assert!(float(centre.distance_upper()) < 1e-30);
    let mass: f64 = datum_rows()
        .iter()
        .map(|(_, v, q)| speed(*v) * (q / 50.0).exp())
        .sum();
    let upper = float(centre.mass_upper());
    assert!(upper >= mass && upper - mass < 1e-12, "{upper} {mass}");
    assert_eq!(
        centre.h0_upper(),
        EnergyCentre::datum(&problem()).unwrap().h0_upper()
    );
}

/// One datum mode alone has no convection (every pair is parallel), so its
/// residual is `nu A (U_2 + U_3)` and its distance `||U_2 + U_3||_2`, with
/// `||v sin(kappa x)||_2 = sqrt(15) |v|` on the volume `30`.
#[test]
fn a_single_mode_centre_is_linear() {
    let problem = problem();
    let mode = problem.modes()[0].sine();
    let row = CentreRow {
        frequency: mode.frequency().map(i64::from),
        velocity: mode.velocity(),
        phase: mode.phase(),
    };
    let energy = EnergyCentre::new(&problem, vec![row]).unwrap();
    let centre = SteadyCentre::new(&problem, energy, &sigma()).unwrap();
    assert_eq!(centre.pairs(), 0);
    let rows = datum_rows();
    let nu = 1.0 / 20.0;
    let linear = rows[1..]
        .iter()
        .map(|(_, v, q)| 15.0 * (nu * q * q * speed(*v)).powi(2))
        .sum::<f64>()
        .sqrt();
    let distance = rows[1..]
        .iter()
        .map(|(_, v, _)| 15.0 * speed(*v).powi(2))
        .sum::<f64>()
        .sqrt();
    let (residual, gap) = (
        float(centre.residual_upper()),
        float(centre.distance_upper()),
    );
    println!("single mode: residual {residual:.12}, distance {gap:.12}");
    assert!(residual >= linear * (1.0 - 1e-14) && residual - linear < 1e-12);
    assert!(gap >= distance * (1.0 - 1e-14) && gap - distance < 1e-12);
    // `q <= 4` for the mode `(1, 1, 1)`, `q = 3.979`, but `U` reaches 7.
    assert_eq!(centre.support_radius(), 7);
}

/// A row on a conjugate frequency is the same field: `v sin(-k x) =
/// (-v) sin(k x)`.
#[test]
fn a_conjugate_row_is_the_same_field() {
    let problem = problem();
    let flipped = problem
        .modes()
        .iter()
        .enumerate()
        .map(|(j, mode)| {
            let sine = mode.sine();
            let mut frequency = sine.frequency().map(i64::from);
            let mut velocity = sine.velocity();
            let mut phase = sine.phase();
            if j == 1 {
                frequency = frequency.map(|c| -c);
                velocity =
                    velocity.map(|v| ExactRational3::new(-v.numerator(), v.denominator()).unwrap());
                // `m . phi` changes sign with `l`.
                phase = RationalTurn3::new(
                    phase.denominator() - phase.numerator(),
                    phase.denominator(),
                )
                .unwrap();
            }
            CentreRow {
                frequency,
                velocity,
                phase,
            }
        })
        .collect();
    let energy = EnergyCentre::new(&problem, flipped).unwrap();
    let centre = SteadyCentre::new(&problem, energy, &sigma()).unwrap();
    let datum = datum_centre();
    assert_ne!(centre.id(), datum.id());
    assert_eq!(centre.residual_upper(), datum.residual_upper());
    assert_eq!(centre.mass_upper(), datum.mass_upper());
}

#[test]
fn admission_refusals() {
    let problem = problem();
    let datum = EnergyCentre::datum(&problem).unwrap();
    assert_eq!(
        SteadyCentre::new(&other_problem(), datum.clone(), &sigma()),
        Err(CertificateRefusal::ProblemMismatch)
    );
    for radius in [r(0, 1), r(-1, 50)] {
        assert_eq!(
            SteadyCentre::new(&problem, datum.clone(), &radius),
            Err(CertificateRefusal::NonPositiveAnalyticRadius)
        );
    }
}

/// The constant reference `v = U` on `q <= radius`, one cell of `1/5`.
fn constant_reference(radius: u32, end: Option<[i64; 3]>) -> BernsteinReference {
    let problem = problem();
    let support = PhysicalSupport::new(&problem, radius).unwrap();
    let datum: [([i64; 3], [i64; 3]); 3] = [
        ([1, 1, 1], [320, -960, 800]),
        ([1, -1, 2], [160, 720, 400]),
        ([2, 1, -1], [128, -192, 320]),
    ];
    let rows = support.frequencies().len();
    let mut first = vec![[0_i64; 3]; rows];
    for (l, m) in datum {
        let row = support.frequencies().iter().position(|f| *f == l).unwrap();
        first[row] = m;
    }
    let mut controls = first.repeat(7);
    if let Some(m) = end {
        controls[6 * rows] = m;
    }
    let bound = BernsteinBounds {
        velocity: r(1000, 1),
        derivative: r(1000, 1),
        base: r(1000, 1),
    };
    let mut data = BernsteinReferenceData {
        schema: BERNSTEIN_SCHEMA.to_owned(),
        problem: problem.id().as_bytes().to_vec(),
        support: radius,
        cells: 1,
        width: r(1, 5),
        horizon: r(1, 5),
        analytic_radius: sigma(),
        scale: ControlScale::new(-8, NonZeroU64::new(25).unwrap()).unwrap(),
        modes: support.frequencies().to_vec(),
        controls,
        bounds: vec![bound],
        defects: vec![CertificateRational::zero(); 1],
        digest: [3; 32],
    };
    data.digest = data.record_digest().unwrap();
    BernsteinReference::new(&problem, data).unwrap()
}

/// `v(b) = U = z` up to the enclosures; doubling the first datum mode at the
/// end gives `j = ||U_1||_2 = sqrt(15 13/80)`.
#[test]
fn the_endpoint_is_the_last_control() {
    let centre = datum_centre();
    let reference = constant_reference(7, None);
    let same = EndpointMismatch::new(&reference, &centre).unwrap();
    assert!(float(same.upper()) < 1e-30);
    assert_eq!(same.reach(), 7);
    assert_eq!(same.tail(7), Some(CertificateRational::zero()));
    assert_eq!(same.tail(6), None);
    assert_eq!(same.centre(), centre.id());
    assert_eq!(same.digest(), reference.digest());
    let moved =
        EndpointMismatch::new(&constant_reference(9, Some([640, -1920, 1600])), &centre).unwrap();
    let j = (15.0_f64 * 13.0 / 80.0).sqrt();
    let upper = float(moved.upper());
    assert!(
        upper >= j * (1.0 - 1e-15) && upper - j < 1e-12,
        "{upper} {j}"
    );
    assert_eq!(moved.reach(), 9);
}

/// A centre row off the reference's support counts in full: `(0, 0, 7)` has
/// `q = 8.796 > 7`.
#[test]
fn a_centre_row_off_the_support_counts() {
    let problem = problem();
    let mut rows: Vec<CentreRow> = problem
        .modes()
        .iter()
        .map(|mode| {
            let sine = mode.sine();
            CentreRow {
                frequency: sine.frequency().map(i64::from),
                velocity: sine.velocity(),
                phase: sine.phase(),
            }
        })
        .collect();
    let zero = ExactRational3::new(0, 1).unwrap();
    rows.push(CentreRow {
        frequency: [0, 0, 7],
        velocity: [ExactRational3::new(1, 1000).unwrap(), zero, zero],
        phase: RationalTurn3::new(73, 693).unwrap(),
    });
    let energy = EnergyCentre::new(&problem, rows).unwrap();
    let centre = SteadyCentre::new(&problem, energy, &sigma()).unwrap();
    assert_eq!(centre.support_radius(), 9);
    let endpoint = EndpointMismatch::new(&constant_reference(7, None), &centre).unwrap();
    let j = 15.0_f64.sqrt() * 1e-3;
    let upper = float(endpoint.upper());
    assert!((upper - j).abs() < 1e-14, "{upper} {j}");
    assert_eq!(endpoint.reach(), 9);
    let other = SteadyCentre::new(
        &other_problem(),
        EnergyCentre::datum(&other_problem()).unwrap(),
        &sigma(),
    )
    .unwrap();
    assert_eq!(
        EndpointMismatch::new(&constant_reference(7, None), &other),
        Err(CertificateRefusal::ProblemMismatch)
    );
}
