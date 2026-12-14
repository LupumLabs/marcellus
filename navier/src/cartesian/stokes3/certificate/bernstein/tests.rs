use super::super::tests::{doubled_problem, problem, r};
use super::bounds::{cell_uppers, control_sums, norm_upper};
use super::*;
use crate::cartesian::stokes3::certificate::{EnergyCentre, SupportLattice};
use proptest::prelude::*;

type Q = CertificateRational;

const RADIUS: u32 = 7;
const CELLS: u32 = 20;

fn scale() -> ControlScale {
    ControlScale::new(-8, NonZeroU64::new(25).unwrap()).unwrap()
}

fn support(radius: u32) -> PhysicalSupport {
    PhysicalSupport::new(&problem(), radius).unwrap()
}

/// `data` with the digest admission requires.
pub(super) fn seal(mut data: BernsteinReferenceData) -> BernsteinReferenceData {
    data.digest = data.record_digest().unwrap();
    data
}

/// The constant curve `v(t) = U` on `cells` cells of width `1/100`, with
/// its own computed bounds supplied, sealed.
pub(super) fn constant(cells: u32) -> BernsteinReferenceData {
    let problem = problem();
    let support = support(RADIUS);
    let datum = super::initial(&problem, &support, scale()).unwrap();
    let controls = datum.repeat(BERNSTEIN_DEGREE * cells as usize + 1);
    let mut data = BernsteinReferenceData {
        schema: BERNSTEIN_SCHEMA.to_owned(),
        problem: problem.id().as_bytes().to_vec(),
        support: RADIUS,
        cells,
        width: r(1, 100),
        horizon: r(i128::from(cells), 100),
        analytic_radius: r(1, 50),
        scale: scale(),
        modes: support.frequencies().to_vec(),
        controls,
        bounds: Vec::new(),
        defects: vec![Q::zero(); cells as usize],
        digest: [7; 32],
    };
    let zero = BernsteinBounds {
        velocity: Q::zero(),
        derivative: Q::zero(),
        base: Q::zero(),
    };
    data.bounds = vec![zero; cells as usize];
    data.bounds = BernsteinReference::new(&problem, seal(data.clone()))
        .unwrap()
        .cell_bounds()
        .unwrap();
    seal(data)
}

/// Seals encodable fixtures and lets admission diagnose malformed fixtures.
fn admit(mut data: BernsteinReferenceData) -> Result<BernsteinReference, CertificateRefusal> {
    if let Ok(digest) = data.record_digest() {
        data.digest = digest;
    }
    BernsteinReference::new(&problem(), data)
}

fn refused_support(frequency: [i64; 3], defect: PhysicalSupportDefect) -> CertificateRefusal {
    CertificateRefusal::BernsteinSupport { frequency, defect }
}

#[test]
fn physical_support_counts_match_the_design() {
    let counts = [(7, 22), (12, 122), (27, 1420), (32, 2372), (40, 4606)];
    for (radius, signed) in counts {
        let support = support(radius);
        assert_eq!(support.signed_count(), signed, "N_v = {radius}");
        assert_eq!(support.frequencies().len(), support.waves().len());
        assert_eq!(support.wave_denominator(), 15);
        let keys: Vec<_> = support
            .waves()
            .iter()
            .zip(support.frequencies())
            .map(|(n, l)| (n.iter().map(|x| x * x).sum::<i64>(), *l))
            .collect();
        assert!(keys.windows(2).all(|pair| pair[0] < pair[1]));
    }
    assert_eq!(support(PHYSICAL_SUPPORT_RADIUS).frequencies().len(), 1186);
    for radius in [0, PHYSICAL_SUPPORT_CAP + 1] {
        assert_eq!(
            PhysicalSupport::new(&problem(), radius),
            Err(CertificateRefusal::BernsteinSupportRadius)
        );
    }
}

#[test]
fn a_long_period_torus_is_refused_before_the_scan() {
    let base = problem();
    let long = |length: i128| crate::cartesian::ExactRational3::new(length, 1).unwrap();
    let stretched = TerminalProblem3::new(
        [long(2000), long(3000), long(5000)],
        base.viscosity(),
        base.time(),
        *base.modes(),
        *base.axis_pressure(),
        base.gauge(),
        base.forcing(),
        base.field_class(),
    )
    .unwrap();
    assert_eq!(
        PhysicalSupport::new(&stretched, PHYSICAL_SUPPORT_CAP),
        Err(CertificateRefusal::Capacity)
    );
    // Doubled periods keep the box small but hold about 18,000 rows.
    assert_eq!(
        PhysicalSupport::new(&doubled_problem(), PHYSICAL_SUPPORT_CAP),
        Err(CertificateRefusal::Capacity)
    );
    assert!(PhysicalSupport::new(&doubled_problem(), 12).is_ok());
}

#[test]
fn the_support_identity_names_the_ball() {
    let (seven, twelve) = (support(7), support(12));
    assert!(
        seven
            .id()
            .as_bytes()
            .starts_with(b"navier.stokes3.physical-support.v1")
    );
    assert_ne!(seven.id(), twelve.id());
    assert_eq!(seven.id(), support(7).id());
    assert_eq!((seven.id().radius(), twelve.id().radius()), (7, 12));
    let lattice = SupportLattice::new(&problem(), 4).unwrap();
    assert_ne!(seven.id().as_bytes(), lattice.id().as_bytes());
}

#[test]
fn the_constant_datum_is_admitted_and_certified() {
    let data = constant(CELLS);
    let reference = admit(data.clone()).unwrap();
    assert_eq!(reference.cells(), 20);
    assert_eq!(reference.horizon(), &r(1, 5));
    assert!(reference.initial_error().is_zero());
    assert_eq!(reference.cell_controls(19).unwrap().len(), 7 * 11);
    assert!(reference.cell_controls(20).is_none());
    let certificate = reference.certify().unwrap();
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    assert_eq!(
        certificate.continuity(),
        BernsteinContinuity::SharedEndControls
    );
    assert_eq!(certificate.support(), support(RADIUS).id());
    assert_eq!(certificate.problem(), problem().id());
    assert_eq!(
        (certificate.width(), certificate.digest()),
        (&r(1, 100), &data.record_digest().unwrap())
    );
    assert_eq!(certificate.cells().len(), 20);
    let first = certificate.cells()[0].bounds();
    assert!(
        certificate
            .cells()
            .iter()
            .all(|cell| cell.bounds() == first)
    );
    // `H_c = 2 sum_j q_j |v_j/2|` is the centre's `H_0(U)` up to rounding.
    let h0 = EnergyCentre::datum(&problem()).unwrap().h0_upper().clone();
    let gap = first.base.subtract(&h0).unwrap().absolute();
    let tolerance = h0.multiply(&r(1, 1_000_000_000_000_000_000)).unwrap();
    assert_eq!(gap.compare(&tolerance).unwrap(), Ordering::Less);
    assert!(
        !first.velocity.is_zero()
            && first.derivative.compare(&first.base).unwrap() == Ordering::Greater
    );
}

#[test]
fn a_horizon_past_t_is_admitted() {
    let mut data = constant(CELLS);
    data.cells = 800;
    data.horizon = r(8, 1);
    data.controls = data.controls[..11].repeat(4801);
    data.bounds = vec![data.bounds[0].clone(); 800];
    data.defects = vec![Q::zero(); 800];
    let reference = admit(data).unwrap();
    assert_eq!(reference.horizon(), &r(8, 1));
    assert_eq!(reference.certify().unwrap().horizon(), &r(8, 1));
}

#[test]
fn horizon_and_schema_refusals() {
    let horizon = Err(CertificateRefusal::BernsteinHorizon);
    let mut data = constant(CELLS);
    data.horizon = r(21, 100);
    assert_eq!(admit(data).map(|_| ()), horizon);
    // Ten cells reach `b = 1/10 < T`.
    let mut data = constant(CELLS);
    let rows = data.modes.len();
    data.cells = 10;
    data.horizon = r(1, 10);
    data.controls.truncate(61 * rows);
    data.bounds.truncate(10);
    assert_eq!(admit(data).map(|_| ()), horizon);
    let mut data = constant(CELLS);
    data.width = Q::zero();
    data.horizon = Q::zero();
    assert_eq!(admit(data).map(|_| ()), horizon);
    let mut data = constant(CELLS);
    data.schema = "navier.sine_hermite.v1".to_owned();
    assert_eq!(
        admit(data).map(|_| ()),
        Err(CertificateRefusal::BernsteinSchema)
    );
    let mut data = constant(CELLS);
    data.analytic_radius = Q::zero();
    assert_eq!(
        admit(data).map(|_| ()),
        Err(CertificateRefusal::NonPositiveAnalyticRadius)
    );
}

#[test]
fn the_direct_constructor_caps_supplied_rows_before_support_admission() {
    let problem = problem();
    let mut data = constant(CELLS);
    let frequency = data.modes[0];
    data.modes = vec![frequency; PHYSICAL_SUPPORT_ROWS];
    assert_eq!(
        BernsteinReference::new(&problem, data.clone()).map(|_| ()),
        Err(refused_support(frequency, PhysicalSupportDefect::Duplicate))
    );

    data.modes.push(frequency);
    assert_eq!(
        BernsteinReference::new(&problem, data.clone()).map(|_| ()),
        Err(CertificateRefusal::Capacity)
    );
    // The supplied row limit takes precedence over support construction.
    data.support = 0;
    assert_eq!(
        BernsteinReference::new(&problem, data).map(|_| ()),
        Err(CertificateRefusal::Capacity)
    );
}

#[test]
fn the_support_must_be_exactly_the_ball() {
    let base = constant(CELLS);
    let mut data = base.clone();
    let missing = data.modes.remove(4);
    assert_eq!(
        admit(data).map(|_| ()),
        Err(refused_support(missing, PhysicalSupportDefect::Missing))
    );
    // A module frequency with `7 < q <= 12`.
    let extra = *support(12)
        .frequencies()
        .iter()
        .find(|l| !base.modes.contains(l))
        .unwrap();
    let mut data = base.clone();
    data.modes.push(extra);
    assert_eq!(
        admit(data).map(|_| ()),
        Err(refused_support(extra, PhysicalSupportDefect::Outside))
    );
    let lattice = SupportLattice::new(&problem(), 1).unwrap();
    let off = [1, 0, 0];
    assert!(!lattice.contains(off).unwrap());
    let mut data = base.clone();
    data.modes[2] = off;
    assert_eq!(
        admit(data).map(|_| ()),
        Err(refused_support(off, PhysicalSupportDefect::Module))
    );
    let mut data = base.clone();
    data.modes[3] = data.modes[1];
    let repeated = data.modes[1];
    assert_eq!(
        admit(data).map(|_| ()),
        Err(refused_support(repeated, PhysicalSupportDefect::Duplicate))
    );
    let mut data = base.clone();
    data.modes.swap(0, 1);
    let first = data.modes[0];
    assert_eq!(
        admit(data).map(|_| ()),
        Err(refused_support(first, PhysicalSupportDefect::Order))
    );
    let mut data = base.clone();
    let negated = data.modes[0].map(|x| -x);
    data.modes[0] = negated;
    assert_eq!(
        admit(data).map(|_| ()),
        Err(refused_support(
            negated,
            PhysicalSupportDefect::Representative
        ))
    );
    let mut data = base;
    data.modes[0] = [0; 3];
    assert_eq!(
        admit(data).map(|_| ()),
        Err(refused_support([0; 3], PhysicalSupportDefect::Mean))
    );
}

#[test]
fn layout_solenoidality_and_datum_refusals() {
    let base = constant(CELLS);
    let rows = base.modes.len();
    // Seven controls per cell is not the layout: continuity is structural.
    let mut data = base.clone();
    data.controls = data.controls[..rows].repeat(7 * CELLS as usize);
    assert_eq!(
        admit(data).map(|_| ()),
        Err(CertificateRefusal::BernsteinShape)
    );
    let mut data = base.clone();
    data.bounds.pop();
    assert_eq!(
        admit(data).map(|_| ()),
        Err(CertificateRefusal::BernsteinShape)
    );
    let mut data = base.clone();
    data.defects.pop();
    assert_eq!(
        admit(data).map(|_| ()),
        Err(CertificateRefusal::BernsteinShape)
    );
    let mut data = base.clone();
    data.defects[4] = r(-1, 3);
    assert_eq!(
        admit(data).map(|_| ()),
        Err(CertificateRefusal::NegativeOperand)
    );
    let mut data = base.clone();
    data.cells = 0;
    assert_eq!(
        admit(data).map(|_| ()),
        Err(CertificateRefusal::BernsteinShape)
    );
    // Global control 13 is control 1 of cell 2; control 12 is control 0 of cell 2.
    for (g, cell, control) in [(13, 2, 1), (12, 2, 0), (120, 19, 6)] {
        let mut data = base.clone();
        let axis = support(RADIUS).waves()[2]
            .iter()
            .position(|n| *n != 0)
            .unwrap();
        data.controls[g * rows + 2][axis] += 1;
        assert_eq!(
            admit(data).map(|_| ()),
            Err(CertificateRefusal::BernsteinSolenoidal {
                cell,
                control,
                mode: 2
            })
        );
    }
    let row = base.controls[..rows]
        .iter()
        .position(|m| *m != [0; 3])
        .unwrap();
    let mut data = base.clone();
    data.controls[row] = data.controls[row].map(|x| 2 * x);
    assert_eq!(
        admit(data).map(|_| ()),
        Err(CertificateRefusal::BernsteinInitial)
    );
    // `U` has fifths: a dyadic scale cannot hold it.
    let mut data = base.clone();
    data.scale = ControlScale::new(-8, NonZeroU64::new(1).unwrap()).unwrap();
    assert_eq!(
        admit(data).map(|_| ()),
        Err(CertificateRefusal::BernsteinInitial)
    );
    // The datum frequency of largest `q` is above 6.
    let mut data = base;
    data.support = 6;
    data.modes = support(6).frequencies().to_vec();
    let rows = data.modes.len();
    data.controls = vec![[0; 3]; (6 * CELLS as usize + 1) * rows];
    assert_eq!(
        admit(data).map(|_| ()),
        Err(CertificateRefusal::BernsteinInitial)
    );
}

#[test]
fn a_supplied_bound_below_the_upper_is_refused() {
    let base = constant(CELLS);
    let mut data = base.clone();
    data.bounds[3].velocity = data.bounds[3].velocity.half().unwrap();
    assert_eq!(
        admit(data).unwrap().certify(),
        Err(CertificateRefusal::BernsteinBoundExceeded {
            cell: 3,
            which: BernsteinBound::Velocity
        })
    );
    let mut data = base.clone();
    data.bounds[5].base = data.bounds[5].base.half().unwrap();
    assert_eq!(
        admit(data).unwrap().certify(),
        Err(CertificateRefusal::BernsteinBoundExceeded {
            cell: 5,
            which: BernsteinBound::Base
        })
    );
    let mut data = base;
    data.bounds[0].derivative = r(-1, 1);
    assert_eq!(
        admit(data).map(|_| ()),
        Err(CertificateRefusal::NegativeOperand)
    );
}

#[test]
fn packing_round_trips_and_refuses() {
    let scale = scale();
    for m in [0, 1, -1, 12345, i64::MAX, i64::MIN] {
        assert_eq!(scale.pack(&scale.value(m).unwrap()), Ok(m));
    }
    assert_eq!(scale.value(25 << 8).unwrap(), r(1, 1));
    let overflow = CertificateRefusal::BernsteinPacking {
        defect: PackingDefect::Overflow,
    };
    let inexact = CertificateRefusal::BernsteinPacking {
        defect: PackingDefect::Inexact,
    };
    let big = scale
        .value(i64::MAX)
        .unwrap()
        .add(&scale.value(1).unwrap())
        .unwrap();
    assert_eq!(scale.pack(&big), Err(overflow));
    let small = scale
        .value(i64::MIN)
        .unwrap()
        .subtract(&scale.value(1).unwrap())
        .unwrap();
    assert_eq!(scale.pack(&small), Err(overflow));
    assert_eq!(scale.pack(&r(1, 3)), Err(inexact));
    assert_eq!(scale.pack(&r(1, 1 << 9)), Err(inexact));
    assert_eq!(scale.pack(&r(1, 1 << 8)), Ok(25));
}

/// `ceil(sqrt(x))`, exactly.
fn ceil_sqrt(x: u128) -> u128 {
    let mut root = 0_u128;
    for bit in (0..64).rev() {
        let candidate = root | (1 << bit);
        if candidate * candidate <= x {
            root = candidate;
        }
    }
    root + u128::from(root * root != x)
}

/// `floor(sqrt(x))`.
fn floor_sqrt(x: u128) -> u128 {
    let root = ceil_sqrt(x);
    if root * root == x { root } else { root - 1 }
}

#[test]
fn the_norm_upper_is_outward_and_tight() {
    for m in [
        [0, 0, 0],
        [3, 4, 0],
        [1, 1, 1],
        [i64::MIN, i64::MIN, i64::MIN],
        [i64::MAX, -7, 1 << 40],
    ] {
        let square: u128 = m.iter().map(|x| u128::from(x.unsigned_abs()).pow(2)).sum();
        let upper = norm_upper(&m).unwrap().to_rational().unwrap();
        let floor = Q::new(floor_sqrt(square) as i128, 1).unwrap();
        let ceil = Q::new(ceil_sqrt(square) as i128, 1).unwrap();
        assert!(floor.compare(&upper).unwrap() != Ordering::Greater);
        assert!(upper.compare(&ceil).unwrap() != Ordering::Greater);
    }
    assert_eq!(
        norm_upper(&[3, 4, 0]).unwrap().to_rational().unwrap(),
        r(5, 1)
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    /// For integer weights and controls, `2 sum_l w_l |b_l(j/64)|` at every
    /// sample is at most the cell's convexity upper: exact integers with
    /// `64^6 B_k(j/64) = C(6, k) j^k (64 - j)^(6 - k)` and a floored root.
    #[test]
    fn the_convexity_bound_dominates_samples(
        weights in proptest::collection::vec(1_i128..1000, 1..5),
        seed in proptest::collection::vec(-(1_i64 << 20)..(1 << 20), 7 * 3 * 4),
    ) {
        let rows = weights.len();
        let w: Vec<_> = weights
            .iter()
            .map(|w| {
                let w = Enclosure::integer(*w).unwrap().upper();
                [w, w, w]
            })
            .collect();
        let controls: Vec<[i64; 3]> = (0..7 * rows)
            .map(|i| std::array::from_fn(|a| seed[(3 * i + a) % seed.len()]))
            .collect();
        let sums = control_sums(&w, &controls).unwrap();
        let unit = Dyadic::from_parts(1, 0).unwrap();
        let upper = cell_uppers(&sums, unit).unwrap()[0][0].to_rational().unwrap();
        let binomial = [1_i128, 6, 15, 20, 15, 6, 1];
        for j in 0..=64_i128 {
            let mut sample = 0_i128;
            for (row, weight) in weights.iter().enumerate() {
                let mut value = [0_i128; 3];
                for (k, c) in binomial.iter().enumerate() {
                    let basis = c * j.pow(k as u32) * (64 - j).pow(6 - k as u32);
                    for (slot, m) in value.iter_mut().zip(controls[k * rows + row]) {
                        *slot += basis * i128::from(m);
                    }
                }
                let square: u128 = value.iter().map(|x| x.unsigned_abs().pow(2)).sum();
                sample += weight * floor_sqrt(square) as i128;
            }
            let scaled = r(2 * sample, 1 << 36);
            prop_assert!(scaled.compare(&upper).unwrap() != Ordering::Greater);
        }
    }

    #[test]
    fn packing_round_trips(m in any::<i64>(), exponent in -80_i32..80, half in 0_u64..500) {
        let scale = ControlScale::new(exponent, NonZeroU64::new(2 * half + 1).unwrap()).unwrap();
        prop_assert_eq!(scale.pack(&scale.value(m).unwrap()), Ok(m));
    }
}
