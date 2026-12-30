use super::*;
use crate::simplicial_helicity::{KuhnAuditMode, audit_kuhn_bridge, axial_helicity};
use proptest::prelude::*;

fn faces(dims: [usize; 3], a: &[[i64; 3]], guide: [i64; 3]) -> Vec<[i64; 3]> {
    let [nx, ny, nz] = dims;
    let at = |i, j, k| a[(i % nx) + nx * ((j % ny) + ny * (k % nz))];
    let mut field = Vec::new();
    for k in 0..nz {
        for j in 0..ny {
            for i in 0..nx {
                let q = at(i, j, k);
                let x = at(i + 1, j, k);
                let y = at(i, j + 1, k);
                let z = at(i, j, k + 1);
                field.push([
                    guide[0] + (y[2] - q[2]) - (z[1] - q[1]),
                    guide[1] + (z[0] - q[0]) - (x[2] - q[2]),
                    guide[2] + (x[1] - q[1]) - (y[0] - q[0]),
                ]);
            }
        }
    }
    field
}

fn wave(x: f64, y: f64) -> [[f64; 3]; 4] {
    [[x, 0.0, 1.0], [0.0, y, 1.0], [-x, 0.0, 1.0], [0.0, -y, 1.0]]
}

#[test]
fn oblique_helicity_survives_when_all_axial_measurements_vanish() {
    let dims = [4; 3];
    let a: Vec<_> = (0..64)
        .map(|i| {
            let phase = (i % 4 + i / 4 % 4 + i / 16) % 4;
            [[1, 0, -1], [0, 1, -1], [-1, 0, 1], [0, -1, 1]][phase]
        })
        .collect();
    let guide = [1, 10, -5];
    let flux = faces(dims, &a, guide);
    let witness = audit_kuhn_bridge(dims, guide, &a, &flux, KuhnAuditMode::ExactPotential).unwrap();
    let input: Vec<_> = flux.iter().map(|r| r.map(|v| v as f64)).collect();
    for axis in AXES {
        assert_eq!(axial_helicity(dims, &input, axis), Ok(0.0));
    }
    let result = periodic_helicity(dims, &input, -0.0).unwrap();
    assert_eq!(result.max_correction(), 0.0);
    assert_ne!(result.whitney(), 0.0);
    assert_eq!(result.whitney(), witness.kuhn_whitney_108 as f64 / 108.0);
}

#[test]
fn extremes_cancel_before_rounding_and_overflow_is_typed() {
    let q = f64::from_bits(1);
    let measure = |x, y| periodic_helicity([1, 1, 4], &wave(x, y), 0.0).map(|r| r.whitney());
    assert_eq!(measure(f64::MAX, q), Ok(-2.0 * (f64::MAX * q)));
    assert_eq!(measure(1.0, q), Ok(-2.0 * q));
    assert_eq!(measure(q, q).unwrap().to_bits(), (-0.0_f64).to_bits());
    assert_eq!(measure(f64::MAX, 1.0), Err(HelicityError::Overflow));
    let uniform = [[f64::MAX, -f64::MAX, q]; 6];
    assert_eq!(
        periodic_helicity([1, 2, 3], &uniform, 0.0)
            .unwrap()
            .whitney(),
        0.0
    );
}

#[test]
fn longitudinal_correction_retains_the_transverse_wave() {
    let mut flux = wave(1.0, 1.0);
    for (row, perturbation) in flux.iter_mut().zip([0.0, 2.0, -1.0, -1.0]) {
        row[2] += perturbation;
    }
    let measure = |limit| periodic_helicity([1, 1, 4], &flux, limit);
    assert_eq!(
        measure(2.0),
        Ok(PeriodicHelicity {
            whitney: -2.0,
            max_correction: 2.0
        })
    );
    let limit = 2.0_f64.next_down();
    assert_eq!(
        measure(limit),
        Err(HelicityError::Correction {
            site: 1,
            axis: Axis3::Z,
            required: 2.0,
            limit
        })
    );
}

#[test]
fn correction_never_rounds_a_nonzero_discrepancy_down_to_zero() {
    let q = f64::from_bits(1);
    let mut flux = [[0.0; 3]; 3];
    flux[0][0] = q;
    assert_eq!(
        periodic_helicity([3, 1, 1], &flux, 0.0),
        Err(HelicityError::Correction {
            site: 0,
            axis: Axis3::X,
            required: q,
            limit: 0.0
        })
    );
    assert_eq!(
        periodic_helicity([3, 1, 1], &flux, q).unwrap(),
        PeriodicHelicity {
            whitney: 0.0,
            max_correction: q
        }
    );
    let mut large = [[-f64::MAX, 0.0, 0.0]; 3];
    large[0][0] = f64::MAX;
    assert!(matches!(periodic_helicity([3,1,1], &large, f64::MAX),
        Err(HelicityError::Correction { required, .. }) if required == f64::INFINITY));
}

#[test]
fn shape_limit_and_all_face_words_are_checked() {
    for shape in [[0, 1, 1], [1025, 1, 1], [1024, 1024, 2], [usize::MAX; 3]] {
        assert_eq!(
            periodic_helicity(shape, &[], 0.0),
            Err(HelicityError::Extents(shape))
        );
    }
    assert!(matches!(
        periodic_helicity([1; 3], &[], 0.0),
        Err(HelicityError::Shape { .. })
    ));
    for limit in [f64::NAN, -1.0, f64::INFINITY] {
        assert_eq!(
            periodic_helicity([1; 3], &[[0.0; 3]], limit),
            Err(HelicityError::Limit)
        );
    }
    assert!(matches!(
        periodic_helicity([1; 3], &[[1.0, 0.0, f64::NAN]], 0.0),
        Err(HelicityError::NonFinite {
            site: 0,
            axis: Axis3::Z
        })
    ));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]
    #[test]
    fn arbitrary_periodic_curls_match_independent_integer_tetrahedra(
        (dims, a) in prop::array::uniform3(1usize..=5).prop_flat_map(|dims| {
            let count: usize = dims.into_iter().product();
            (Just(dims), prop::collection::vec(prop::array::uniform3(-16i64..=16), count))
        }),
        guide in prop::array::uniform3(-128_i64..=128),
        scale in -400_i32..=400
    ) {
        let flux = faces(dims, &a, guide);
        let audit = audit_kuhn_bridge(dims, guide, &a, &flux, KuhnAuditMode::ExactPotential).unwrap();
        let input: Vec<_> = flux.iter().map(|r| r.map(|x| x as f64 * 2f64.powi(scale))).collect();
        let result = periodic_helicity(dims, &input, 0.0).unwrap();
        prop_assert_eq!(result.max_correction(), 0.0);
        prop_assert_eq!(result.whitney(), (audit.kuhn_whitney_108 as f64 / 108.0) * 2f64.powi(2*scale));
    }

    #[test]
    fn longitudinal_mismatch_reports_the_least_covering_word(
        n in 2usize..=12, raw in 1..=f64::MAX.to_bits()
    ) {
        use num_rational::BigRational as Q;
        let mut flux = vec![[0.0; 3]; n];
        let x = f64::from_bits(raw);
        flux[0][0] = x;
        let report = periodic_helicity([n,1,1], &flux, f64::MAX).unwrap();
        let upper = report.max_correction();
        let exact = Q::from_float(x).unwrap() * Q::new((n-1).into(), n.into());
        prop_assert!(Q::from_float(upper).unwrap() >= exact);
        prop_assert!(Q::from_float(upper.next_down()).unwrap() < exact);
        prop_assert!(periodic_helicity([n,1,1], &flux, upper.next_down()).is_err());
        prop_assert_eq!(periodic_helicity([n,1,1], &flux, upper).unwrap(), report);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]
    #[test]
    fn nonuniform_transverse_averages_match_full_helicity_after_projection(
        values in prop::collection::vec(prop::array::uniform3(-300i32..=300), 64),
    ) {
        let dims = [2,4,8];
        let input: Vec<_> = values.iter().map(|r| r.map(f64::from)).collect();
        for axis in AXES {
            let i = axis.index();
            let mut sum = vec![[0.0;3]; dims[i]];
            for z in 0..8 {
                for y in 0..4 {
                    for x in 0..2 {
                        let point = [x,y,z];
                        let row = input[x+2*y+8*z];
                        for j in 0..3 {
                            if j!=i {
                                sum[point[i]][j] += row[j];
                            }
                        }
                    }
                }
            }
            let mut projected = Vec::new();
            for z in 0..8 {
                for y in 0..4 {
                    for x in 0..2 {
                        projected.push(sum[[x,y,z][i]].map(|v| v * dims[i] as f64 / 64.0));
                    }
                }
            }
            let reference = periodic_helicity(dims, &projected, 0.0).unwrap();
            prop_assert_eq!(axial_helicity(dims, &input, axis).unwrap(), reference.whitney());
        }
    }
}
