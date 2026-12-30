//! Orientation, continuity and analytic integrals of level sets.

use fusion::geom::{ContourError, Lattice, MAX_TRIANGLES, Surface, Volume};
use hce::{WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;
use std::collections::BTreeMap;

const P: [[f32; 3]; 4] = [[0., 0., 0.], [1., 0., 0.], [0., 1., 0.], [0., 0., 1.]];
const T: [[u32; 4]; 1] = [[0, 1, 2, 3]];

fn unlimited() -> WorkMeter {
    WorkMeter::new(WorkBudget::UNBOUNDED)
}

fn volume(values: &[f32]) -> Volume<'_> {
    Volume {
        positions: &P,
        tetrahedra: &T,
        values,
        vectors: None,
    }
}

fn extract(values: &[f32]) -> Surface {
    volume(values)
        .contour(0.)
        .run((), &mut unlimited())
        .unwrap()
}

#[test]
fn all_sixteen_signs_give_the_expected_topology_and_winding() {
    for mask in 0_u32..16 {
        let v: [f32; 4] = core::array::from_fn(|i| if mask & (1 << i) == 0 { -1. } else { 1. });
        let surf = extract(&v);
        let (points, triangles) = match mask.count_ones() {
            0 | 4 => (0, 0),
            2 => (4, 2),
            _ => (3, 1),
        };
        assert_eq!(
            (surf.vertices().len(), surf.triangles().len()),
            (points, triangles)
        );
        let g = [1, 2, 3].map(|i| f64::from(v[i] - v[0]));
        let dot = |a: [f64; 3], b: [f64; 3]| a.into_iter().zip(b).map(|(x, y)| x * y).sum::<f64>();
        for point in surf.vertices() {
            assert_eq!(dot(g, point.position) + f64::from(v[0]), 0.);
            assert!(dot(g, point.normal) > 0.);
            assert!((dot(point.normal, point.normal) - 1.).abs() < 1e-14);
        }
        for tri in surf.triangles() {
            let [a, b, c] = tri.map(|i| surf.vertices()[i as usize].position);
            let [p, q] = [b, c].map(|v| [v[0] - a[0], v[1] - a[1], v[2] - a[2]]);
            let n = [
                p[1] * q[2] - p[2] * q[1],
                p[2] * q[0] - p[0] * q[2],
                p[0] * q[1] - p[1] * q[0],
            ];
            assert!(dot(n, g) > 0.);
        }
    }
}

#[test]
fn level_vertices_and_coincident_faces_are_settled_once() {
    assert!(extract(&[0., 1., 1., 1.]).triangles().is_empty());
    assert!(extract(&[0., 0., 1., 1.]).triangles().is_empty());
    assert!(extract(&[0.; 4]).triangles().is_empty());
    assert_eq!(extract(&[0., 0., 1., -1.]).triangles().len(), 1);
    let points = [P[0], P[1], P[2], P[3], [0., 0., -1.]];
    let elements = [[0, 1, 2, 3], [0, 2, 1, 4]];
    for (value, count) in [(1., 0), (-1., 1)] {
        let values = [0., 0., 0., 1., value];
        let surface = Volume {
            positions: &points,
            tetrahedra: &elements,
            values: &values,
            vectors: None,
        }
        .contour(0.)
        .run((), &mut unlimited())
        .unwrap();
        assert_eq!(surface.triangles().len(), count);
        assert_eq!(surface.vertices().len(), 3 * count);
    }
}

#[test]
fn an_unresolved_edge_is_not_an_exact_level_vertex() {
    let shifted = P.map(|[x, y, z]| [x + 1., y, z]);
    let run = |a| {
        Volume {
            positions: &shifted,
            ..volume(&[a, 1., -1., -1.])
        }
        .contour(0.)
        .run((), &mut unlimited())
    };
    assert_eq!(run(0.).unwrap().triangles().len(), 1);
    assert!(matches!(
        run(-f32::MIN_POSITIVE),
        Err(ContourError::Singular)
    ));
}

#[test]
fn rounding_cannot_fold_a_quadrilateral_along_the_diagonal() {
    let points = [[1., 1., 1.], [0., 0., 2.], [1., 2., 0.], [0., 1., 0.]];
    let l = 2_f32.powi(53);
    let values = [-1., -l, l, l];
    let contour = Volume {
        positions: &points,
        ..volume(&values)
    }
    .contour(0.);
    assert!(matches!(
        contour.run((), &mut unlimited()),
        Err(ContourError::Singular)
    ));
}

#[test]
fn large_translations_preserve_every_component_of_an_exact_level_face() {
    let l = 2_f32.powi(60);
    let points = [[l, l, 0.], [0., 0., 0.], [1., 0., 1.], [0., 0., 1.]];
    let values = [0., 0., 0., 1.];
    // A level face is indexed by every possible order at least once.
    for order in [
        [0, 1, 2, 3],
        [1, 0, 2, 3],
        [1, 2, 0, 3],
        [2, 1, 0, 3],
        [2, 0, 1, 3],
        [0, 2, 1, 3],
    ] {
        let indices = [1, 2, 0, 3].map(|i| order.iter().position(|&v| v == i).unwrap() as u32);
        for [a, b, c, d] in [indices, [indices[2], indices[0], indices[1], indices[3]]] {
            let result = Volume {
                positions: &order.map(|i| points[i]),
                tetrahedra: &[[a, b, c, d]],
                values: &order.map(|i| values[i]),
                vectors: Some(&[[0., 0., 1.]; 4]),
            }
            .contour(0.)
            .run((), &mut unlimited())
            .unwrap();
            let expected = f64::from(l) * 0.5;
            assert_eq!(result.flux().unwrap().value(), expected);
            assert_eq!(result.area().to_f64(), 3_f64.sqrt() * expected);
        }
    }
}

#[test]
fn flux_combines_weighted_endpoint_values_before_rounding() {
    let l = 2_f32.powi(60);
    let vectors = [1., l, -l, -2.].map(|x| [x, 0., 0.]);
    let result = Volume {
        vectors: Some(&vectors),
        ..volume(&[-1., 1., 1., 1.])
    }
    .contour(0.)
    .run((), &mut unlimited())
    .unwrap();
    let flux = result.flux().unwrap();
    assert_eq!(flux.value(), 1. / 48.);
    assert_eq!(
        *flux.exact_sixfold().unwrap(),
        hce::ExactSum64::from_f64(0.125).unwrap()
    );
}

#[test]
fn unresolved_sheets_cannot_coincide_at_distinct_edge_keys() {
    let large = 2_f32.powi(60);
    let input = Volume {
        positions: &[
            [1., 0., 0.],
            [1., 1., 0.],
            [1., 0., 1.],
            [2., 0.25, 0.25],
            [0., 0.25, 0.25],
        ],
        tetrahedra: &[[0, 1, 2, 3], [0, 2, 1, 4]],
        values: &[-1., -1., -1., large, large],
        vectors: None,
    };
    assert!(matches!(
        input.contour(0.).run((), &mut unlimited()),
        Err(ContourError::Singular)
    ));
}

#[test]
fn a_single_sheet_must_stay_above_its_opposite_face() {
    let values = [-1., -1., -1., 2_f32.powi(60)];
    let input = Volume {
        positions: &[[1., 0., 0.], [1., 1., 0.], [1., 0., 1.], [2., 0.25, 0.25]],
        ..volume(&values)
    };
    assert!(matches!(
        input.contour(0.).run((), &mut unlimited()),
        Err(ContourError::Singular)
    ));
}

#[test]
fn non_dyadic_flux_bounds_enclose_both_signs() {
    let points = [[0.; 3], [3., 0., 0.], [0., 1., 0.], [0., 0., 1.]];
    for amplitude in [1., -1., 2_f32.powi(100), -2_f32.powi(-120)] {
        let vectors = [[0.; 3], [amplitude, 0., 0.], [0.; 3], [0.; 3]];
        let result = Volume {
            positions: &points,
            vectors: Some(&vectors),
            ..volume(&[-1., 2., 0., 0.])
        }
        .contour(0.)
        .run((), &mut unlimited())
        .unwrap();
        let flux = result.flux().unwrap();
        let [lo, hi] = flux.bounds();
        // An exact test against amplitude / 18 without first rounding it.
        for (word, expected) in [(lo, -1), (hi, 1)] {
            let mut error = hce::ExactSum64::ZERO;
            error.add_product(word, 18.).unwrap();
            error.sub(f64::from(amplitude)).unwrap();
            assert_eq!(error.signum(), expected);
        }
        assert!((lo..=hi).contains(&flux.value()));
        assert!(hi - lo <= 8. * f64::EPSILON * flux.value().abs());
        assert!(flux.exact_sixfold().is_none());
    }
}

#[test]
fn non_dyadic_cancellation_across_disjoint_triangles() {
    let mut positions = Vec::new();
    let mut tetrahedra = Vec::new();
    let mut vectors = Vec::new();
    let mut values = Vec::new();
    for amplitude in [1., 1., 1., -3.] {
        let i = positions.len() as u32;
        let y = i as f32;
        positions.extend([[0., y, 0.], [3., y, 0.], [0., y + 1., 0.], [0., y, 1.]]);
        tetrahedra.push([i, i + 1, i + 2, i + 3]);
        vectors.extend([[0.; 3], [amplitude, 0., 0.], [0.; 3], [0.; 3]]);
        values.extend([-1., 2., 0., 0.]);
    }
    let result = Volume {
        positions: &positions,
        tetrahedra: &tetrahedra,
        values: &values,
        vectors: Some(&vectors),
    }
    .contour(0.)
    .run((), &mut unlimited())
    .unwrap();
    let flux = result.flux().unwrap();
    assert_eq!(flux.value(), 0.);
    assert!(flux.exact_sixfold().is_none());
    let [low, high] = flux.bounds();
    assert!(low < 0. && high > 0.);
    assert!(high - low <= f64::from_bits(4));
}

#[test]
fn a_correct_normal_alone_cannot_admit_a_distorted_area() {
    let (x, h) = (2_f32.powi(54), 2_f32.powi(31));
    let points = [[x, 0., -3.], [x + h, 0., h], [x, 1., 0.], [x, 0., 0.]];
    let values = [-3., h, 0., 0.];
    // The true width is just under 3. Rounded positions give 4.
    let cut = Volume {
        positions: &points,
        ..volume(&values)
    }
    .contour(0.);
    assert!(matches!(
        cut.run((), &mut unlimited()),
        Err(ContourError::Singular)
    ));
}

#[test]
fn a_third_of_a_long_edge_crosses_at_the_exact_origin() {
    let l = 2_f32.powi(60);
    let points = [[-l, 0., -1.], [2. * l, 0., 2.], [1., 0., 0.], [0., 1., 0.]];
    let surface = Volume {
        positions: &points,
        vectors: Some(&[[0., 0., 1.]; 4]),
        ..volume(&[-1., 2., 0., 0.])
    }
    .contour(0.)
    .run((), &mut unlimited())
    .unwrap();
    assert!(surface.vertices().iter().any(|v| v.position == [0.; 3]));
    assert_eq!(surface.area().to_f64(), 0.5);
    assert_eq!(surface.flux().unwrap().value(), 0.5);
}

#[test]
fn non_dyadic_weight_does_not_leave_a_spurious_flux() {
    let l = 2_f32.powi(60);
    let vectors = [-l, 2. * l, 1., 2.].map(|z| [0., 0., z]);
    let result = Volume {
        vectors: Some(&vectors),
        ..volume(&[-1., 2., 0., 0.])
    }
    .contour(0.)
    .run((), &mut unlimited())
    .unwrap();
    // Crossings (1/3,0,0), (0,1,0), (0,0,1) have z velocities 0,1,2.
    assert_eq!(result.flux().unwrap().value(), 1. / 6.);
}

#[test]
fn cancellation_at_a_mixed_scale_octahedron_uses_the_canonical_normal() {
    let l = 2_f32.powi(60);
    let points = [
        [0.; 3],
        [4., 0., 0.],
        [-4., 0., 0.],
        [0., l, 0.],
        [0., -1., 0.],
        [0., 0., 3.],
        [0., 0., -3.],
    ];
    let values = [0., -1., -1., 0., 0., 1., 1.];
    let mut tets = Vec::new();
    for x in 1..=2 {
        for y in 3..=4 {
            for z in 5..=6 {
                tets.push(if (x + y + z) % 2 == 1 {
                    [0, x, y, z]
                } else {
                    [0, y, x, z]
                });
            }
        }
    }
    for _ in 0..2 {
        let result = Volume {
            positions: &points,
            tetrahedra: &tets,
            values: &values,
            vectors: None,
        }
        .contour(0.)
        .run((), &mut unlimited())
        .unwrap();
        let origin = result.vertices().iter().find(|v| v.edge == [0, 0]).unwrap();
        assert_eq!(origin.normal, [-0.6, 0., 0.8]);
        tets.reverse();
    }
}

#[test]
fn assembly_reserves_work_before_publishing_any_triangle() {
    let mut short = WorkMeter::new(WorkBudget::new(57, 30, 8));
    let cut = || volume(&[-1., 1., 1., 1.]).contour(0.);
    assert!(matches!(
        cut().run((), &mut short),
        Err(ContourError::Budget(_))
    ));
    assert_eq!(
        short.used(),
        WorkUsage {
            read_words: 26,
            rounds: 2,
            actions: 2
        }
    );
    let mut exact = WorkMeter::new(WorkBudget::new(57, 30, 9));
    assert_eq!(cut().run((), &mut exact).unwrap().triangles().len(), 1);
    assert_eq!(exact.remaining(), WorkUsage::ZERO);
}

#[test]
fn local_vertex_order_cannot_change_a_quadrilateral_diagonal() {
    let values = [-3., -2., 1., 2.];
    let reference = extract(&values);
    for tet in [[0, 2, 3, 1], [1, 0, 3, 2], [2, 3, 0, 1], [3, 1, 0, 2]] {
        let surface = Volume {
            tetrahedra: &[tet],
            ..volume(&values)
        }
        .contour(0.)
        .run((), &mut unlimited())
        .unwrap();
        assert_eq!(surface.triangles(), reference.triangles());
        for (a, b) in surface.vertices().iter().zip(reference.vertices()) {
            assert_eq!(a.edge, b.edge);
            assert_eq!(a.position, b.position);
        }
    }
}

#[test]
fn malformed_or_excessive_contours_never_return_partial_geometry() {
    let values = [1., 1., -1., -1.];
    for (tets, reason) in [
        (&[[0, 1, 2, 4]][..], ContourError::Index(0)),
        (&[[0, 2, 1, 3]], ContourError::Orientation(0)),
        (&[[0, 1, 1, 3]], ContourError::Orientation(0)),
        (&[T[0], T[0]], ContourError::Incidence),
    ] {
        let input = Volume {
            tetrahedra: tets,
            ..volume(&values)
        };
        assert!(matches!(input.contour(0.).run((),&mut unlimited()), Err(e) if e == reason));
    }
    let mut meter = WorkMeter::new(WorkBudget::ZERO);
    assert!(matches!(
        volume(&values).contour(0.).run((), &mut meter),
        Err(ContourError::Budget(_))
    ));
    assert_eq!(meter.used(), WorkUsage::ZERO);
    assert!(matches!(
        volume(&values).contour(f32::INFINITY).run((), &mut meter),
        Err(ContourError::Threshold)
    ));
    let invalid = [1., f32::NAN, 0., 0.];
    assert!(matches!(
        volume(&invalid).contour(0.).run((), &mut unlimited()),
        Err(ContourError::Sample(1))
    ));
    let many = vec![T[0]; MAX_TRIANGLES / 2 + 1];
    let input = Volume {
        tetrahedra: &many,
        ..volume(&values)
    };
    assert!(matches!(
        input.contour(0.).run((), &mut unlimited()),
        Err(ContourError::Limit)
    ));
}

proptest! {
    #[test]
    fn coordinate_plane_is_watertight_and_integrates_a_linear_vector_exactly(
        y in 1_u32..6, z in 1_u32..6, step in 1_u8..8,
    ) {
        let grid = Lattice::new([2,y,z]).unwrap();
        let mesh = grid.tetrahedra().run((), &mut unlimited()).unwrap();
        let positions: Vec<_> = (0..grid.vertices()).map(|i| grid.position(i).unwrap().map(|x| x as f32)).collect();
        let values: Vec<_> = positions.iter().map(|p| p[0]).collect();
        let vectors: Vec<_> = positions.iter().map(|p| [p[1]+p[2],p[0],1.]).collect();
        let level = f32::from(step)/4.;
        let surf = Volume { positions:&positions, tetrahedra:&mesh, values:&values, vectors:Some(&vectors) }
            .contour(level).run((),&mut unlimited()).unwrap();
        prop_assert_eq!(surf.area().to_f64(),f64::from(y*z));
        prop_assert_eq!(surf.flux().unwrap().value(),f64::from(y*z*(y+z))/2.);
        for vertex in surf.vertices() {
            prop_assert_eq!(vertex.position[0],f64::from(level));
            prop_assert_eq!(vertex.normal,[1.,0.,0.]);
        }
        let mut edges = BTreeMap::<_,(u32,i32)>::new();
        for &[a,b,c] in surf.triangles() {
            for [i,j] in [[a,b],[b,c],[c,a]] {
                let (count, parity) = edges.entry([i.min(j),i.max(j)]).or_default();
                *count += 1;
                *parity += if i<j {1} else {-1};
            }
        }
        for ([i,j], (count,parity)) in edges {
            let [p,q] = [i,j].map(|v| surf.vertices()[v as usize].position);
            let boundary = (p[1] == q[1] && (p[1]==0. || p[1]==f64::from(y)))
                || (p[2] == q[2] && (p[2]==0. || p[2]==f64::from(z)));
            prop_assert_eq!((count,parity.abs()), if boundary { (1,1) } else { (2,0) });
        }
    }
}
