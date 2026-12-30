//! Exact cochain identities and physical evaluation on anisotropic cells.

use fusion::geom::{Axis, EdgeField, FaceField, GeometryError, Lattice, WhitneyOne, cube};
use hce::{ExactSum64, WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;
use std::collections::BTreeMap;

fn meter() -> WorkMeter {
    WorkMeter::new(WorkBudget::UNBOUNDED)
}

#[test]
fn constant_fields_recover_physical_units_on_every_simplex() {
    let grid = Lattice::new([1; 3]).unwrap();
    let h = [2., 3., 4.];
    let mut meter = meter();
    let e = EdgeField::new(
        grid,
        h,
        &[2., 2., 2., 2., -6., -6., -6., -6., 12., 12., 12., 12.],
        &mut meter,
    )
    .unwrap();
    let b = FaceField::new(grid, h, &[12., 12., -16., -16., 18., 18.], &mut meter).unwrap();
    for tet in cube() {
        let one = e.lift([0; 3], tet, &mut meter).unwrap();
        let two = b.lift([0; 3], tet, &mut meter).unwrap();
        assert!(two.net_flux().sixfold().is_zero());
        for point in tet
            .vertices()
            .map(|p| p.map(|v| f64::from(u8::from(v))))
            .into_iter()
            .chain([[0.25; 3]])
        {
            assert_eq!(one.at(point).unwrap(), [1., -2., 3.]);
            assert_eq!(two.at(point).unwrap(), [1., -2., 3.]);
        }
        assert_eq!(two.at([f64::NAN; 3]), Err(GeometryError::Outside));
        assert_eq!(one.at([1.01; 3]), Err(GeometryError::Outside));
    }
}

#[test]
fn a_component_just_above_half_the_smallest_subnormal_rounds_once() {
    let grid = Lattice::new([1; 3]).unwrap();
    let t = f64::from_bits(1);
    for sign in [-1_f32, 1.] {
        let d = sign * 2_f32.powi(-53);
        let h = sign * 0.5;
        let data = [0., 0., 0., 0., h, 0., h, 0., d, 0., d, 0.];
        let edges = EdgeField::new(grid, [1.; 3], &data, &mut meter()).unwrap();
        let one = edges.lift([0; 3], cube()[0], &mut meter()).unwrap();
        assert_eq!(one.at([1., 2. * t, t]).unwrap()[0], f64::from(sign) * t);
    }
}

#[test]
fn diagonal_cancellation_preserves_small_coordinate_components() {
    let grid = Lattice::new([1; 3]).unwrap();
    let mut meter = meter();
    let mut edges = [1.; 12];
    edges[..4].fill(f32::MAX);
    let edge = EdgeField::new(grid, [1.; 3], &edges, &mut meter).unwrap();
    let face = FaceField::new(grid, [1.; 3], &[f32::MAX, 1., 0., 0., 0., 0.], &mut meter).unwrap();
    for tet in cube() {
        let one = edge.lift([0; 3], tet, &mut meter).unwrap();
        for p in [[0.; 3], [0.25; 3], [1.; 3]] {
            assert_eq!(one.at(p).unwrap(), [f64::from(f32::MAX), 1., 1.]);
        }
        let two = face.lift([0; 3], tet, &mut meter).unwrap();
        // Chains that raise x first contain a full triangle at x = 1.
        if tet.vertices().iter().filter(|p| p[0]).count() == 3 {
            assert_eq!(two.at([1.; 3]).unwrap()[0], 1.);
        }
    }
}

#[test]
fn physical_scaling_preserves_radial_and_rotational_fields_near_zero() {
    let grid = Lattice::new([1; 3]).unwrap();
    let mut meter = meter();
    for h in [2_f32.powi(-60), 1., 2_f32.powi(60)] {
        let edges = [0., -h, 0., -h, 0., h, 0., h, 0., 0., 0., 0.];
        let faces = [0., h * h, 0., h * h, 0., h * h];
        let rotation = EdgeField::new(grid, [h; 3], &edges, &mut meter).unwrap();
        let radial = FaceField::new(grid, [h; 3], &faces, &mut meter).unwrap();
        for tet in cube() {
            let one = rotation.lift([0; 3], tet, &mut meter).unwrap();
            let two = radial.lift([0; 3], tet, &mut meter).unwrap();
            let mut interior = [0.; 3];
            for (v, weight) in tet.vertices().into_iter().zip([0.125, 0.25, 0.5, 0.125]) {
                for (x, high) in interior.iter_mut().zip(v) {
                    if high {
                        *x += weight;
                    }
                }
            }
            for p in [interior, [f64::MIN_POSITIVE; 3], [f64::from_bits(1); 3]] {
                assert_eq!(one.at(p).unwrap(), [-p[1], p[0], 0.]);
                assert_eq!(two.at(p).unwrap(), p);
            }
        }
    }
}

#[test]
fn large_opposite_fluxes_cannot_hide_a_unit_residual() {
    let mut meter = meter();
    let grid = Lattice::new([1; 3]).unwrap();
    let b = FaceField::new(
        grid,
        [1.; 3],
        &[0., f32::MAX, 0., 1., f32::MAX, 0.],
        &mut meter,
    )
    .unwrap();
    for tet in cube() {
        let two = b.lift([0; 3], tet, &mut meter).unwrap();
        assert_eq!(
            *two.net_flux().sixfold(),
            ExactSum64::from_f64(1.0).unwrap()
        );
    }
}

#[test]
fn shape_and_budget_refusals_precede_the_corresponding_work() {
    let grid = Lattice::new([1; 3]).unwrap();
    let mut resources = WorkMeter::new(WorkBudget::new(9, 2, 3));
    assert!(matches!(
        FaceField::new(grid, [1.; 3], &[0.; 5], &mut resources),
        Err(GeometryError::SampleCount {
            expected: 6,
            actual: 5
        })
    ));
    assert!(matches!(
        EdgeField::new(grid, [1., 0., 1.], &[0.; 12], &mut resources),
        Err(GeometryError::Spacing(Axis::Y))
    ));
    assert_eq!(resources.used(), WorkUsage::ZERO);
    let field = FaceField::new(grid, [1.; 3], &[0.; 6], &mut resources).unwrap();
    let before = resources.used();
    assert!(matches!(
        field.lift([0, 1, 0], cube()[0], &mut resources),
        Err(GeometryError::Cell(_))
    ));
    assert!(matches!(
        field.lift([0; 3], cube()[0], &mut resources),
        Err(GeometryError::Budget(_))
    ));
    assert_eq!(resources.used(), before);
    assert!(matches!(
        EdgeField::new(grid, [1.; 3], &[f32::NAN; 12], &mut resources),
        Err(GeometryError::NonFinite { at: 0 })
    ));
    assert_eq!(resources.remaining().read_words, 0);
}

#[test]
fn constructors_and_lifts_admit_exactly_the_documented_work() {
    let grid = Lattice::new([1; 3]).unwrap();
    let tet = cube()[0];
    let e = EdgeField::new(grid, [1.; 3], &[0.; 12], &mut meter()).unwrap();
    let b = FaceField::new(grid, [1.; 3], &[0.; 6], &mut meter()).unwrap();
    fn check(
        reads: u64,
        actions: u64,
        operation: impl Fn(&mut WorkMeter) -> Result<(), GeometryError>,
    ) {
        let mut exact = WorkMeter::new(WorkBudget::new(reads, 1, actions));
        operation(&mut exact).unwrap();
        assert_eq!(exact.remaining(), WorkUsage::ZERO);
        let mut budgets = vec![(reads - 1, 1, actions), (reads, 0, actions)];
        if actions > 0 {
            budgets.push((reads, 1, actions - 1));
        }
        for (r, n, a) in budgets {
            let mut short = WorkMeter::new(WorkBudget::new(r, n, a));
            assert!(matches!(
                operation(&mut short),
                Err(GeometryError::Budget(_))
            ));
            assert_eq!(short.used(), WorkUsage::ZERO);
        }
    }
    check(6, 0, |m| {
        EdgeField::new(grid, [1.; 3], &[0.; 12], m).map(drop)
    });
    check(3, 0, |m| {
        FaceField::new(grid, [1.; 3], &[0.; 6], m).map(drop)
    });
    check(12, 6, |m| e.lift([0; 3], tet, m).map(drop));
    check(6, 4, |m| b.lift([0; 3], tet, m).map(drop));
}

fn edge_index(axis: usize, [x, y, z]: [usize; 3]) -> usize {
    match axis {
        0 => y + 2 * z,
        1 => 4 + x + 2 * z,
        _ => 8 + x + 2 * y,
    }
}

fn curl(samples: [f32; 12]) -> [f32; 6] {
    core::array::from_fn(|i| {
        let normal = i / 2;
        let (s, t) = ((normal + 1) % 3, (normal + 2) % 3);
        let mut p = [0; 3];
        p[normal] = i % 2;
        let mut right = p;
        right[s] = 1;
        let mut top = p;
        top[t] = 1;
        samples[edge_index(s, p)] + samples[edge_index(t, right)]
            - samples[edge_index(s, top)]
            - samples[edge_index(t, p)]
    })
}

proptest! {
    #[test]
    fn exterior_derivative_commutes_with_the_lift(raw in any::<[i16;12]>()) {
        let samples = raw.map(f32::from);
        let flux = curl(samples);
        let grid = Lattice::new([1;3]).unwrap();
        let mut meter = meter();
        let e = EdgeField::new(grid,[1.;3],&samples,&mut meter).unwrap();
        let b = FaceField::new(grid,[1.;3],&flux,&mut meter).unwrap();
        for tet in cube() {
            let one = e.lift([0;3], tet, &mut meter).unwrap();
            let two = b.lift([0;3], tet, &mut meter).unwrap();
            prop_assert!(two.net_flux().sixfold().is_zero());
            prop_assert_eq!(two.at([0.;3]), two.at([1.;3]));
            let vertices = tet.vertices();
            for ([a,b,c], flux) in tet.boundary().into_iter().zip(two.fluxes()) {
                let mut sum = ExactSum64::ZERO;
                for (p,q) in [(a,b), (b,c), (c,a)] {
                    for ([i,j], weight) in WhitneyOne::EDGES.into_iter().zip(one.circulations()) {
                        if (vertices[i],vertices[j]) == (p,q) {
                            sum.add_exact(weight.sixfold()).unwrap();
                        } else if (vertices[i],vertices[j]) == (q,p) {
                            sum.sub_exact(weight.sixfold()).unwrap();
                        }
                    }
                }
                prop_assert_eq!(&sum, flux.sixfold());
            }
        }
    }

    #[test]
    fn open_and_closed_cells_share_normal_flux_and_each_simplex_gets_one_sixth(
        raw in any::<[i16;11]>(),
    ) {
        let samples = raw.map(f32::from);
        let grid = Lattice::new([2,1,1]).unwrap();
        let mut meter = meter();
        let field = FaceField::new(grid,[1.;3],&samples,&mut meter).unwrap();
        let mut faces = BTreeMap::<[u32;3], (usize, ExactSum64)>::new();
        for x in 0..2 {
            let mut balance = ExactSum64::ZERO;
            for (lo,hi) in [(0,1), (3,5), (7,9)] {
                balance.add(samples[x+hi].into()).unwrap();
                balance.sub(samples[x+lo].into()).unwrap();
            }
            for tet in cube() {
                let two = field.lift([x as u32,0,0], tet, &mut meter).unwrap();
                prop_assert_eq!(&balance, two.net_flux().sixfold());
                for (face, flux) in tet.boundary().into_iter().zip(two.fluxes()) {
                    let mut key = face.map(|v| {
                        let [s,t,u] = v.map(u32::from);
                        grid.vertex([x as u32+s,t,u]).unwrap()
                    });
                    key.sort_unstable();
                    let (count, sum) = faces.entry(key).or_default();
                    *count += 1;
                    sum.add_exact(flux.sixfold()).unwrap();
                }
            }
        }
        let mut internal = 0;
        for (count,sum) in faces.values() {
            if *count == 2 {
                internal += 1;
                prop_assert!(sum.is_zero());
            } else {
                prop_assert_eq!(*count,1);
            }
        }
        prop_assert_eq!(internal,14);
    }
}
