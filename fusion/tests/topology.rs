//! Independent integral orientation, incidence and work checks.
use fusion::geom::{Axis, GeometryError, Lattice, MAX_TETRAHEDRA, MAX_VERTICES, cube, square};
use hce::{WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;
use std::collections::{BTreeMap, BTreeSet};

const AXES: [Axis; 3] = [Axis::X, Axis::Y, Axis::Z];

fn det(points: [[u32; 3]; 4]) -> i64 {
    let [p, a, b, c] = points.map(|v| v.map(i64::from));
    let [x, y, z] = [a, b, c].map(|q| [q[0] - p[0], q[1] - p[1], q[2] - p[2]]);
    x[0] * (y[1] * z[2] - z[1] * y[2])
        + x[1] * (y[2] * z[0] - z[2] * y[0])
        + x[2] * (y[0] * z[1] - z[0] * y[1])
}

fn signed(mut face: [u32; 3]) -> ([u32; 3], i32) {
    let [a, b, c] = face;
    let odd = (a > b) ^ (a > c) ^ (b > c);
    face.sort_unstable();
    (face, if odd { -1 } else { 1 })
}

fn boundary([a, b, c, d]: [u32; 4]) -> [[u32; 3]; 4] {
    [[b, c, d], [a, d, c], [a, b, d], [a, c, b]]
}

fn vertex([x, y, z]: [bool; 3]) -> u32 {
    u32::from(x) + 2 * u32::from(y) + 4 * u32::from(z)
}

#[test]
fn cofaces_are_outward_and_cancel_to_the_six_cube_maps() {
    let mut chain = BTreeMap::<_, i32>::new();
    for tet in cube() {
        let p = tet.vertices();
        assert_eq!(det(p.map(|v| v.map(u32::from))), 1);
        let faces = tet.boundary().map(|face| signed(face.map(vertex)));
        assert_eq!(faces, boundary(p.map(vertex)).map(signed));
        for (key, sign) in faces {
            *chain.entry(key).or_default() += sign;
        }
    }
    assert_eq!(chain.len(), 18);
    chain.retain(|_, coefficient| *coefficient != 0);
    assert_eq!(chain.len(), 12);
    for axis in AXES {
        for upper in [false, true] {
            let map = axis.face(upper);
            let mut expected = square().map(|tri| tri.map(|v| map.apply(v)));
            if !upper {
                for face in &mut expected {
                    face.swap(1, 2);
                }
            }
            assert_eq!(axis.boundary(upper), expected);
            for face in expected {
                let (key, sign) = signed(face.map(vertex));
                assert_eq!(chain.remove(&key), Some(sign));
            }
        }
    }
    assert!(chain.is_empty());
}

fn check_grid(extents: [u32; 3]) {
    let grid = Lattice::new(extents).unwrap();
    let mut meter = WorkMeter::new(WorkBudget::UNBOUNDED);
    let tets = grid.tetrahedra().run((), &mut meter).unwrap();
    let mut vertices = BTreeSet::new();
    let mut edges = BTreeSet::new();
    let mut facets = BTreeMap::<_, (i32, i32)>::new();
    for &tet in &tets {
        assert_eq!(det(tet.map(|i| grid.position(i).unwrap())), 1);
        vertices.extend(tet);
        for face in boundary(tet) {
            let (key, sign) = signed(face);
            let [a, b, c] = key;
            edges.extend([[a, b], [a, c], [b, c]]);
            let (count, sum) = facets.entry(key).or_default();
            *count += 1;
            *sum += sign;
        }
    }
    assert_eq!(vertices.len(), grid.vertices() as usize);
    assert_eq!(tets.len(), 6 * grid.cells() as usize);
    assert_eq!(vertices.len() + facets.len(), 1 + edges.len() + tets.len());
    for axis in AXES {
        let end = extents[axis.index()];
        for i in 0..=end {
            let plane = grid.plane(axis, i).unwrap();
            let triangles = plane.triangles().run((), &mut meter).unwrap();
            let [s, t] = plane.extents();
            assert_eq!(triangles.len(), 2 * s as usize * t as usize);
            assert_eq!(plane.vertex([s + 1, t]), None);
            for triangle in triangles {
                assert!(
                    triangle
                        .iter()
                        .all(|&v| grid.position(v).unwrap()[axis.index()] == i)
                );
                let (key, sign) = signed(triangle);
                if i == 0 || i == end {
                    assert_eq!(
                        facets.remove(&key),
                        Some((1, if i == 0 { -sign } else { sign }))
                    );
                } else {
                    assert_eq!(facets.get(&key), Some(&(2, 0)));
                }
            }
        }
        assert_eq!(
            grid.plane(axis, end + 1),
            Err(GeometryError::Plane {
                axis,
                index: end + 1
            })
        );
    }
    assert!(facets.values().all(|&pair| pair == (2, 0)));
}

#[test]
fn every_small_box_has_unit_euler_characteristic_and_matching_slices() {
    for x in 1..=3 {
        for y in 1..=3 {
            for z in 1..=3 {
                check_grid([x, y, z]);
            }
        }
    }
}

#[test]
fn caps_are_inclusive_and_arithmetic_never_wraps() {
    let long = Lattice::new([MAX_VERTICES / 4 - 1, 1, 1]).unwrap();
    assert_eq!(long.vertices(), MAX_VERTICES);
    assert_eq!(
        Lattice::new([MAX_VERTICES / 4, 1, 1]),
        Err(GeometryError::Vertices)
    );
    assert_eq!(Lattice::new([u32::MAX, 1, 1]), Err(GeometryError::Vertices));
    assert_eq!(Lattice::new([1, 0, 1]), Err(GeometryError::Empty(Axis::Y)));
    assert_eq!(Lattice::new([72; 3]), Err(GeometryError::Tetrahedra));
}

proptest! {
    #[test]
    fn admission_matches_widened_counts(
        dims in proptest::array::uniform3(prop_oneof![0..100u32, 0..1024u32, any::<u32>()]),
    ) {
        let corners: u128 = dims.map(|n| u128::from(n) + 1).iter().product();
        let cells: u128 = dims.map(u128::from).iter().product();
        let valid = cells > 0 && corners <= u128::from(MAX_VERTICES) && 6 * cells <= u128::from(MAX_TETRAHEDRA);
        prop_assert_eq!(Lattice::new(dims).is_ok(), valid);
    }

    #[test]
    fn numbering_round_trips_and_work_is_reserved_atomically(
        extents in proptest::array::uniform3(1..8u32),
        seed in any::<u32>(),
    ) {
        let grid = Lattice::new(extents).unwrap();
        let index = seed % grid.vertices();
        prop_assert_eq!(grid.vertex(grid.position(index).unwrap()), Some(index));
        prop_assert_eq!(grid.position(grid.vertices()), None);
        let n = u64::from(grid.cells());
        for (rounds, actions) in [(n - 1, 6 * n), (n, 6 * n - 1)] {
            let mut short = WorkMeter::new(WorkBudget::new(0, rounds, actions));
            let result = grid.tetrahedra().run((), &mut short);
            prop_assert!(matches!(result, Err(GeometryError::Budget(_))));
            prop_assert_eq!(short.used(), WorkUsage::ZERO);
        }
        let mut exact = WorkMeter::new(WorkBudget::new(0, n, 6 * n));
        let tets = grid.tetrahedra().run((), &mut exact).unwrap();
        prop_assert_eq!(tets.len() as u64, 6 * n);
        prop_assert_eq!(exact.remaining(), WorkUsage::ZERO);
    }

    #[test]
    fn slice_reservations_count_squares_and_triangles_independently(
        extents in proptest::array::uniform3(1..8u32),
        direction in 0..3usize,
    ) {
        let grid = Lattice::new(extents).unwrap();
        let plane = grid.plane(AXES[direction], extents[direction]).unwrap();
        let n = u64::from(grid.cells() / extents[direction]);
        for (rounds, actions) in [(n - 1, 2 * n), (n, 2 * n - 1)] {
            let mut short = WorkMeter::new(WorkBudget::new(0, rounds, actions));
            let result = plane.triangles().run((), &mut short);
            prop_assert!(matches!(result, Err(GeometryError::Budget(_))));
            prop_assert_eq!(short.used(), WorkUsage::ZERO);
        }
        let mut exact = WorkMeter::new(WorkBudget::new(0, n, 2 * n));
        let triangles = plane.triangles().run((), &mut exact).unwrap();
        prop_assert_eq!(triangles.len() as u64, 2 * n);
        prop_assert_eq!(exact.remaining(), WorkUsage::ZERO);
    }
}
