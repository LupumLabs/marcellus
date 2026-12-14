use super::{Axis3, ChannelLayout3, WallCoefficient3};

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

#[test]
fn admission_checks_actual_compact_counts_and_all_axis_bounds() {
    for shape in [[3, 0, 4], [2, 1, 4], [3, 1, 2], [usize::MAX, 1, 3]] {
        assert!(ChannelLayout3::new(shape).is_none(), "{shape:?}");
    }
    for ny in [1, 2, 3, 5] {
        let layout = ChannelLayout3::new([3, ny, 4]).unwrap();
        assert_eq!(layout.shape(), [3, ny, 4]);
        assert_eq!(layout.cells(), 12 * ny);
        assert_eq!(layout.normal_faces(), 12 * (ny - 1));
        assert_eq!(layout.face_count(), 12 * (3 * ny - 1));
    }
    #[cfg(target_pointer_width = "64")]
    {
        let layout = ChannelLayout3::new([1 << 52, 1, 1536]).unwrap();
        assert!(layout.cells().checked_mul(3).is_none());
        assert_eq!(layout.face_count(), 2 * layout.cells());
        assert_eq!(layout.normal_faces(), 0);
        assert!(ChannelLayout3::new([1 << 53, 1, 1536]).is_none());
        assert!(ChannelLayout3::new([(1 << 53) + 1, 1, 3]).is_none());
    }
}

#[test]
fn all_cells_and_faces_round_trip_including_empty_normal_block() {
    for shape in [[3, 1, 4], [3, 2, 4], [3, 4, 5], [5, 3, 4]] {
        let [nx, ny, nz] = shape;
        let layout = ChannelLayout3::new(shape).unwrap();
        let mut visited = vec![false; layout.face_count()];
        for z in 0..nz {
            for y in 0..ny {
                for x in 0..nx {
                    let cell = x + nx * (y + ny * z);
                    assert_eq!(layout.cell_index([x, y, z]), Some(cell));
                    assert_eq!(layout.coordinates(cell), Some([x, y, z]));
                    for axis in AXES {
                        let face = layout.face_index(cell, axis);
                        if axis == Axis3::Y && y + 1 == ny {
                            assert_eq!(face, None);
                            continue;
                        }
                        let face = face.unwrap();
                        assert!(!visited[face]);
                        visited[face] = true;
                        let decoded = layout.face(face).unwrap();
                        let head = match axis {
                            Axis3::X => (x + 1) % nx + nx * (y + ny * z),
                            Axis3::Y => x + nx * (y + 1 + ny * z),
                            Axis3::Z => x + nx * (y + ny * ((z + 1) % nz)),
                        };
                        assert_eq!(decoded.axis(), axis);
                        assert_eq!(decoded.tail(), cell);
                        assert_eq!(decoded.head(), head);
                        assert_ne!(decoded.tail(), decoded.head());
                    }
                }
            }
        }
        assert!(visited.into_iter().all(|seen| seen));
        assert_eq!(layout.coordinates(layout.cells()), None);
        for coordinates in [[nx, 0, 0], [0, ny, 0], [0, 0, nz]] {
            assert_eq!(layout.cell_index(coordinates), None);
        }
        for invalid in [layout.face_count(), usize::MAX] {
            assert_eq!(layout.face(invalid), None);
            assert_eq!(layout.wall(invalid, true), None);
            assert_eq!(layout.wall(invalid, false), None);
            for axis in AXES {
                assert_eq!(layout.component_neighbor(invalid, axis, true), None);
                assert_eq!(layout.component_neighbor(invalid, axis, false), None);
            }
        }
        for axis in AXES {
            assert_eq!(layout.face_index(layout.cells(), axis), None);
        }
    }
}

#[test]
fn independent_coordinate_neighbor_and_wall_oracle_covers_every_component_direction() {
    for shape in [[3, 1, 4], [3, 2, 4], [3, 4, 5], [5, 3, 4]] {
        let [nx, ny, nz] = shape;
        let layout = ChannelLayout3::new(shape).unwrap();
        for component in AXES {
            let rows = ny - usize::from(component == Axis3::Y);
            for z in 0..nz {
                for y in 0..rows {
                    for x in 0..nx {
                        let encode = |[i, j, k]: [usize; 3]| match component {
                            Axis3::X => i + nx * (j + ny * k),
                            Axis3::Y => nx * ny * nz + i + nx * (j + (ny - 1) * k),
                            Axis3::Z => nx * (2 * ny - 1) * nz + i + nx * (j + ny * k),
                        };
                        let face = encode([x, y, z]);
                        for direction in AXES {
                            for forward in [false, true] {
                                let mut next = [x, y, z];
                                let i = direction.index();
                                let expected = if direction == Axis3::Y
                                    && ((!forward && y == 0) || (forward && y + 1 == rows))
                                {
                                    None
                                } else {
                                    let count = shape[i];
                                    next[i] = if forward {
                                        (next[i] + 1) % count
                                    } else {
                                        (next[i] + count - 1) % count
                                    };
                                    Some(encode(next))
                                };
                                assert_eq!(
                                    layout.component_neighbor(face, direction, forward),
                                    expected,
                                    "{shape:?} {component:?} {direction:?} {forward} {x},{y},{z}"
                                );
                                if let Some(neighbor) = expected {
                                    assert_eq!(
                                        layout.component_neighbor(neighbor, direction, !forward),
                                        Some(face)
                                    );
                                }
                            }
                        }
                        let coefficient = if component == Axis3::Y {
                            WallCoefficient3::One
                        } else {
                            WallCoefficient3::Two
                        };
                        assert_eq!(layout.wall(face, true), (y == 0).then_some(coefficient));
                        assert_eq!(
                            layout.wall(face, false),
                            (y + 1 == rows).then_some(coefficient)
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn coincident_walls_are_separate_for_one_and_two_rows() {
    let one = ChannelLayout3::new([3, 1, 4]).unwrap();
    assert_eq!(one.normal_faces(), 0);
    for face in 0..one.face_count() {
        assert_ne!(one.face(face).unwrap().axis(), Axis3::Y);
        assert_eq!(one.wall(face, true), Some(WallCoefficient3::Two));
        assert_eq!(one.wall(face, false), Some(WallCoefficient3::Two));
        assert_eq!(one.component_neighbor(face, Axis3::Y, false), None);
        assert_eq!(one.component_neighbor(face, Axis3::Y, true), None);
    }
    let two = ChannelLayout3::new([3, 2, 4]).unwrap();
    for face in two.cells()..two.cells() + two.normal_faces() {
        assert_eq!(two.face(face).unwrap().axis(), Axis3::Y);
        assert_eq!(two.wall(face, true), Some(WallCoefficient3::One));
        assert_eq!(two.wall(face, false), Some(WallCoefficient3::One));
        assert_eq!(two.component_neighbor(face, Axis3::Y, false), None);
        assert_eq!(two.component_neighbor(face, Axis3::Y, true), None);
    }
}
