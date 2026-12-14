use super::{Axis3, CenteredBoundary3 as Boundary, ChannelLayout3, ChannelSide3};
use proptest::prelude::*;

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

fn encoded(shape: [usize; 3], component: Axis3, [x, y, z]: [usize; 3]) -> usize {
    let [nx, ny, nz] = shape;
    match component {
        Axis3::X => x + nx * (y + ny * z),
        Axis3::Y => nx * ny * nz + x + nx * (y + (ny - 1) * z),
        Axis3::Z => nx * (2 * ny - 1) * nz + x + nx * (y + ny * z),
    }
}

fn expected(
    shape: [usize; 3],
    component: Axis3,
    coordinates: [usize; 3],
    direction: Axis3,
    forward: bool,
) -> Boundary {
    let rows = shape[1] - usize::from(component == Axis3::Y);
    let y = coordinates[1];
    let face = encoded(shape, component, coordinates);
    if direction == Axis3::Y && ((!forward && y == 0) || (forward && y + 1 == rows)) {
        let side = if forward {
            ChannelSide3::Upper
        } else {
            ChannelSide3::Lower
        };
        return if component == Axis3::Y {
            Boundary::NormalCut { side, face }
        } else {
            Boundary::ClosedTangentialWall { side }
        };
    }
    let mut minus_coordinates = coordinates;
    if !forward {
        let axis = direction.index();
        minus_coordinates[axis] = (coordinates[axis] + shape[axis] - 1) % shape[axis];
    }
    let mut plus_coordinates = minus_coordinates;
    let axis = direction.index();
    plus_coordinates[axis] = (minus_coordinates[axis] + 1) % shape[axis];
    let mut head_coordinates = minus_coordinates;
    let axis = component.index();
    head_coordinates[axis] = (minus_coordinates[axis] + 1) % shape[axis];
    Boundary::Interior {
        minus: encoded(shape, component, minus_coordinates),
        plus: encoded(shape, component, plus_coordinates),
        advector_minus: encoded(shape, direction, minus_coordinates),
        advector_plus: encoded(shape, direction, head_coordinates),
    }
}

fn check_shape(shape: [usize; 3]) {
    let layout = ChannelLayout3::new(shape).unwrap();
    let mut transfers = 0;
    for component in AXES {
        for z in 0..shape[2] {
            for y in 0..shape[1] - usize::from(component == Axis3::Y) {
                for x in 0..shape[0] {
                    let coordinates = [x, y, z];
                    let face = encoded(shape, component, coordinates);
                    for direction in AXES {
                        for forward in [false, true] {
                            let query = layout.centered_boundary(face, direction, forward).unwrap();
                            assert_eq!(
                                query,
                                expected(shape, component, coordinates, direction, forward)
                            );
                            match query {
                                Boundary::Interior {
                                    minus,
                                    plus,
                                    advector_minus,
                                    advector_plus,
                                } => {
                                    for index in [minus, plus, advector_minus, advector_plus] {
                                        assert!(index < layout.face_count());
                                    }
                                    assert_eq!(layout.face(minus).unwrap().axis(), component);
                                    assert_eq!(layout.face(plus).unwrap().axis(), component);
                                    assert_eq!(
                                        layout.face(advector_minus).unwrap().axis(),
                                        direction
                                    );
                                    assert_eq!(
                                        layout.face(advector_plus).unwrap().axis(),
                                        direction
                                    );
                                    let opposite = if forward { plus } else { minus };
                                    assert_eq!(
                                        layout.centered_boundary(opposite, direction, !forward),
                                        Some(query)
                                    );
                                    if forward {
                                        transfers += 1;
                                    }
                                }
                                Boundary::NormalCut { .. } => transfers += 1,
                                Boundary::ClosedTangentialWall { .. } => {}
                            }
                        }
                    }
                }
            }
        }
    }
    let horizontal = shape[0] * shape[2];
    assert_eq!(
        transfers,
        if shape[1] == 1 {
            2 * layout.face_count()
        } else {
            3 * layout.face_count() - horizontal
        }
    );
    for face in [layout.face_count(), usize::MAX] {
        for axis in AXES {
            for forward in [false, true] {
                assert_eq!(layout.centered_boundary(face, axis, forward), None);
            }
        }
    }
}

#[test]
fn all_nine_pairs_seams_thin_rows_and_transfer_counts_match_coordinate_oracle() {
    for shape in [[3, 1, 4], [3, 2, 4], [3, 3, 4], [3, 5, 4], [5, 4, 3]] {
        check_shape(shape);
    }
}

#[test]
fn periodic_orientation_and_coincident_normal_cuts_are_explicit() {
    let layout = ChannelLayout3::new([3, 2, 4]).unwrap();
    let last = encoded([3, 2, 4], Axis3::X, [2, 0, 0]);
    assert!(matches!(
        layout.centered_boundary(last, Axis3::X, true),
        Some(Boundary::Interior {
            minus: 2,
            plus: 0,
            ..
        })
    ));
    let face = layout.cells();
    assert_eq!(
        layout.centered_boundary(face, Axis3::Y, false),
        Some(Boundary::NormalCut {
            side: ChannelSide3::Lower,
            face
        })
    );
    assert_eq!(
        layout.centered_boundary(face, Axis3::Y, true),
        Some(Boundary::NormalCut {
            side: ChannelSide3::Upper,
            face
        })
    );
    let one = ChannelLayout3::new([3, 1, 4]).unwrap();
    for face in 0..one.face_count() {
        assert_eq!(
            one.centered_boundary(face, Axis3::Y, false),
            Some(Boundary::ClosedTangentialWall {
                side: ChannelSide3::Lower
            })
        );
        assert_eq!(
            one.centered_boundary(face, Axis3::Y, true),
            Some(Boundary::ClosedTangentialWall {
                side: ChannelSide3::Upper
            })
        );
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]
    #[test]
    fn small_compact_layouts_match_independent_oriented_coordinates(nx in 3usize..7, ny in 1usize..7, nz in 3usize..7) {
        check_shape([nx,ny,nz]);
    }
}
