use std::collections::BTreeSet;

use navier::cartesian::{Axis3, Grid3, Grid3Error, GridLimits};
use proptest::prelude::*;

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];
const LIMITS: GridLimits = GridLimits {
    cells: 4096,
    faces: 12_288,
};
const UNLIMITED: GridLimits = GridLimits {
    cells: usize::MAX,
    faces: usize::MAX,
};

/// An independent coordinate table: position lookup supplies reference indices.
fn coordinates(shape: [usize; 3]) -> Vec<[usize; 3]> {
    let mut result = Vec::new();
    for z in 0..shape[2] {
        for y in 0..shape[1] {
            for x in 0..shape[0] {
                result.push([x, y, z]);
            }
        }
    }
    result
}

#[test]
fn cells_and_component_faces_match_independent_anisotropic_coordinate_tables() {
    for (shape, spacing) in [([3, 4, 5], [2.0, 0.25, 3.0]), ([4, 3, 6], [3.0, 0.5, 2.0])] {
        let lengths = std::array::from_fn(|i| shape[i] as f64 * spacing[i]);
        let grid = Grid3::new(shape, lengths, LIMITS).unwrap();
        let reference = coordinates(shape);
        let count = reference.len();
        assert_eq!(grid.shape(), shape);
        assert_eq!(grid.lengths(), lengths);
        assert_eq!(grid.spacing(), spacing);
        assert_eq!(grid.cell_volume(), spacing.into_iter().product::<f64>());
        assert_eq!(grid.cells(), count);
        assert_eq!(grid.face_count(), 3 * count);

        for (cell, &point) in reference.iter().enumerate() {
            assert_eq!(grid.cell_index(point), Some(cell));
            assert_eq!(grid.coordinates(cell), Some(point));
            let expected_center = std::array::from_fn(|i| (point[i] as f64 + 0.5) * spacing[i]);
            assert_eq!(grid.cell_center(cell), Some(expected_center));
        }

        let faces: Vec<_> = grid.faces().collect();
        let mut unique = BTreeSet::new();
        for (component, axis) in AXES.into_iter().enumerate() {
            assert_eq!(axis.index(), component);
            let mut seams = 0;
            for (tail, &point) in reference.iter().enumerate() {
                let mut next = point;
                next[component] = (next[component] + 1) % shape[component];
                let head = reference.iter().position(|&p| p == next).unwrap();
                let index = component * count + tail;
                let face = faces[index];
                assert_eq!(face.axis(), axis);
                assert_eq!(face.tail(), tail);
                assert_eq!(face.head(), head);
                assert_eq!(grid.face_index(tail, axis), Some(index));
                assert_eq!(grid.neighbor(tail, axis, true), Some(head));
                assert_eq!(grid.neighbor(head, axis, false), Some(tail));
                assert_ne!(tail, head);
                assert!(unique.insert((tail.min(head), tail.max(head))));

                let seam = point[component] + 1 == shape[component];
                seams += usize::from(seam);
                let mut center = std::array::from_fn(|i| (point[i] as f64 + 0.5) * spacing[i]);
                center[component] = if seam {
                    lengths[component]
                } else {
                    (point[component] + 1) as f64 * spacing[component]
                };
                assert_eq!(grid.face_center(tail, axis), Some(center));
            }
            assert_eq!(seams, count / shape[component]);
        }
        assert_eq!(unique.len(), grid.face_count());
        assert_eq!(grid.faces().len(), grid.face_count());
        assert_eq!(grid.faces().next_back(), faces.last().copied());
    }
}

#[test]
fn invalid_cell_and_coordinate_queries_are_absent() {
    let grid = Grid3::new([3, 4, 5], [1.0, 2.0, 3.0], LIMITS).unwrap();
    for cell in [grid.cells(), usize::MAX] {
        assert_eq!(grid.coordinates(cell), None);
        assert_eq!(grid.cell_center(cell), None);
        for axis in AXES {
            assert_eq!(grid.neighbor(cell, axis, true), None);
            assert_eq!(grid.neighbor(cell, axis, false), None);
            assert_eq!(grid.face_index(cell, axis), None);
            assert_eq!(grid.face_center(cell, axis), None);
        }
    }
    for component in 0..3 {
        for value in [grid.shape()[component], usize::MAX] {
            let mut point = [0; 3];
            point[component] = value;
            assert_eq!(grid.cell_index(point), None);
        }
    }
}

#[test]
fn admission_refuses_invalid_and_overflowing_dimensions() {
    for component in 0..3 {
        for count in [0, 1, 2, usize::MAX] {
            let mut shape = [3; 3];
            shape[component] = count;
            assert_eq!(
                Grid3::new(shape, [1.0; 3], UNLIMITED).unwrap_err(),
                Grid3Error::Dimensions
            );
        }
    }
    // Each axis converts exactly to f64, but their checked product overflows.
    let large = 1_usize << usize::BITS.div_ceil(2);
    assert_eq!(
        Grid3::new([large, large, 3], [1.0; 3], UNLIMITED).unwrap_err(),
        Grid3Error::Dimensions
    );
    // N = 2^(word bits - 1) fits; the three face blocks do not.
    let exponent = (usize::BITS - 1) / 3;
    let face_overflow = [
        1_usize << exponent,
        1_usize << exponent,
        1_usize << (usize::BITS - 1 - 2 * exponent),
    ];
    assert_eq!(
        Grid3::new(face_overflow, [1.0; 3], UNLIMITED).unwrap_err(),
        Grid3Error::Dimensions
    );
    if usize::BITS > 53 {
        let inexact_count = usize::try_from((1_u128 << 53) + 1).unwrap();
        for axis in AXES {
            let mut shape = [3; 3];
            shape[axis.index()] = inexact_count;
            assert_eq!(
                Grid3::new(shape, [1.0; 3], UNLIMITED).unwrap_err(),
                Grid3Error::Dimensions
            );
        }
    }
}

#[test]
fn exact_axis_count_boundary_is_inclusive_on_every_axis() {
    if usize::BITS <= 53 {
        return;
    }
    let exact_count = usize::try_from(1_u128 << 53).unwrap();
    for axis in AXES {
        let mut shape = [3; 3];
        shape[axis.index()] = exact_count;
        let grid = Grid3::new(shape, [1.0; 3], UNLIMITED).unwrap();
        assert_eq!(grid.shape(), shape);
        assert_eq!(grid.cells() as u128, 9_u128 * (1_u128 << 53));
        assert_eq!(grid.face_count() as u128, 27_u128 * (1_u128 << 53));
    }
}

#[test]
fn cell_and_face_storage_limits_are_distinct_and_inclusive() {
    let shape = [3, 4, 5];
    let limits = GridLimits {
        cells: 60,
        faces: 180,
    };
    assert!(Grid3::new(shape, [1.0; 3], limits).is_ok());
    assert_eq!(
        Grid3::new(
            shape,
            [1.0; 3],
            GridLimits {
                cells: 59,
                ..limits
            }
        )
        .unwrap_err(),
        Grid3Error::Cells {
            requested: 60,
            limit: 59
        }
    );
    assert_eq!(
        Grid3::new(
            shape,
            [1.0; 3],
            GridLimits {
                faces: 179,
                ..limits
            }
        )
        .unwrap_err(),
        Grid3Error::Faces {
            requested: 180,
            limit: 179
        }
    );
}

#[test]
fn length_spacing_and_volume_refusals_identify_the_geometry_failure() {
    for axis in AXES {
        for invalid in [0.0, -0.0, -1.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
            let mut lengths = [3.0; 3];
            lengths[axis.index()] = invalid;
            assert_eq!(
                Grid3::new([3; 3], lengths, LIMITS).unwrap_err(),
                Grid3Error::Length { axis }
            );
        }
        let mut lengths = [3.0; 3];
        lengths[axis.index()] = f64::from_bits(1);
        assert_eq!(
            Grid3::new([3; 3], lengths, LIMITS).unwrap_err(),
            Grid3Error::Spacing { axis }
        );
    }
    for lengths in [[f64::MAX; 3], [f64::MIN_POSITIVE; 3]] {
        assert_eq!(
            Grid3::new([3; 3], lengths, LIMITS).unwrap_err(),
            Grid3Error::Volume
        );
    }
}

#[test]
fn x_spacing_refusal_precedes_an_invalid_y_length() {
    let lengths = [f64::from_bits(1), 0.0, 3.0];
    assert_eq!(
        Grid3::new([3; 3], lengths, LIMITS).unwrap_err(),
        Grid3Error::Spacing { axis: Axis3::X }
    );
}

#[test]
fn three_cells_and_length_three_on_each_axis_return_exact_unit_geometry() {
    let grid = Grid3::new([3; 3], [3.0; 3], LIMITS).unwrap();
    assert_eq!(grid.spacing().map(f64::to_bits), [1.0_f64.to_bits(); 3]);
    assert_eq!(grid.cell_volume().to_bits(), 1.0_f64.to_bits());
}

#[test]
fn volume_preserves_representable_results_despite_intermediate_range_loss() {
    for (lengths, expected) in [
        ([3e200, 3e200, 3e-200], 1e200),
        ([3e-200, 3e-200, 3e200], 1e-200),
    ] {
        let grid = Grid3::new([3; 3], lengths, LIMITS).unwrap();
        assert!((grid.cell_volume() / expected - 1.0).abs() < 2e-15);
        let first_product = grid.spacing()[0] * grid.spacing()[1];
        assert!(first_product == 0.0 || !first_product.is_finite());
    }
    // The volume and spacings can be representable even at subnormal spacing.
    let grid = Grid3::new([3; 3], [f64::from_bits(3), 3e154, 3e154], LIMITS).unwrap();
    assert_eq!(grid.spacing()[0], f64::from_bits(1));
    assert!(grid.cell_volume().is_finite() && grid.cell_volume() > 0.0);
}

#[test]
fn domain_coordinates_remain_finite_and_seams_preserve_original_lengths() {
    let lengths = [f64::MAX, 3e-150, 3e-150];
    let grid = Grid3::new([3; 3], lengths, LIMITS).unwrap();
    for cell in 0..grid.cells() {
        let point = grid.coordinates(cell).unwrap();
        for center in std::iter::once(grid.cell_center(cell).unwrap())
            .chain(AXES.map(|axis| grid.face_center(cell, axis).unwrap()))
        {
            for i in 0..3 {
                assert!(center[i].is_finite() && (0.0..=lengths[i]).contains(&center[i]));
            }
        }
        for axis in AXES {
            let i = axis.index();
            if point[i] + 1 == grid.shape()[i] {
                assert_eq!(
                    grid.face_center(cell, axis).unwrap()[i].to_bits(),
                    lengths[i].to_bits()
                );
            }
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn periodic_indexing_and_neighbors_round_trip(
        shape in prop::array::uniform3(3_usize..12),
        raw_point in prop::array::uniform3(any::<usize>()),
    ) {
        let point = std::array::from_fn(|i| raw_point[i] % shape[i]);
        let lengths = std::array::from_fn(|i| shape[i] as f64 * [2.0, 3.0, 5.0][i]);
        let grid = Grid3::new(shape, lengths, LIMITS).unwrap();
        let cell = point[0] + shape[0] * (point[1] + shape[1] * point[2]);
        prop_assert_eq!(grid.cell_index(point), Some(cell));
        prop_assert_eq!(grid.coordinates(cell), Some(point));
        for (i, axis) in AXES.into_iter().enumerate() {
            let mut next = point;
            next[i] = (next[i] + 1) % shape[i];
            let next_cell = next[0] + shape[0] * (next[1] + shape[1] * next[2]);
            let mut previous = point;
            previous[i] = (previous[i] + shape[i] - 1) % shape[i];
            let previous_cell = previous[0] + shape[0] * (previous[1] + shape[1] * previous[2]);
            prop_assert_eq!(grid.neighbor(cell, axis, true), Some(next_cell));
            prop_assert_eq!(grid.neighbor(cell, axis, false), Some(previous_cell));
            prop_assert_eq!(grid.neighbor(next_cell, axis, false), Some(cell));
            prop_assert_eq!(grid.neighbor(previous_cell, axis, true), Some(cell));

            let mut traveled = cell;
            for _ in 0..shape[i] {
                traveled = grid.neighbor(traveled, axis, true).unwrap();
            }
            prop_assert_eq!(traveled, cell);
            let index = i * grid.cells() + cell;
            prop_assert_eq!(grid.face_index(cell, axis), Some(index));
            let face = grid.faces().nth(index).unwrap();
            prop_assert_eq!(face.axis(), axis);
            prop_assert_eq!(face.tail(), cell);
            prop_assert_eq!(face.head(), next_cell);
        }
    }
}
