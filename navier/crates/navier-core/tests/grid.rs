use navier_core::{Axis, Boundary, Grid2, GridError, GridLimits};

const LIMITS: GridLimits = GridLimits {
    cells: 16_384,
    faces: 32_768,
};

fn grid(shape: [usize; 2], boundary: [Boundary; 2]) -> Grid2 {
    Grid2::new(shape, shape.map(|n| n as f64), boundary, LIMITS).unwrap()
}

#[test]
fn geometry_refuses_invalid_dimensions_limits_and_unrepresentable_measures() {
    let closed = [Boundary::Insulated; 2];
    for shape in [[0, 1], [usize::MAX, 2]] {
        assert_eq!(
            Grid2::new(shape, [1.0; 2], closed, LIMITS).unwrap_err(),
            GridError::Dimensions
        );
    }
    assert_eq!(
        Grid2::new([2, 3], [1.0; 2], [Boundary::Periodic; 2], LIMITS).unwrap_err(),
        GridError::Dimensions
    );
    assert_eq!(
        Grid2::new(
            [4, 4],
            [1.0; 2],
            closed,
            GridLimits {
                cells: 15,
                faces: 24
            }
        )
        .unwrap_err(),
        GridError::Cells {
            requested: 16,
            limit: 15
        }
    );
    assert_eq!(
        Grid2::new(
            [4, 4],
            [1.0; 2],
            closed,
            GridLimits {
                cells: 16,
                faces: 23
            }
        )
        .unwrap_err(),
        GridError::Faces {
            requested: 24,
            limit: 23
        }
    );
    for length in [0.0, -1.0, f64::INFINITY, f64::NAN, f64::from_bits(1)] {
        assert_eq!(
            Grid2::new([4, 4], [length, 1.0], closed, LIMITS).unwrap_err(),
            GridError::Spacing { axis: Axis::X }
        );
    }
    for lengths in [[f64::MAX; 2], [f64::MIN_POSITIVE; 2]] {
        assert_eq!(
            Grid2::new([1, 1], lengths, closed, LIMITS).unwrap_err(),
            GridError::Area
        );
    }
    let singleton = grid([1, 1], closed);
    assert_eq!(singleton.face_count(), 0);
    assert_eq!(singleton.faces().count(), 0);
}
