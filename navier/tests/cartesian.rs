use std::{collections::BTreeSet, f64::consts::PI};

use minerva::metis::{PetriInvariant, PetriLimits, PetriNet, PetriTransition};
use navier::{
    NumericalError,
    cartesian::{Axis, Boundary, Diffusion2, DiffusionError, Grid2, GridError, GridLimits},
    reference::{
        operations::FiniteBinary64,
        transport::{FaceOverflow, face},
    },
};
use proptest::prelude::*;

#[path = "cartesian/rt0_episode.rs"]
mod rt0_episode;
#[path = "cartesian/rt0_mesh.rs"]
mod rt0_mesh;
#[path = "cartesian/rt0_repair.rs"]
mod rt0_repair;

const LIMITS: GridLimits = GridLimits {
    cells: 16_384,
    faces: 32_768,
};

fn grid(shape: [usize; 2], boundary: [Boundary; 2]) -> Grid2 {
    Grid2::new(shape, shape.map(|n| n as f64), boundary, LIMITS).unwrap()
}

fn dense_stencil(shape: [usize; 2], boundary: [Boundary; 2], rates: [f64; 2]) -> Vec<Vec<f64>> {
    let [nx, ny] = shape;
    let mut matrix = vec![vec![0.0; nx * ny]; nx * ny];
    for y in 0..ny {
        for x in 0..nx {
            let i = y * nx + x;
            for axis in 0..2 {
                for direction in [-1_isize, 1] {
                    let coordinate = [x, y][axis] as isize + direction;
                    let count = shape[axis] as isize;
                    if boundary[axis] == Boundary::Insulated && !(0..count).contains(&coordinate) {
                        continue;
                    }
                    let next = coordinate.rem_euclid(count) as usize;
                    let j = if axis == 0 {
                        y * nx + next
                    } else {
                        next * nx + x
                    };
                    matrix[i][j] += rates[axis];
                    matrix[i][i] -= rates[axis];
                }
            }
        }
    }
    matrix
}

fn exact_face_reference(
    operator: &Diffusion2,
    amounts: &[f64],
) -> Result<Vec<u64>, DiffusionError> {
    let finite = |word| FiniteBinary64::from_bits(word).unwrap();
    let mut values = vec![0; amounts.len()];
    for (index, f) in operator.grid().faces().enumerate() {
        let rate = finite(operator.rate(f.axis()).unwrap().to_bits());
        let update = face(
            rate,
            rate,
            finite(amounts[f.tail()].to_bits()),
            finite(amounts[f.head()].to_bits()),
            finite(values[f.tail()]),
            finite(values[f.head()]),
        )
        .map_err(|stage| DiffusionError::Face { face: index, stage })?;
        values[f.tail()] = update.left().to_bits();
        values[f.head()] = update.right().to_bits();
    }
    Ok(values)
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

#[test]
fn geometry_and_rates_avoid_spurious_intermediate_range_loss() {
    let closed = [Boundary::Insulated; 2];
    let mesh = Grid2::new([1, 1], [1e-200, 1e200], closed, LIMITS).unwrap();
    assert!((mesh.cell_area() - 1.0).abs() < 1e-15);
    let mesh = Grid2::new([3, 1], [3e-160, 1e160], closed, LIMITS).unwrap();
    let op = Diffusion2::new(mesh, 1e-300).unwrap();
    assert!((op.rate(Axis::X).unwrap() / 1e20 - 1.0).abs() < 1e-15);
    let mesh = Grid2::new([3, 1], [3e160, 1e-160], closed, LIMITS).unwrap();
    assert!(Diffusion2::new(mesh, f64::from_bits(1)).is_err());
}

#[test]
fn insulated_singleton_axes_have_no_unused_rate_obligation() {
    for (shape, lengths, active) in [
        ([1, 3], [1e200, 3.0], Axis::Y),
        ([3, 1], [3.0, 1e-200], Axis::X),
    ] {
        let mesh = Grid2::new(shape, lengths, [Boundary::Insulated; 2], LIMITS).unwrap();
        let op = Diffusion2::new(mesh, 1.0).unwrap();
        assert_eq!(op.rate(active), Some(1.0));
        assert_eq!(
            op.rate(if active == Axis::X { Axis::Y } else { Axis::X }),
            None
        );
        let result = op.amounts(vec![1.0, 0.0, 0.0]).unwrap().rhs().unwrap();
        assert_eq!(result.as_slice(), &[-1.0, 1.0, 0.0]);
    }
    let point = Diffusion2::new(grid([1, 1], [Boundary::Insulated; 2]), f64::MAX).unwrap();
    assert_eq!(point.rate(Axis::X), None);
    assert_eq!(point.rate(Axis::Y), None);
    assert_eq!(
        point
            .amounts(vec![f64::MAX])
            .unwrap()
            .rhs()
            .unwrap()
            .as_slice(),
        &[0.0]
    );
}

#[test]
fn rate_and_accumulator_overflow_are_distinct_refusals() {
    let closed = [Boundary::Insulated; 2];
    let tiny = Grid2::new([3, 1], [3e-200, 1e200], closed, LIMITS).unwrap();
    assert_eq!(
        Diffusion2::new(tiny, 1.0).unwrap_err(),
        DiffusionError::Rate { axis: Axis::X }
    );
    let op = Diffusion2::new(grid([3, 3], closed), 1.0).unwrap();
    let mut values = vec![0.0; 9];
    values[4] = f64::MAX;
    let state = op.amounts(values.clone()).unwrap();
    assert_eq!(
        state.rhs().unwrap_err(),
        DiffusionError::Face {
            face: 5,
            stage: FaceOverflow::RightAccumulator
        }
    );
    assert_eq!(state.as_slice(), values);
}

#[test]
fn shared_native_transfers_do_not_claim_exact_floating_conservation() {
    let op = Diffusion2::new(grid([3, 1], [Boundary::Insulated; 2]), 1.0).unwrap();
    let large = 2.0_f64.powi(54);
    let rhs = op.amounts(vec![large, 1.0, 0.0]).unwrap().rhs().unwrap();
    assert_eq!(rhs.as_slice(), &[-large, large, 1.0]);
    assert_eq!(rhs.as_slice().iter().sum::<f64>(), 1.0);
}

#[test]
fn amounts_are_admitted_once_and_overflow_does_not_change_them() {
    let op = Diffusion2::new(grid([3, 1], [Boundary::Insulated; 2]), 2.0).unwrap();
    assert!(matches!(
        op.amounts(vec![0.0]),
        Err(DiffusionError::Numerical(NumericalError::Shape { .. }))
    ));
    for value in [-1.0, f64::NAN, f64::INFINITY] {
        assert!(op.amounts(vec![value; 3]).is_err());
    }
    let state = op.amounts(vec![1.0, 0.0, f64::MAX]).unwrap();
    assert_eq!(
        state.rhs().unwrap_err(),
        DiffusionError::Face {
            face: 1,
            stage: FaceOverflow::LeftProduct
        }
    );
    assert_eq!(state.as_slice(), &[1.0, 0.0, f64::MAX]);
    assert!(std::ptr::eq(state.operator(), &op));
    for diffusivity in [-1.0, f64::INFINITY, f64::NAN] {
        assert!(Diffusion2::new(op.grid().clone(), diffusivity).is_err());
    }
    let zero = Diffusion2::new(op.grid().clone(), 0.0).unwrap();
    assert_eq!(
        zero.amounts(vec![f64::MAX; 3])
            .unwrap()
            .rhs()
            .unwrap()
            .as_slice(),
        &[0.0; 3]
    );
}

#[test]
fn the_two_dimensional_boundary_layout_has_independent_axis_rates() {
    let mesh = Grid2::new([3, 4], [6.0, 4.0], [Boundary::Insulated; 2], LIMITS).unwrap();
    assert_eq!(mesh.spacing(), [2.0, 1.0]);
    assert_eq!(mesh.cell_area(), 2.0);
    let op = Diffusion2::new(mesh, 1.0).unwrap();
    let mut amounts = vec![0.0; 12];
    amounts[0] = 4.0;
    let rhs = op.amounts(amounts).unwrap().rhs().unwrap();
    assert!(std::ptr::eq(rhs.operator(), &op));
    assert_eq!(
        rhs.as_slice(),
        &[-5.0, 1.0, 0.0, 4.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
    );
}

fn manufactured_error(n: usize, boundary: [Boundary; 2]) -> f64 {
    let lengths = [2.0, 3.0];
    let mesh = Grid2::new([n, n], lengths, boundary, LIMITS).unwrap();
    let h = mesh.spacing();
    let area = mesh.cell_area();
    let k = [0, 1].map(|i| {
        if boundary[i] == Boundary::Periodic {
            2.0 * PI / lengths[i]
        } else {
            PI / lengths[i]
        }
    });
    let sinc = |x: f64| x.sin() / x;
    let amplitude = 0.1 * sinc(k[0] * h[0] / 2.0) * sinc(k[1] * h[1] / 2.0);
    let mode = |i: usize| {
        amplitude
            * (k[0] * (i % n) as f64 * h[0] + k[0] * h[0] / 2.0).cos()
            * (k[1] * (i / n) as f64 * h[1] + k[1] * h[1] / 2.0).cos()
    };
    let op = Diffusion2::new(mesh, 0.7).unwrap();
    let state = op
        .amounts((0..n * n).map(|i| (2.0 + mode(i)) * area).collect())
        .unwrap();
    let rhs = state.rhs().unwrap();
    (rhs.as_slice()
        .iter()
        .enumerate()
        .map(|(i, value)| {
            let exact = -0.7 * (k[0] * k[0] + k[1] * k[1]) * mode(i);
            (value / area - exact).powi(2)
        })
        .sum::<f64>()
        / (n * n) as f64)
        .sqrt()
}

#[test]
fn cell_average_diffusion_has_second_order_spatial_consistency() {
    for boundary in [
        [Boundary::Periodic; 2],
        [Boundary::Insulated; 2],
        [Boundary::Periodic, Boundary::Insulated],
    ] {
        let errors = [16, 32, 64].map(|n| manufactured_error(n, boundary));
        for pair in errors.windows(2) {
            let ratio = pair[0] / pair[1];
            assert!((3.9..4.1).contains(&ratio), "{boundary:?}: {errors:?}");
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn faces_match_dense_conservative_positive_diffusion(
        nx in 3_usize..8, ny in 3_usize..8, periodic in prop::array::uniform2(any::<bool>()),
        seed in 0_u64..1000,
    ) {
        let shape = [nx, ny];
        let boundary = periodic.map(|p| if p { Boundary::Periodic } else { Boundary::Insulated });
        let op = Diffusion2::new(grid(shape, boundary), 0.25).unwrap();
        let count = nx * ny;
        let faces: Vec<_> = op.grid().faces().collect();
        prop_assert_eq!(faces.len(), op.grid().face_count());
        let expected = (nx - 1) * ny + (ny - 1) * nx + usize::from(periodic[0]) * ny + usize::from(periodic[1]) * nx;
        prop_assert_eq!(faces.len(), expected);
        let mut unique = BTreeSet::new();
        for f in &faces {
            prop_assert!(f.tail() < count && f.head() < count && f.tail() != f.head());
            prop_assert!(unique.insert((f.tail().min(f.head()), f.tail().max(f.head()))));
        }
        let arcs: Vec<_> = faces.iter().flat_map(|f| [(f.tail(), f.head()), (f.head(), f.tail())])
            .map(|(tail, head)| {
                let mut pre = vec![0; count]; let mut post = vec![0; count];
                pre[tail] = 1; post[head] = 1; (pre, post)
            }).collect();
        let transitions: Vec<_> = arcs.iter().map(|(pre, post)| PetriTransition { pre, post }).collect();
        let initial = vec![0; count]; let weights = vec![1; count];
        let net = PetriNet::check(&initial, &transitions, PetriLimits { places: 64, transitions: 256 }).unwrap();
        prop_assert!(PetriInvariant::check(net, &weights).is_ok());
        let matrix = dense_stencil(shape, boundary, [0.25; 2]);
        for j in 0..count {
            prop_assert_eq!(matrix.iter().map(|row| row[j]).sum::<f64>(), 0.0);
            for (i, row) in matrix.iter().enumerate() {
                if i != j { prop_assert!(row[j] >= 0.0); }
                prop_assert_eq!(row[j], matrix[j][i]);
            }
        }
        let values: Vec<_> = (0..count).map(|i| ((i as u64 * 37 + seed) % 1000) as f64).collect();
        let state = op.amounts(values.clone()).unwrap();
        let rhs = state.rhs().unwrap();
        for (row, &actual) in matrix.iter().zip(rhs.as_slice()) {
            prop_assert_eq!(row.iter().zip(&values).map(|(a, b)| a * b).sum::<f64>(), actual);
        }
        prop_assert_eq!(rhs.as_slice().iter().sum::<f64>(), 0.0);
        let dissipation: f64 = faces.iter().map(|f| 0.25 * (values[f.tail()] - values[f.head()]).powi(2)).sum();
        let pairing: f64 = values.iter().zip(rhs.as_slice()).map(|(a, b)| a * b).sum();
        prop_assert_eq!(pairing, -dissipation);
        let constant = op.amounts(vec![8.0; count]).unwrap().rhs().unwrap();
        prop_assert_eq!(constant.as_slice(), vec![0.0; count]);
    }

    #[test]
    fn native_faces_match_the_existing_separately_rounded_reference(
        words in prop::collection::vec(0_u64..0x7ff0_0000_0000_0000_u64, 12),
        exponent in -8_i32..8,
    ) {
        let op = Diffusion2::new(grid([3, 4], [Boundary::Periodic, Boundary::Insulated]), 2.0_f64.powi(exponent)).unwrap();
        let values: Vec<_> = words.into_iter().map(f64::from_bits).collect();
        let expected = exact_face_reference(&op, &values);
        let actual = op.amounts(values).unwrap().rhs().map(|rhs| rhs.as_slice().iter().map(|v| v.to_bits()).collect::<Vec<_>>());
        prop_assert_eq!(actual, expected);
    }
}
