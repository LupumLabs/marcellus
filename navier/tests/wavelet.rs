use navier::cartesian::{
    Axis, Boundary, Diffusion2, Grid2, GridLimits, HaarBand2, HaarCoefficients2, HaarError,
    HaarLayout2, HaarLimits, HaarStage,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;

const GRID_LIMITS: GridLimits = GridLimits {
    cells: 256,
    faces: 512,
};
const BANDS: [HaarBand2; 3] = [HaarBand2::X, HaarBand2::Y, HaarBand2::XY];

fn grid(shape: [usize; 2], boundary: [Boundary; 2]) -> Grid2 {
    Grid2::new(shape, shape.map(|n| n as f64), boundary, GRID_LIMITS).unwrap()
}

fn limits(shape: [usize; 2]) -> HaarLimits {
    let levels = shape[0].ilog2().max(shape[1].ilog2());
    HaarLimits {
        coefficients: shape[0] * shape[1],
        scratch: if levels == 0 {
            0
        } else {
            shape[0].max(shape[1])
        },
        levels,
    }
}

fn words(values: &[f64]) -> Vec<u64> {
    values.iter().map(|value| value.to_bits()).collect()
}

// Decode finite binary64 words directly, without using production arithmetic.
fn rational(value: f64) -> BigRational {
    assert!(value.is_finite());
    let word = value.to_bits();
    let field = ((word >> 52) & 0x7ff) as i32;
    let fraction = word & ((1_u64 << 52) - 1);
    let (mantissa, exponent) = if field == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1_u64 << 52), field - 1075)
    };
    let integer = BigInt::from(mantissa);
    let integer = if value.is_sign_negative() {
        -integer
    } else {
        integer
    };
    if exponent >= 0 {
        BigRational::from_integer(integer << exponent as usize)
    } else {
        BigRational::new(integer, BigInt::from(1) << (-exponent) as usize)
    }
}

fn rationals(values: &[f64]) -> Vec<BigRational> {
    values.iter().copied().map(rational).collect()
}

fn flips(band: HaarBand2) -> [bool; 2] {
    match band {
        HaarBand2::X => [true, false],
        HaarBand2::Y => [false, true],
        HaarBand2::XY => [true, true],
    }
}

// Band dimensions, packed origin and fine-cell support, derived from scale.
fn band_geometry(
    shape: [usize; 2],
    level: u32,
    band: HaarBand2,
) -> Option<([usize; 2], [usize; 2], [usize; 2])> {
    if level >= limits(shape).levels {
        return None;
    }
    let active = shape.map(|n| (n >> level).max(1));
    let flip = flips(band);
    if (0..2).any(|axis| flip[axis] && active[axis] == 1) {
        return None;
    }
    let low = active.map(|n| n.div_ceil(2));
    let origin = std::array::from_fn(|axis| if flip[axis] { low[axis] } else { 0 });
    let support = std::array::from_fn(|axis| shape[axis] / low[axis]);
    Some((low, origin, support))
}

fn basis_sign(local: [usize; 2], support: [usize; 2], flip: [bool; 2]) -> i32 {
    let negative = (0..2)
        .filter(|&axis| flip[axis] && local[axis] >= support[axis] / 2)
        .count();
    if negative % 2 == 0 { 1 } else { -1 }
}

// Direct signed block averages of the original field, with no staged pair passes.
fn oracle_forward(shape: [usize; 2], source: &[BigRational]) -> Vec<BigRational> {
    let [nx, ny] = shape;
    let zero = BigRational::from_integer(BigInt::from(0));
    let mut packed = vec![zero.clone(); nx * ny];
    let mut covered = vec![false; nx * ny];
    packed[0] = source.iter().cloned().sum::<BigRational>() / BigInt::from(nx * ny);
    covered[0] = true;
    for level in 0..limits(shape).levels {
        for band in BANDS {
            let Some(([width, height], origin, support)) = band_geometry(shape, level, band) else {
                continue;
            };
            for by in 0..height {
                for bx in 0..width {
                    let mut total = zero.clone();
                    for sy in 0..support[1] {
                        for sx in 0..support[0] {
                            let cell = (by * support[1] + sy) * nx + bx * support[0] + sx;
                            let sign = basis_sign([sx, sy], support, flips(band));
                            total += &source[cell] * BigInt::from(sign);
                        }
                    }
                    let destination = (by + origin[1]) * nx + bx + origin[0];
                    assert!(!covered[destination]);
                    covered[destination] = true;
                    packed[destination] = total / BigInt::from(support[0] * support[1]);
                }
            }
        }
    }
    assert!(covered.into_iter().all(|cell| cell));
    packed
}

// Evaluate the Haar basis at each fine cell, independently of an inverse pass.
fn oracle_inverse(shape: [usize; 2], packed: &[BigRational]) -> Vec<BigRational> {
    let [nx, ny] = shape;
    (0..nx * ny)
        .map(|cell| {
            let coordinate = [cell % nx, cell / nx];
            let mut value = packed[0].clone();
            for level in 0..limits(shape).levels {
                for band in BANDS {
                    let Some((_, origin, support)) = band_geometry(shape, level, band) else {
                        continue;
                    };
                    let block =
                        std::array::from_fn::<_, 2, _>(|axis| coordinate[axis] / support[axis]);
                    let local = std::array::from_fn(|axis| coordinate[axis] % support[axis]);
                    let index = (block[1] + origin[1]) * nx + block[0] + origin[0];
                    value += &packed[index] * BigInt::from(basis_sign(local, support, flips(band)));
                }
            }
            value
        })
        .collect()
}

fn check_detail_views(coefficients: &HaarCoefficients2<'_, '_>, expected: &[BigRational]) {
    let shape = coefficients.layout().shape();
    for level in 0..coefficients.layout().levels() {
        for band in BANDS {
            match (
                coefficients.details(level, band),
                band_geometry(shape, level, band),
            ) {
                (None, None) => {}
                (Some(detail), Some(([width, height], origin, _))) => {
                    assert_eq!(detail.shape(), [width, height]);
                    let wanted: Vec<_> = (0..height)
                        .flat_map(|y| {
                            (0..width).map(move |x| {
                                expected[(y + origin[1]) * shape[0] + x + origin[0]].clone()
                            })
                        })
                        .collect();
                    assert_eq!(rationals(&detail.iter().collect::<Vec<_>>()), wanted);
                    for y in 0..height {
                        for x in 0..width {
                            assert_eq!(rational(detail.get(x, y).unwrap()), wanted[y * width + x]);
                        }
                    }
                    assert_eq!(detail.get(width, 0), None);
                    assert_eq!(detail.get(0, height), None);
                    assert_eq!(detail.get(usize::MAX, usize::MAX), None);
                }
                _ => panic!("band presence differs at level {level}, {band:?}"),
            }
        }
    }
    for band in BANDS {
        assert!(
            coefficients
                .details(coefficients.layout().levels(), band)
                .is_none()
        );
        assert!(coefficients.details(u32::MAX, band).is_none());
    }
}

fn exact_fixture(shape: [usize; 2], boundary: [Boundary; 2], values: Vec<f64>, diffusivity: f64) {
    let operator = Diffusion2::new(grid(shape, boundary), diffusivity).unwrap();
    let source = operator.amounts(values).unwrap();
    let original = words(source.as_slice());
    let rhs_before = words(source.rhs().unwrap().as_slice());
    let expected_source = rationals(source.as_slice());
    let expected = oracle_forward(shape, &expected_source);
    assert_eq!(oracle_inverse(shape, &expected), expected_source);
    let layout = HaarLayout2::new(operator.grid(), limits(shape)).unwrap();
    assert!(std::ptr::eq(layout.grid(), operator.grid()));
    assert_eq!(layout.shape(), shape);
    assert_eq!(layout.levels(), limits(shape).levels);
    assert_eq!(layout.scratch_len(), limits(shape).scratch);

    let coefficients = layout.analyze(&source).unwrap();
    assert!(std::ptr::eq(coefficients.layout(), &layout));
    assert!(std::ptr::eq(
        coefficients.source_amounts().as_ptr(),
        source.as_slice().as_ptr()
    ));
    assert_eq!(words(coefficients.source_amounts()), original);
    assert_eq!(rationals(coefficients.as_slice()), expected);
    let source_mass = expected_source.iter().cloned().sum::<BigRational>();
    assert_eq!(
        rational(coefficients.scaling()) * BigInt::from(shape[0] * shape[1]),
        source_mass
    );
    check_detail_views(&coefficients, &expected);

    let reconstruction = coefficients.reconstruct().unwrap();
    assert!(std::ptr::eq(reconstruction.layout(), &layout));
    assert!(std::ptr::eq(
        reconstruction.source_amounts().as_ptr(),
        source.as_slice().as_ptr()
    ));
    assert_eq!(rationals(reconstruction.as_slice()), expected_source);
    assert_eq!(words(reconstruction.as_slice()), original);
    let receipt = reconstruction.receipt();
    let copied = receipt;
    assert_eq!(receipt, copied);
    assert_eq!(receipt.max_absolute_error().to_bits(), 0);
    assert_eq!(receipt.negative_cells(), 0);
    assert!(receipt.matches_source_bits());
    assert_eq!(words(source.as_slice()), original);
    assert_eq!(words(source.rhs().unwrap().as_slice()), rhs_before);
}

#[test]
fn named_dyadic_fixtures_match_direct_rational_analysis_and_inverse() {
    let insulated = [Boundary::Insulated; 2];
    for (name, shape, boundary, values) in [
        ("point", [1, 1], insulated, vec![3.5]),
        (
            "tensor details",
            [2, 2],
            insulated,
            vec![9.0, 3.0, 5.0, 7.0],
        ),
        (
            "horizontal singleton",
            [8, 1],
            insulated,
            vec![0.0, 3.0, 1.0, 7.0, 2.0, 0.0, 5.0, 4.0],
        ),
        (
            "vertical singleton",
            [1, 8],
            insulated,
            vec![4.0, 5.0, 0.0, 2.0, 7.0, 1.0, 3.0, 0.0],
        ),
        (
            "wide unequal depth",
            [8, 2],
            insulated,
            (0..16).map(|i| ((i * 7) % 19) as f64 / 8.0).collect(),
        ),
        (
            "tall unequal depth",
            [2, 8],
            insulated,
            (0..16).map(|i| ((i * 11) % 23) as f64 / 4.0).collect(),
        ),
        (
            "periodic",
            [4, 4],
            [Boundary::Periodic; 2],
            (0..16).map(|i| ((i * 13) % 31) as f64 / 16.0).collect(),
        ),
        (
            "mixed boundaries",
            [8, 4],
            [Boundary::Periodic, Boundary::Insulated],
            (0..32).map(|i| ((i * 17) % 43) as f64 / 8.0).collect(),
        ),
    ] {
        assert_eq!(values.len(), shape[0] * shape[1], "{name}");
        exact_fixture(shape, boundary, values, 0.25);
    }
}

#[test]
fn localized_pulses_cover_wide_and_tall_unequal_depth_pyramids() {
    for (shape, boundary) in [
        ([8, 2], [Boundary::Insulated; 2]),
        ([2, 8], [Boundary::Insulated; 2]),
        ([8, 2], [Boundary::Periodic, Boundary::Insulated]),
        ([2, 8], [Boundary::Insulated, Boundary::Periodic]),
    ] {
        let [nx, ny] = shape;
        for cell in [
            0,
            nx - 1,
            (ny - 1) * nx,
            nx * ny - 1,
            (ny / 2) * nx + nx / 2,
        ] {
            let mut values = vec![0.0; nx * ny];
            values[cell] = 8.0;
            exact_fixture(shape, boundary, values, 0.25);
        }
    }
}

#[test]
fn tensor_bands_have_first_coordinate_positive_and_xy_product_sign() {
    let shape = [2, 2];
    let operator = Diffusion2::new(grid(shape, [Boundary::Insulated; 2]), 0.25).unwrap();
    let layout = HaarLayout2::new(operator.grid(), limits(shape)).unwrap();
    for (values, expected) in [
        (vec![9.0, 3.0, 5.0, 7.0], [6.0, 1.0, 0.0, 2.0]),
        (vec![3.0, 9.0, 7.0, 5.0], [6.0, -1.0, 0.0, -2.0]),
        (vec![5.0, 7.0, 9.0, 3.0], [6.0, 1.0, 0.0, -2.0]),
        (vec![7.0, 5.0, 3.0, 9.0], [6.0, -1.0, 0.0, 2.0]),
    ] {
        let source = operator.amounts(values.clone()).unwrap();
        let coefficients = layout.analyze(&source).unwrap();
        assert_eq!(coefficients.as_slice(), expected);
        assert_eq!(coefficients.scaling(), expected[0]);
        for (band, value) in BANDS.into_iter().zip(expected.into_iter().skip(1)) {
            let detail = coefficients.details(0, band).unwrap();
            assert_eq!(detail.shape(), [1, 1]);
            assert_eq!(detail.get(0, 0), Some(value));
        }
        assert_eq!(coefficients.reconstruct().unwrap().as_slice(), values);
    }
    for (band, values) in [
        (HaarBand2::X, vec![6.0, 2.0, 6.0, 2.0]),
        (HaarBand2::Y, vec![6.0, 6.0, 2.0, 2.0]),
        (HaarBand2::XY, vec![6.0, 2.0, 2.0, 6.0]),
    ] {
        let source = operator.amounts(values).unwrap();
        let coefficients = layout.analyze(&source).unwrap();
        assert_eq!(coefficients.details(0, band).unwrap().get(0, 0), Some(2.0));
        for other in BANDS.into_iter().filter(|&other| other != band) {
            assert_eq!(
                coefficients
                    .details(0, other)
                    .unwrap()
                    .get(0, 0)
                    .unwrap()
                    .to_bits(),
                0
            );
        }
    }
}

#[test]
fn constants_preserve_scaling_mass_and_cancel_every_detail_to_positive_zero() {
    for (shape, boundary) in [
        ([1, 1], [Boundary::Insulated; 2]),
        ([8, 1], [Boundary::Insulated; 2]),
        ([1, 8], [Boundary::Insulated; 2]),
        ([4, 8], [Boundary::Periodic; 2]),
    ] {
        for value in [0.0, 0.125, 7.0] {
            exact_fixture(shape, boundary, vec![value; shape[0] * shape[1]], 0.25);
            let operator = Diffusion2::new(grid(shape, boundary), 0.25).unwrap();
            let source = operator.amounts(vec![value; shape[0] * shape[1]]).unwrap();
            let layout = HaarLayout2::new(operator.grid(), limits(shape)).unwrap();
            let coefficients = layout.analyze(&source).unwrap();
            assert_eq!(coefficients.scaling(), value);
            assert!(
                coefficients.as_slice()[1..]
                    .iter()
                    .all(|detail| detail.to_bits() == 0)
            );
            assert!(
                source
                    .rhs()
                    .unwrap()
                    .as_slice()
                    .iter()
                    .all(|rate| *rate == 0.0)
            );
        }
    }
}

#[test]
fn layout_refuses_each_nondyadic_axis_and_reports_exact_resource_requirements() {
    for (shape, axis, count) in [
        ([3, 4], Axis::X, 3),
        ([4, 3], Axis::Y, 3),
        ([6, 1], Axis::X, 6),
        ([1, 6], Axis::Y, 6),
    ] {
        let mesh = grid(shape, [Boundary::Insulated; 2]);
        assert_eq!(
            HaarLayout2::new(&mesh, limits([8, 8])).unwrap_err(),
            HaarError::Dyadic { axis, count }
        );
    }
    let mesh = grid([8, 2], [Boundary::Insulated; 2]);
    let admitted = limits(mesh.shape());
    for (budget, error) in [
        (
            HaarLimits {
                coefficients: 15,
                ..admitted
            },
            HaarError::Coefficients {
                requested: 16,
                limit: 15,
            },
        ),
        (
            HaarLimits {
                scratch: 7,
                ..admitted
            },
            HaarError::Scratch {
                requested: 8,
                limit: 7,
            },
        ),
        (
            HaarLimits {
                levels: 2,
                ..admitted
            },
            HaarError::Levels {
                requested: 3,
                limit: 2,
            },
        ),
    ] {
        assert_eq!(HaarLayout2::new(&mesh, budget).unwrap_err(), error);
    }
    let layout = HaarLayout2::new(&mesh, admitted).unwrap();
    assert_eq!(layout.levels(), 3);
    assert_eq!(layout.scratch_len(), 8);
    let point = grid([1, 1], [Boundary::Insulated; 2]);
    let layout = HaarLayout2::new(
        &point,
        HaarLimits {
            coefficients: 1,
            scratch: 0,
            levels: 0,
        },
    )
    .unwrap();
    assert_eq!(layout.levels(), 0);
    assert_eq!(layout.scratch_len(), 0);
    assert_eq!(
        HaarLayout2::new(
            &point,
            HaarLimits {
                coefficients: 0,
                scratch: 0,
                levels: 0
            }
        )
        .unwrap_err(),
        HaarError::Coefficients {
            requested: 1,
            limit: 0
        }
    );
}

#[test]
fn equal_dimensions_and_cloned_geometry_do_not_grant_source_identity() {
    let shape = [4, 4];
    let operator = Diffusion2::new(grid(shape, [Boundary::Periodic; 2]), 0.25).unwrap();
    let source = operator
        .amounts((0..16).map(|i| i as f64).collect())
        .unwrap();
    let original = words(source.as_slice());
    let rhs_before = words(source.rhs().unwrap().as_slice());
    for mesh in [
        operator.grid().clone(),
        grid(shape, [Boundary::Insulated; 2]),
        Grid2::new(shape, [8.0, 4.0], [Boundary::Periodic; 2], GRID_LIMITS).unwrap(),
    ] {
        let layout = HaarLayout2::new(&mesh, limits(shape)).unwrap();
        assert_eq!(layout.analyze(&source).unwrap_err(), HaarError::Geometry);
        assert_eq!(words(source.as_slice()), original);
        assert_eq!(words(source.rhs().unwrap().as_slice()), rhs_before);
    }
    let layout = HaarLayout2::new(operator.grid(), limits(shape)).unwrap();
    assert!(layout.analyze(&source).is_ok());
}

#[test]
fn scaled_pairs_accept_maximum_and_exact_subnormal_fields_without_range_loss() {
    let insulated = [Boundary::Insulated; 2];
    for (shape, values) in [
        ([1, 1], vec![f64::from_bits(1)]),
        ([2, 1], vec![f64::MAX, f64::MAX]),
        ([2, 1], vec![f64::MAX, 0.0]),
        ([4, 2], vec![f64::MAX; 8]),
        ([4, 2], (0..8).map(|i| f64::from_bits(i * 8)).collect()),
    ] {
        exact_fixture(shape, insulated, values, 0.0);
    }
}

#[test]
fn nonzero_underflow_refusals_identify_stage_level_axis_and_packed_cell() {
    let tiny = f64::from_bits(1);
    for (shape, values, stage, level, axis, cell) in [
        ([2, 1], vec![tiny, 0.0], HaarStage::Mean, 0, Axis::X, 0),
        (
            [2, 1],
            vec![tiny, 2.0 * tiny],
            HaarStage::Detail,
            0,
            Axis::X,
            1,
        ),
        ([1, 2], vec![tiny, 0.0], HaarStage::Mean, 0, Axis::Y, 0),
        (
            [1, 2],
            vec![tiny, 2.0 * tiny],
            HaarStage::Detail,
            0,
            Axis::Y,
            1,
        ),
        (
            [4, 1],
            vec![tiny, tiny, 0.0, 0.0],
            HaarStage::Mean,
            1,
            Axis::X,
            0,
        ),
        (
            [2, 2],
            vec![tiny, tiny, 0.0, 0.0],
            HaarStage::Mean,
            0,
            Axis::Y,
            0,
        ),
    ] {
        let operator = Diffusion2::new(grid(shape, [Boundary::Insulated; 2]), 0.0).unwrap();
        let source = operator.amounts(values).unwrap();
        let original = words(source.as_slice());
        let rhs_before = words(source.rhs().unwrap().as_slice());
        let layout = HaarLayout2::new(operator.grid(), limits(shape)).unwrap();
        for _ in 0..2 {
            assert_eq!(
                layout.analyze(&source).unwrap_err(),
                HaarError::Arithmetic {
                    stage,
                    level,
                    axis,
                    cell
                }
            );
            assert_eq!(words(source.as_slice()), original);
            assert_eq!(words(source.rhs().unwrap().as_slice()), rhs_before);
        }
    }
}

#[test]
fn inverse_overflow_refuses_without_changing_coefficients_or_source() {
    let shape = [2, 1];
    let operator = Diffusion2::new(grid(shape, [Boundary::Insulated; 2]), 0.0).unwrap();
    let source = operator.amounts(vec![f64::MAX, 2.0_f64.powi(973)]).unwrap();
    let original = words(source.as_slice());
    let rhs_before = words(source.rhs().unwrap().as_slice());
    let layout = HaarLayout2::new(operator.grid(), limits(shape)).unwrap();
    let coefficients = layout.analyze(&source).unwrap();
    let packed = words(coefficients.as_slice());
    assert_eq!(
        coefficients.reconstruct().unwrap_err(),
        HaarError::Arithmetic {
            stage: HaarStage::Reconstruction,
            level: 0,
            axis: Axis::X,
            cell: 0,
        }
    );
    assert_eq!(words(coefficients.as_slice()), packed);
    assert_eq!(words(coefficients.source_amounts()), original);
    assert_eq!(words(source.as_slice()), original);
    assert_eq!(words(source.rhs().unwrap().as_slice()), rhs_before);
}

#[test]
fn nonexact_round_trip_receipt_measures_loss_and_signed_reconstruction() {
    let shape = [4, 1];
    let small = 2.0_f64.powi(-55);
    let operator = Diffusion2::new(grid(shape, [Boundary::Insulated; 2]), 0.25).unwrap();
    let source = operator.amounts(vec![1.0, 0.0, small, 0.0]).unwrap();
    let original = words(source.as_slice());
    let rhs_before = words(source.rhs().unwrap().as_slice());
    let layout = HaarLayout2::new(operator.grid(), limits(shape)).unwrap();
    let coefficients = layout.analyze(&source).unwrap();
    let packed = words(coefficients.as_slice());
    let reconstruction = coefficients.reconstruct().unwrap();
    assert_eq!(
        reconstruction.as_slice(),
        &[1.0, 0.0, small / 2.0, -small / 2.0]
    );
    assert!(
        reconstruction
            .as_slice()
            .iter()
            .all(|value| value.is_finite())
    );
    let receipt = reconstruction.receipt();
    assert_eq!(receipt.max_absolute_error(), small / 2.0);
    assert_eq!(receipt.negative_cells(), 1);
    assert!(!receipt.matches_source_bits());
    let measured = reconstruction
        .as_slice()
        .iter()
        .zip(source.as_slice())
        .map(|(&value, &source)| (value - source).abs())
        .fold(0.0_f64, f64::max);
    assert_eq!(receipt.max_absolute_error(), measured);
    assert_eq!(words(coefficients.as_slice()), packed);
    assert_eq!(words(reconstruction.source_amounts()), original);
    assert_eq!(words(source.as_slice()), original);
    assert_eq!(words(source.rhs().unwrap().as_slice()), rhs_before);
}

#[test]
fn bit_matching_distinguishes_zero_sign_without_counting_it_as_error_or_negative() {
    let shape = [2, 2];
    let operator = Diffusion2::new(grid(shape, [Boundary::Insulated; 2]), 0.25).unwrap();
    let source = operator.amounts(vec![-0.0; 4]).unwrap();
    let original = words(source.as_slice());
    let rhs_before = words(source.rhs().unwrap().as_slice());
    let layout = HaarLayout2::new(operator.grid(), limits(shape)).unwrap();
    let coefficients = layout.analyze(&source).unwrap();
    assert_eq!(words(coefficients.as_slice()), vec![0; 4]);
    let reconstruction = coefficients.reconstruct().unwrap();
    assert_eq!(words(reconstruction.as_slice()), vec![0; 4]);
    assert_eq!(reconstruction.receipt().max_absolute_error().to_bits(), 0);
    assert_eq!(reconstruction.receipt().negative_cells(), 0);
    assert!(!reconstruction.receipt().matches_source_bits());
    assert_eq!(words(source.as_slice()), original);
    assert_eq!(words(source.rhs().unwrap().as_slice()), rhs_before);
}

fn small_dyadic_fields() -> impl Strategy<Value = ([usize; 2], [Boundary; 2], Vec<f64>)> {
    (
        0_u32..4,
        0_u32..4,
        0_i32..9,
        prop::array::uniform2(any::<bool>()),
    )
        .prop_flat_map(|(x_level, y_level, shift, periodic)| {
            let shape = [1_usize << x_level, 1_usize << y_level];
            let boundary = std::array::from_fn(|axis| {
                if periodic[axis] && shape[axis] >= 4 {
                    Boundary::Periodic
                } else {
                    Boundary::Insulated
                }
            });
            (
                Just(shape),
                Just(boundary),
                prop::collection::vec(0_u16..2048, shape[0] * shape[1]).prop_map(move |values| {
                    values
                        .into_iter()
                        .map(|value| f64::from(value) * 2.0_f64.powi(-shift))
                        .collect()
                }),
            )
        })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn small_dyadic_fields_match_the_exact_oracle_and_preserve_physical_backing(
        (shape, boundary, values) in small_dyadic_fields(),
    ) {
        let operator = Diffusion2::new(grid(shape, boundary), 0.25).unwrap();
        let source = operator.amounts(values).unwrap();
        let original = words(source.as_slice());
        let rhs_before = words(source.rhs().unwrap().as_slice());
        let expected_source = rationals(source.as_slice());
        let expected = oracle_forward(shape, &expected_source);
        prop_assert_eq!(oracle_inverse(shape, &expected), expected_source.as_slice());
        let layout = HaarLayout2::new(operator.grid(), limits(shape)).unwrap();
        let coefficients = layout.analyze(&source).unwrap();
        prop_assert_eq!(rationals(coefficients.as_slice()), expected.as_slice());
        check_detail_views(&coefficients, &expected);
        let reconstruction = coefficients.reconstruct().unwrap();
        prop_assert_eq!(rationals(reconstruction.as_slice()), expected_source);
        prop_assert_eq!(words(reconstruction.as_slice()), original.as_slice());
        prop_assert!(reconstruction.receipt().matches_source_bits());
        prop_assert_eq!(reconstruction.receipt().max_absolute_error(), 0.0);
        prop_assert_eq!(reconstruction.receipt().negative_cells(), 0);
        prop_assert_eq!(words(source.as_slice()), original);
        prop_assert_eq!(words(source.rhs().unwrap().as_slice()), rhs_before);
    }
}
