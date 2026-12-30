//! Camera-relative precision, signed winding and transparent draw order.
use fusion::{
    geom::{Surface, Volume},
    render::{DrawError, Orthographic, ShellStyle},
};
use hce::{WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;

const BASIS: [[f32; 3]; 3] = [[1., 0., 0.], [0., 1., 0.], [0., 0., 1.]];
const STYLE: ShellStyle = ShellStyle {
    limit: 2.,
    opacity: 0.5,
};
fn unlimited() -> WorkMeter {
    WorkMeter::new(WorkBudget::UNBOUNDED)
}

fn camera(center: [f64; 3]) -> Orthographic {
    Orthographic::new(center, BASIS, [4., 2., 8.], [80, 40]).unwrap()
}
fn single(points: [[f32; 3]; 4], values: [f32; 4]) -> Surface {
    Volume {
        positions: &points,
        tetrahedra: &[[0, 1, 2, 3]],
        values: &values,
        vectors: None,
    }
    .contour(0.)
    .run((), &mut unlimited())
    .unwrap()
}
const TET: [[f32; 3]; 4] = [[0., 0., 0.], [1., 0., 0.], [0., 1., 0.], [0., 0., 1.]];

#[test]
fn projected_rows_retain_the_signed_attributes_and_winding() {
    for mask in 0u32..16 {
        let values = core::array::from_fn(|i| if (mask >> i) & 1 == 0 { -1. } else { 1. });
        let surface = single(TET, values);
        let tint: Vec<_> = surface
            .vertices()
            .iter()
            .enumerate()
            .map(|(i, _)| i as f32 - 1.)
            .collect();
        let center = [0.25, 0.25, 0.25];
        let draw = STYLE
            .draw(camera(center), &surface, &tint)
            .run((), &mut unlimited())
            .unwrap();
        assert_eq!(draw.extent(), [80, 40]);
        assert_eq!(
            *draw.uniform(),
            [
                [1., 0., 0., 0.5],
                [0., 1., 0., 1.],
                [0., 0., 1., 0.125],
                [0., 0., 0., 0.5],
            ]
        );
        assert_eq!(draw.vertices().len(), surface.vertices().len());
        for ((src, packed), &color) in surface.vertices().iter().zip(draw.vertices()).zip(&tint) {
            assert_eq!(
                packed[..3],
                core::array::from_fn::<_, 3, _>(
                    |i| ((src.position[i] - 0.25) * [0.5, 1., 0.125][i]) as f32
                )
            );
            assert_eq!(packed[3..6], src.normal.map(|n| n as f32));
            assert_eq!(packed[6], color / STYLE.limit);
        }
        let mut original = surface.triangles().to_vec();
        let mut actual = draw.triangles().to_vec();
        original.sort_unstable();
        actual.sort_unstable();
        assert_eq!(original, actual);
    }
}

#[test]
fn a_camera_flip_reverses_centroid_order_without_flipping_winding() {
    let positions: Vec<_> = [2., 0., 0.]
        .into_iter()
        .enumerate()
        .flat_map(|(i, z)| TET.map(move |[x, y, d]| [x + 2. * i as f32, y, d + z]))
        .collect();
    let mesh = Volume {
        positions: &positions,
        values: &[-1., -1., -1., 1., -1., -1., -1., 1., -1., -1., -1., 1.],
        tetrahedra: &[[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11]],
        vectors: None,
    }
    .contour(0.)
    .run((), &mut unlimited())
    .unwrap();
    let reversed = Orthographic::new(
        [0.; 3],
        [[-1., 0., 0.], BASIS[1], [0., 0., -1.]],
        [6.; 3],
        [64, 64],
    )
    .unwrap();
    let triangles = mesh.triangles();
    assert_eq!(triangles.len(), 3);
    for (view, order) in [(camera([0.; 3]), [1, 2, 0]), (reversed, [0, 1, 2])] {
        let draw = STYLE
            .draw(view, &mesh, &[0.; 9])
            .run((), &mut unlimited())
            .unwrap();
        assert_eq!(draw.triangles(), order.map(|i| triangles[i]));
    }
}

#[test]
fn center_before_narrowing_and_refuse_collapsed_corners() {
    let base = (1 << 24) as f32;
    let shifted = TET.map(|p| p.map(|x| base + 2. * x));
    let mesh = single(shifted, [-1., 1., 1., 1.]);
    let failed = STYLE
        .draw(camera([0.; 3]), &mesh, &[0.; 3])
        .run((), &mut unlimited());
    assert!(matches!(failed, Err(DrawError::Coincident)));
    let exact = STYLE
        .draw(camera([f64::from(base); 3]), &mesh, &[0.; 3])
        .run((), &mut unlimited())
        .unwrap();
    for row in exact.vertices() {
        assert_eq!(2. * row[0] + row[1] + 8. * row[2], 1.);
    }
}

#[test]
fn projection_retains_a_visible_step_at_large_rotated_depth() {
    let a = 12_000_002.;
    let c = core::f32::consts::FRAC_1_SQRT_2;
    let surface = single(
        [[a, -1., a], [a + 1., -1., a], [a, 1., a], [a, -1., a + 1.]],
        [0., 0., 0., 1.],
    );
    let view = Orthographic::new(
        [0.; 3],
        [[c, 0., -c], BASIS[1], [c, 0., c]],
        [8. / 3., 4., 40_000_000.],
        [800, 600],
    )
    .unwrap();
    let draw = STYLE
        .draw(view, &surface, &[0.; 3])
        .run((), &mut unlimited())
        .unwrap();
    assert_eq!(draw.vertices().len(), 3);
    let xs = draw.vertices().iter().map(|v| v[0]).collect::<Vec<_>>();
    assert_eq!(xs.iter().filter(|&&x| x == 0.).count(), 2);
    assert!(xs.contains(&(c * 0.75)));
}

#[test]
fn opposite_signed_zero_depths_share_the_source_order() {
    let positions: Vec<_> = [2., -3.]
        .into_iter()
        .flat_map(|d| TET.map(move |[x, y, z]| [x + d, y + d, z]))
        .collect();
    let mesh = Volume {
        positions: &positions,
        values: &[0., 0., 0., 1., 0., 0., 0., 1.],
        tetrahedra: &[[0, 1, 2, 3], [4, 5, 6, 7]],
        vectors: None,
    }
    .contour(0.)
    .run((), &mut unlimited())
    .unwrap();
    let view = Orthographic::new(
        [0.; 3],
        [[-1., 0., 0.], BASIS[1], [0., 0., -1.]],
        [8.; 3],
        [256; 2],
    )
    .unwrap();
    let draw = STYLE
        .draw(view, &mesh, &[0.; 6])
        .run((), &mut unlimited())
        .unwrap();
    assert_eq!(draw.triangles().len(), 2);
    assert_eq!(draw.triangles(), mesh.triangles());
}

#[test]
fn distinct_corners_are_not_enough_to_preserve_winding() {
    // Subtracting the distant camera leaves three distinct corners.
    // Rounding the resulting y coordinates first flattens, then flips them.
    for (dy1, dy2) in [(0., 2.), (17., 36.)] {
        let e = f32::EPSILON;
        let mesh = single(
            [
                [0.; 3],
                [1., 1. + dy1 * e, 0.],
                [2., 2. + dy2 * e, 0.],
                [0., 0., 1.],
            ],
            [0., 0., 0., 1.],
        );
        let near = STYLE
            .draw(camera([0.; 3]), &mesh, &[0.; 3])
            .run((), &mut unlimited());
        assert!(near.is_ok());
        let far = STYLE
            .draw(camera([0., -32., 0.]), &mesh, &[0.; 3])
            .run((), &mut unlimited());
        assert!(matches!(far, Err(DrawError::Winding(0))));
    }
}

#[test]
fn a_large_depth_offset_cannot_hide_an_inverted_physical_normal() {
    let surface = single(
        [
            [-2_f32.powi(-28), 0., 0.],
            [9., -18., 9.],
            [18., -35., 17.],
            [0., 0., 1.],
        ],
        [0., 0., 0., 1.],
    );
    let view = Orthographic::new(
        [9., -18., -75_497_472.],
        BASIS,
        [18., 64., 301_989_888.],
        [512; 2],
    )
    .unwrap();
    let draw = STYLE
        .draw(view, &surface, &[0.; 3])
        .run((), &mut unlimited());
    assert!(matches!(draw, Err(DrawError::Winding(0))));
}

#[test]
fn a_non_dyadic_span_must_not_hide_a_collapsed_screen_triangle() {
    let l = 4_194_304.;
    let surface = single(
        [[-l, -l, 0.], [l, l, 0.], [0., -0.15625, l], [0., -l, 0.]],
        [0., 0., 0., 1.],
    );
    let view =
        Orthographic::new([0., 1.0625, 0.], BASIS, [2., 13., 16_777_216.], [128; 2]).unwrap();
    let draw = STYLE
        .draw(view, &surface, &[0.; 3])
        .run((), &mut unlimited());
    assert!(matches!(draw, Err(DrawError::Winding(0))));
}

#[test]
fn anisotropic_depth_cannot_excuse_a_reversed_projection() {
    let e = f32::EPSILON;
    let l = 4_294_967_296.;
    let surface = single(
        [
            [0.; 3],
            [1., 1. + 17. * e, 0.],
            [2., 2. + 36. * e, l],
            [0., 0., 1.],
        ],
        [0., 0., 0., 1.],
    );
    for (y, reverse) in [(0., false), (-32., true)] {
        let view = Orthographic::new([0., y, 0.], BASIS, [2., 2., 4. * l], [256; 2]).unwrap();
        let draw = STYLE
            .draw(view, &surface, &[0.; 3])
            .run((), &mut unlimited());
        if reverse {
            assert!(matches!(draw, Err(DrawError::Winding(0))));
        } else {
            assert!(draw.is_ok());
        }
    }
}

#[test]
fn centroid_order_preserves_exact_ties_and_small_residuals() {
    let tiny = 2_f32.powi(-60);
    for (a, b, reversed) in [
        ([0.25, -0.25, tiny], [-0.25, tiny, 0.25], false),
        ([0.25, 0., tiny], [0.25, 0., 0.5 * tiny], true),
    ] {
        let triangle =
            |x: f32, [p, q, r]: [f32; 3]| [[x, 0., p], [x + 1., 0., q], [x, 1., r], [x, 0., 1.]];
        let positions: Vec<_> = triangle(-1., a)
            .into_iter()
            .chain(triangle(1., b))
            .collect();
        let surface = Volume {
            positions: &positions,
            values: &[0., 0., 0., 1., 0., 0., 0., 1.],
            tetrahedra: &[[0, 1, 2, 3], [4, 5, 6, 7]],
            vectors: None,
        }
        .contour(0.)
        .run((), &mut unlimited())
        .unwrap();
        let view = Orthographic::new([0.; 3], BASIS, [4., 4., 1.], [64; 2]).unwrap();
        let draw = STYLE
            .draw(view, &surface, &[0.; 6])
            .run((), &mut unlimited())
            .unwrap();
        let mut expected = surface.triangles().to_vec();
        if reversed {
            expected.reverse();
        }
        assert_eq!(draw.triangles(), expected);
    }
}

#[test]
fn small_signed_tints_keep_their_contrast_until_fragment_saturation() {
    let mesh = single(TET, [-1., 1., 1., 1.]);
    let limit = f32::MIN_POSITIVE;
    let material = ShellStyle { limit, ..STYLE };
    let tints = [-limit, limit, 2. * limit];
    let draw = material
        .draw(camera([0.; 3]), &mesh, &tints)
        .run((), &mut unlimited())
        .unwrap();
    assert!(draw.vertices().iter().map(|v| v[6]).eq([-1., 1., 2.]));
    for (limit, sample) in [(limit, 16.), (2., f32::MIN_POSITIVE), (1., f32::MAX)] {
        let material = ShellStyle { limit, ..STYLE };
        let draw = material
            .draw(camera([0.; 3]), &mesh, &[sample; 3])
            .run((), &mut unlimited());
        assert!(matches!(draw, Err(DrawError::Sample(0))));
    }
}

#[test]
fn budget_and_shape_errors_never_produce_partial_draws() {
    let mesh = single(TET, [-1., 1., 1., 1.]);
    let c = camera([0.; 3]);
    let mut short = WorkMeter::new(WorkBudget::new(33, 4, 4 * 80 * 40 + 10));
    let result = STYLE.draw(c, &mesh, &[0.; 3]).run((), &mut short);
    assert!(matches!(result, Err(DrawError::Budget(_))));
    assert_eq!(short.used(), WorkUsage::ZERO);
    let mut exact = WorkMeter::new(WorkBudget::new(33, 4, 4 * 80 * 40 + 11));
    STYLE.draw(c, &mesh, &[0.; 3]).run((), &mut exact).unwrap();
    assert_eq!(exact.remaining(), WorkUsage::ZERO);
    assert!(matches!(
        STYLE.draw(c, &mesh, &[]).run((), &mut unlimited()),
        Err(DrawError::Shape)
    ));
    for t in [f32::NAN, f32::INFINITY, f32::from_bits(1)] {
        assert!(matches!(
            STYLE.draw(c, &mesh, &[0., 0., t]).run((), &mut unlimited()),
            Err(DrawError::Sample(2))
        ));
    }
}

#[test]
fn projection_admission_checks_handedness_range_and_orthogonality() {
    for axes in [
        [BASIS[0], BASIS[0], BASIS[2]],
        [BASIS[1], BASIS[0], BASIS[2]],
        [[f32::NAN, 0., 0.], BASIS[1], BASIS[2]],
        [[1., f32::from_bits(1), 0.], BASIS[1], BASIS[2]],
    ] {
        assert_eq!(
            Orthographic::new([0.; 3], axes, [1.; 3], [1; 2]).unwrap_err(),
            DrawError::Basis
        );
    }
    for span in [
        0.,
        -1.,
        f32::from_bits(1),
        f32::MAX,
        f32::INFINITY,
        f32::NAN,
    ] {
        assert_eq!(
            Orthographic::new([0.; 3], BASIS, [1., 1., span], [1; 2]).unwrap_err(),
            DrawError::Camera
        );
    }
}

proptest! {
    #[test]
    fn yaw_moves_the_eye_with_the_projected_basis(yaw in -3.15_f32..3.15, el in -1.57_f32..1.57) {
        let (sa, ca) = yaw.sin_cos();
        let (se, ce) = el.sin_cos();
        let axes = [[ca, 0., -sa], [-sa * se, ce, -ca * se], [sa * ce, se, ca * ce]];
        let view = Orthographic::new([0.; 3], axes, [1.; 3], [1024, 768]);
        let portable = axes.into_iter().flatten().all(|x| !x.is_subnormal());
        prop_assert_eq!(view.is_ok(), portable);
        let swapped = [axes[0], axes[2], axes[1]];
        let reversed = Orthographic::new([0.; 3], swapped, [1.; 3], [1; 2]);
        prop_assert_eq!(reversed.unwrap_err(), DrawError::Basis);
    }
}
