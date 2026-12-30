//! Metric-aware camera-facing strips, including early fieldline termination.
use fusion::{
    geom::{Axis, EdgeField, FaceField, Lattice, StreamField, TraceError, Tracer},
    render::{DrawError, MAX_RIBBONS, Orthographic, RibbonDraw, RibbonStyle},
};
use hce::{Verdict, WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;

const STYLE: RibbonStyle = RibbonStyle {
    half_width: 0.0625,
    opacity: 0.75,
    salience: 0.5,
    phase: 0.25,
    axis: Axis::Z,
};
const SEED: [f64; 3] = [1., 0.5, 0.5];

fn meter() -> WorkMeter {
    WorkMeter::new(WorkBudget::UNBOUNDED)
}
fn view(center: [f64; 3]) -> Orthographic {
    Orthographic::new(
        center,
        [[1., 0., 0.], [0., 1., 0.], [0., 0., 1.]],
        [4., 2., 8.],
        [32, 16],
    )
    .unwrap()
}

fn field(data: &[f32]) -> Tracer<'_> {
    flux([2, 1, 1], [2., 1., 4.], data)
}
fn flux(shape: [u32; 3], spacing: [f32; 3], data: &[f32]) -> Tracer<'_> {
    let grid = Lattice::new(shape).unwrap();
    let faces = FaceField::new(grid, spacing, data, &mut meter()).unwrap();
    let Verdict::Certified(proof) = faces.verify_closure(&mut meter()) else {
        panic!()
    };
    Tracer::new(StreamField::Flux(proof), None, &mut meter()).unwrap()
}
fn uniform() -> Tracer<'static> {
    field(&[1., 1., 1., 0., 0., 0., 0., 0., 0., 0., 0.])
}

#[test]
fn steps_are_physical_and_pulses_follow_the_requested_direction() {
    for sign in [-1., 1.] {
        let tracer = uniform();
        let draw = STYLE
            .draw(view([2., 0.5, 2.]), &tracer, &[SEED], sign * 0.5, 4)
            .run((), &mut meter())
            .unwrap();
        assert_eq!(draw.extent(), [32, 16]);
        assert_eq!(draw.uniform()[3], [0.5, 0.0625, 0.25, 0.75]);
        assert_eq!(draw.triangles().len(), 6);
        let vertices = draw.vertices();
        assert_eq!(vertices.len(), 8);
        for (index, &step) in [0, 1, 1, 2, 2, 3, 3, 4].iter().enumerate() {
            let row = vertices[index];
            let dx = sign as f32;
            let side = [0., -1., 1., -1., 1., -1., 1., 0.][index];
            assert_eq!(
                row[..3],
                [dx * step as f32 * 0.25, side * dx * STYLE.half_width, 0.]
            );
            assert_eq!(row[3..], [step as f32 / 4., side, 0., 0.]);
        }
        for index in 0..draw.triangles().len() {
            assert!(area(&draw, index) < 0.);
        }
    }
}

#[test]
fn taper_uses_the_visible_chord_in_a_rotated_camera() {
    let c = core::f32::consts::FRAC_1_SQRT_2;
    let view = Orthographic::new(
        [2., 0.5, 2.],
        [[c, c, 0.], [-c, c, 0.], [0., 0., 1.]],
        [1., 4., 2.],
        [32, 128],
    )
    .unwrap();
    let tracer = uniform();
    let draw = STYLE
        .draw(view, &tracer, &[SEED], 0.25, 3)
        .run((), &mut meter())
        .unwrap();
    for &[a, b] in draw.vertices()[1..5].as_chunks::<2>().0 {
        let dx = (b[0] - a[0]) * 0.5;
        let dy = (b[1] - a[1]) * 2.;
        let width = 2. * c * STYLE.half_width;
        assert!((dx - width).abs() <= f32::EPSILON && (dy - width).abs() <= f32::EPSILON);
    }
}

#[test]
fn off_center_full_length_strip_keeps_every_segment_and_mirrors_its_taper() {
    let camera = Orthographic::new(
        [0.; 3],
        [[1., 0., 0.], [0., 1., 0.], [0., 0., 1.]],
        [2.; 3],
        [8192; 2],
    )
    .unwrap();
    let tracer = flux([1; 3], [1.; 3], &[1., 1., 0., 0., 0., 0.]);
    let style = RibbonStyle {
        half_width: 1. / 128.,
        ..STYLE
    };
    let draw = style
        .draw(camera, &tracer, &[[0., 0.75, 0.5]], 1. / 2048., 512)
        .run((), &mut meter())
        .unwrap();
    let v = draw.vertices();
    assert_eq!(v.len(), 1024);
    assert_eq!(draw.triangles().len(), 1022);
    assert_eq!(v[0][..2], [0., 0.75]);
    assert_eq!(v[1023][..2], [0.25, 0.75]);
    for i in 1..512 {
        let [a, b] = [v[2 * i - 1], v[2 * i]];
        assert_eq!([a[0], b[0]], [i as f32 / 2048.; 2]);
        assert!(a[1] < 0.75 && b[1] > 0.75);
        assert_eq!([a[1], b[1]], [v[1023 - 2 * i][1], v[1024 - 2 * i][1]]);
    }
    assert!(v[2][1] < v[4][1] && v[4][1] < v[512][1]);
    assert_eq!(v[512][1], 0.75 + style.half_width);
    assert!((0..1022).all(|i| area(&draw, i) < 0.));
}

#[test]
fn a_single_end_on_segment_needs_no_midpoint_and_keeps_its_visible_neighbor() {
    // The two depths round to consecutive floats. No third depth fits.
    let camera = Orthographic::new(
        [1., 0.5, -2097152.],
        [[1., 0., 0.], [0., 1., 0.], [0., 0., 1.]],
        [4., 2., 8388608.],
        [512, 256],
    )
    .unwrap();
    let data = [0., 0., 1., 1., 0., 0., 0., 1., 0., 1., 0.];
    let tracer = flux([1, 2, 1], [1.; 3], &data);
    let seeds = [[0.5, 0.25, 0.], [0.5, 1.25, 0.]];
    let draw = STYLE
        .draw(camera, &tracer, &seeds, 0.25, 1)
        .run((), &mut meter())
        .unwrap();
    assert_eq!(draw.vertices().len(), 4);
    assert_eq!(draw.triangles().len(), 2);
    assert_eq!(draw.vertices()[0][..3], [-0.25, 0.75, 0.25]);
    assert_eq!(draw.vertices()[3][..3], [-0.125, 0.75, 0.25]);
    assert!(area(&draw, 0) < 0. && area(&draw, 1) < 0.);
    assert!(matches!(
        STYLE
            .draw(camera, &tracer, &seeds, 0.0625, 1)
            .run((), &mut meter()),
        Err(DrawError::Segment { seed: 0, point: 2 })
    ));
}

#[test]
fn stationary_seeds_emit_nothing_and_one_segment_has_a_real_taper() {
    let camera = view([0.; 3]);
    let stopped = STYLE
        .draw(camera, &field(&[0.; 11]), &[SEED], 0.5, 1)
        .run((), &mut meter())
        .unwrap();
    assert!(stopped.vertices().is_empty() && stopped.triangles().is_empty());
    let tracer = uniform();
    let seeds = [[1.75, 0.5, 0.5], [0.25, 0.5, 0.5]];
    let draw = STYLE
        .draw(camera, &tracer, &seeds, 0.5, 1)
        .run((), &mut meter())
        .unwrap();
    assert_eq!(draw.vertices().len(), 8);
    assert_eq!(draw.triangles().len(), 4);
    for (i, tri) in draw.triangles().iter().enumerate() {
        assert!(tri.iter().all(|&index| index / 4 == (i / 2) as u32));
    }
    for strip in draw.vertices().as_chunks::<4>().0 {
        assert_eq!(strip[0][4], 0.);
        assert_eq!(strip[3][4], 0.);
        assert_eq!(strip[1][0], 0.5 * (strip[0][0] + strip[3][0]));
        assert_eq!(strip[1][3..5], [0.5, -1.]);
        assert_eq!(strip[2][3..5], [0.5, 1.]);
    }
}

fn bend_case(x: f32, y: f32, steps: u16) -> RibbonDraw {
    let data = [0., 0., x, x, 3., 3., y, y, 4., 4., 4.];
    let tracer = flux([1, 1, 2], [1.; 3], &data);
    STYLE
        .draw(
            view([0.; 3]),
            &tracer,
            &[[0.5, 0.25, 0.8125]],
            0.3125,
            steps,
        )
        .run((), &mut meter())
        .unwrap()
}

fn area(draw: &RibbonDraw, triangle: usize) -> f32 {
    let [a, b, c] = draw.triangles()[triangle].map(|i| draw.vertices()[i as usize]);
    ((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])) * 0.5
}

#[test]
fn a_reversal_in_projection_preserves_both_visible_arms() {
    let draw = bend_case(0., -3., 2);
    let [a, b, _, d] = *draw.vertices().first_chunk::<4>().unwrap();
    assert_eq!(a[..2], d[..2]);
    assert!(a[2] < b[2] && b[2] < d[2]);
    assert_eq!([a[1], b[1], d[1]], [0.25, 0.4375, 0.25]);
    assert!(area(&draw, 0) * area(&draw, 1) < 0.);

    let longer = bend_case(0., -3., 3);
    assert_eq!(longer.triangles().len(), 4);
    let [a, b] = [1, 2].map(|i| area(&longer, i));
    assert!(a * b > 0.);
    assert_eq!((a + b).abs(), 0.1875 * STYLE.half_width);
}

#[test]
fn unequal_projected_arms_keep_both_cap_areas() {
    let draw = bend_case(3., -3.75, 2);
    assert_eq!(draw.vertices()[3][..2], [0.325, 0.25]);
    assert!(area(&draw, 0).abs() > 0.004);
    assert!(area(&draw, 1).abs() > 0.004);
}

#[test]
fn crossing_full_width_sections_refuse_the_whole_strip() {
    let data = [0., 0., 3., 3., 3., 3., 0., 0., 4., 4., 4.];
    let tracer = flux([1, 1, 2], [1.; 3], &data);
    let seed = [[0.5, 0.25, 0.8125]];
    let camera = view([0.; 3]);
    // The last binary32 value below the analytic crossing still folds
    // after rounding the vertex offsets and adding the centers.
    for half_width in [0.5, 0.1875, 0.1875_f32.next_down()] {
        let wide = RibbonStyle {
            half_width,
            ..STYLE
        };
        assert!(matches!(
            wide.draw(camera, &tracer, &seed, 0.3125, 3)
                .run((), &mut meter()),
            Err(DrawError::Segment { seed: 0, point: 2 })
        ));
    }
    let narrow = STYLE
        .draw(camera, &tracer, &seed, 0.3125, 3)
        .run((), &mut meter())
        .unwrap();
    assert!(area(&narrow, 1) * area(&narrow, 2) > 0.);
}

#[test]
fn an_end_on_arm_does_not_fill_the_angle_between_sections() {
    let draw = bend_case(0., 0., 3);
    assert_eq!(draw.triangles().len(), 1);
    assert!(area(&draw, 0).abs() > 0.);
}

#[test]
fn a_sub_ulp_taper_midpoint_stays_on_the_projected_chord() {
    let e = 0.5 * f64::EPSILON;
    let seed = [0.5, 0.5 + e, 0.5];
    let span = (4. * e) as f32;
    let camera = Orthographic::new(
        seed,
        [[1., 0., 0.], [0., 1., 0.], [0., 0., 1.]],
        [span, span, 1.],
        [32, 32],
    )
    .unwrap();
    let tracer = flux([1; 3], [1.; 3], &[1., 1., 1., 1., 0., 0.]);
    let style = RibbonStyle {
        half_width: span / 32.,
        ..STYLE
    };
    let draw = style
        .draw(camera, &tracer, &[seed], core::f64::consts::SQRT_2 * e, 1)
        .run((), &mut meter())
        .unwrap();
    let [a, b, c, d] = *draw.vertices().first_chunk::<4>().unwrap();
    assert_eq!(a[..2], [0., 0.]);
    assert_eq!(d[..2], [0.5, 0.5]);
    for k in 0..2 {
        assert_eq!((b[k] + c[k]) * 0.5, 0.25);
    }
    assert!(b[0] > c[0] && b[1] < c[1]);
}

#[test]
fn neither_a_taper_midpoint_nor_physical_rescaling_bends_a_straight_trace() {
    let tiny = 2_f32.powi(-51);
    let data = [1., 1., tiny, tiny, tiny, tiny];
    let seed = [0., 0.5, 0.5_f64.next_up()];
    let style = RibbonStyle {
        axis: Axis::X,
        ..STYLE
    };
    for (spacing, steps) in [([1.; 3], 1), ([1., 3., 3.], 3)] {
        let tracer = flux([1; 3], spacing, &data);
        let path = tracer.trace(0.25, steps).run(seed, &mut meter()).unwrap();
        assert_eq!(path.len(), usize::from(steps) + 1);
        for pair in path.windows(2) {
            assert_eq!(pair[0][1].next_up(), pair[1][1]);
            assert_eq!(pair[0][2].next_up(), pair[1][2]);
        }
        let draw = style
            .draw(view([0.; 3]), &tracer, &[seed], 0.25, steps)
            .run((), &mut meter())
            .unwrap();
        assert!(!draw.vertices().is_empty());
        assert!(draw.vertices().iter().all(|v| v[5] == 0.));
    }
}

#[test]
fn planar_width_does_not_consume_the_depth_interval() {
    let camera = Orthographic::new(
        [2., 0.5, 2.],
        [[1., 0., 0.], [0., 1., 0.], [0., 0., 1.]],
        [4., 4., f32::MIN_POSITIVE],
        [32, 32],
    )
    .unwrap();
    let style = RibbonStyle {
        half_width: 1.,
        ..STYLE
    };
    let draw = style
        .draw(camera, &uniform(), &[SEED], 0.25, 2)
        .run((), &mut meter())
        .unwrap();
    assert_eq!(draw.triangles().len(), 2);
    assert!(draw.vertices().iter().all(|v| v[2] == 0.));
}

#[test]
fn oblique_end_on_segments_preserve_exact_spacing_through_projection() {
    let c = core::f32::consts::FRAC_1_SQRT_2;
    let seed = [0.75, 0.5, 0.5];
    let e = f64::EPSILON * 0.5;
    let span = 32. * e as f32;
    let camera = Orthographic::new(
        [2.25, 1.5, 1.5],
        [[c, -c, 0.], [0., 0., -1.], [c, c, 0.]],
        [span, span, 1.],
        [64; 2],
    )
    .unwrap();
    let tracer = flux([1; 3], [3.; 3], &[1., 1., 1., 1., 0., 0.]);
    let style = RibbonStyle {
        half_width: e as f32,
        ..STYLE
    };
    let draw = style
        .draw(camera, &tracer, &[seed], core::f64::consts::SQRT_2 * e, 2)
        .run((), &mut meter())
        .unwrap();
    assert_eq!(draw.vertices().len(), 4);
    assert!(draw.vertices().iter().all(|v| v[..2] == [0., 0.]));
    assert!(draw.triangles().is_empty());
}

#[test]
fn an_unrepresentable_second_endpoint_follows_the_synthetic_midpoint() {
    let seed = [0., 0.5, 0.5];
    let camera = Orthographic::new(
        seed,
        [[1., 0., 0.], [0., 1., 0.], [0., 0., 1.]],
        [2. * f32::MIN_POSITIVE, 2., 2.],
        [32; 2],
    )
    .unwrap();
    let tracer = flux([1; 3], [1.; 3], &[1., 1., 0., 0., 0., 0.]);
    assert!(matches!(
        STYLE
            .draw(camera, &tracer, &[seed], 0.5, 1)
            .run((), &mut meter()),
        Err(DrawError::Segment { seed: 0, point: 2 })
    ));
}

#[test]
fn reverse_circulation_reverses_the_transverse_turn() {
    let grid = Lattice::new([1; 3]).unwrap();
    let edges = [0., -1., 0., -1., 0., 1., 0., 1., 0., 0., 0., 0.];
    let field = EdgeField::new(grid, [1.; 3], &edges, &mut meter()).unwrap();
    let tracer = Tracer::new(StreamField::Circulation(field), None, &mut meter()).unwrap();
    for sign in [-1., 1.] {
        let draw = STYLE
            .draw(view([0.; 3]), &tracer, &[[0.6, 0.4, 0.5]], sign / 32., 6)
            .run((), &mut meter())
            .unwrap();
        assert_eq!(draw.vertices().len(), 12);
        assert!(
            draw.vertices()[1..11]
                .iter()
                .all(|p| f64::from(p[5]) * sign > 0.)
        );
    }
}

#[test]
fn whole_batch_reservation_precedes_tracing_even_for_a_bad_last_seed() {
    let c = view([0.; 3]);
    let tracer = uniform();
    let seeds = [SEED, [1., 2., 3.]];
    let plan = || STYLE.draw(c, &tracer, &seeds, 0.5, 4);
    let (reads, rounds, actions) = (102, 18, 2 * (24 + 8 + 6 + 4 * 32 * 16 * 6));
    for (r, t, a) in [
        (reads - 1, rounds, actions),
        (reads, rounds - 1, actions),
        (reads, rounds, actions - 1),
    ] {
        let mut short = WorkMeter::new(WorkBudget::new(r, t, a));
        assert!(matches!(
            plan().run((), &mut short),
            Err(DrawError::Budget(_))
        ));
        assert_eq!(short.used(), WorkUsage::ZERO);
    }
    let mut exact = WorkMeter::new(WorkBudget::new(reads, rounds, actions));
    assert!(matches!(
        plan().run((), &mut exact),
        Err(DrawError::Trace {
            seed: 1,
            reason: TraceError::Seed
        })
    ));
    assert_eq!(exact.remaining(), WorkUsage::ZERO);
}

#[test]
fn invalid_styles_and_lost_segments_never_reach_the_shader() {
    let tracer = uniform();
    let c = view([0.; 3]);
    for (step, n) in [(0., 2), (f64::NAN, 1), (-0.51, 1), (0.3, 0), (0.2, 513)] {
        let mut work = meter();
        assert!(matches!(
            STYLE.draw(c, &tracer, &[SEED], step, n).run((), &mut work),
            Err(DrawError::Step)
        ));
        assert_eq!(work.used(), WorkUsage::ZERO);
    }
    let thin = RibbonStyle {
        half_width: 1e-5,
        ..STYLE
    };
    let mut work = meter();
    assert!(matches!(
        thin.draw(c, &tracer, &[SEED], 0.002, 512)
            .run((), &mut work),
        Err(DrawError::Width)
    ));
    assert_eq!(work.used(), WorkUsage::ZERO);
    thin.draw(c, &tracer, &[SEED], 0.002, 2)
        .run((), &mut work)
        .unwrap();
    for seeds in [&[][..], &[SEED; MAX_RIBBONS + 1][..]] {
        assert!(matches!(
            STYLE.draw(c, &tracer, seeds, 0.25, 1).run((), &mut meter()),
            Err(DrawError::Seeds)
        ));
    }
    for style in [
        RibbonStyle {
            half_width: -0.,
            ..STYLE
        },
        RibbonStyle {
            phase: f32::INFINITY,
            ..STYLE
        },
        RibbonStyle {
            opacity: 1.01,
            ..STYLE
        },
        RibbonStyle {
            salience: f32::NAN,
            ..STYLE
        },
    ] {
        assert!(matches!(
            style
                .draw(c, &tracer, &[SEED], 0.5, 4)
                .run((), &mut meter()),
            Err(DrawError::Material)
        ));
    }
    assert!(matches!(
        STYLE
            .draw(view([1e20, 0., 0.]), &tracer, &[SEED], 0.5, 4)
            .run((), &mut meter()),
        Err(DrawError::Segment { seed: 0, .. })
    ));
}

proptest! {
    #[test]
    fn turns_never_twist_a_projected_quad(x in -48_i16..=48, y in -60_i16..=60) {
        prop_assume!(x != 0 || y != 0);
        let data = [0.,0., f32::from(x)/16., f32::from(x)/16., 3.,3.,f32::from(y)/16.,f32::from(y)/16., 4.,4.,4.];
        let tracer = flux([1,1,2], [1.;3], &data);
        let style = RibbonStyle { half_width: 1./256., ..STYLE };
        let draw = style.draw(view([0.;3]), &tracer, &[[0.5,0.25,0.8125]], 0.3125, 3)
            .run((), &mut meter()).unwrap();
        prop_assert_eq!(draw.triangles().len(), 4);
        prop_assert!(area(&draw,0) != 0. && area(&draw,3) != 0.);
        prop_assert!(area(&draw,1)*area(&draw,2) > 0.);
    }

    #[test]
    fn earlier_wall_stops_preserve_all_indices(x in 0_u16..=256, steps in 1_u16..=64, backward in any::<bool>()) {
        let seed = [[f64::from(x) / 128., 0.5, 0.5]];
        let tracer = uniform();
        let h = if backward { -0.0625 } else { 0.0625 };
        let path = tracer.trace(h, steps).run(seed[0], &mut meter()).unwrap();
        let draw = STYLE.draw(view([0.; 3]), &tracer, &seed, h, steps).run((), &mut meter()).unwrap();
        let v = draw.vertices();
        prop_assert_eq!(v.is_empty(), path.len() == 1);
        if !v.is_empty() {
            prop_assert_eq!(v.len(), 2 * (path.len() - 1).max(2));
            prop_assert_eq!(draw.triangles().len(), v.len() - 2);
            prop_assert_eq!(v[0][0], seed[0][0] as f32);
            prop_assert_eq!(v.last().unwrap()[0], path.last().unwrap()[0] as f32);
            prop_assert!(draw.triangles().as_flattened().iter().all(|&i| (i as usize) < v.len()));
        }
    }
}
