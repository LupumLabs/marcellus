//! Tracing respects the cochain, metric, masks and work envelope.

use fusion::geom::{
    ClosedFaces, EdgeField, FaceField, GeometryError, Lattice, MAX_STEPS, StreamField, TraceError,
    Tracer, cube,
};
use hce::{Verdict, WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;

fn meter() -> WorkMeter {
    WorkMeter::new(WorkBudget::UNBOUNDED)
}

fn closed(grid: Lattice, spacing: [f32; 3], data: &[f32]) -> ClosedFaces<'_> {
    let f = FaceField::new(grid, spacing, data, &mut meter()).unwrap();
    let Verdict::Certified(proof) = f.verify_closure(&mut meter()) else {
        panic!("open flux")
    };
    proof
}

#[test]
fn exact_replay_distinguishes_an_open_cell_from_bounded_refusal() {
    let mut data = [0.; 11];
    data[2] = f32::MAX;
    data[6] = 1.;
    data[10] = -f32::MAX;
    let field = || {
        FaceField::new(
            Lattice::new([2, 1, 1]).unwrap(),
            [1.; 3],
            &data,
            &mut meter(),
        )
        .unwrap()
    };
    let mut denied = WorkMeter::new(WorkBudget::new(12, 2, 11));
    assert!(matches!(
        field().verify_closure(&mut denied),
        Verdict::Refused(GeometryError::Budget(_))
    ));
    assert_eq!(denied.used(), WorkUsage::ZERO);
    assert!(matches!(
        field().verify_closure(&mut meter()),
        Verdict::Refuted([1, 0, 0])
    ));
}

#[test]
fn constant_flux_traces_in_physical_length_in_both_directions() {
    let grid = Lattice::new([2, 1, 1]).unwrap();
    let mut data = [0.; 11];
    data[..3].fill(1.);
    let field = StreamField::Flux(closed(grid, [2., 1., 4.], &data));
    let tracer = Tracer::new(field, None, &mut meter()).unwrap();
    for sign in [-1., 1.] {
        let mut exact = WorkMeter::new(WorkBudget::new(48, 8, 24));
        let path = tracer
            .trace(sign * 0.5, 4)
            .run([1., 0.5, 0.5], &mut exact)
            .unwrap();
        assert_eq!(path.len(), 5);
        for (k, p) in path.iter().enumerate() {
            assert_eq!(*p, [1. + sign * 0.25 * k as f64, 0.5, 0.5]);
        }
        let result = tracer.trace(0.5, 1).run([1.; 3], &mut exact);
        assert!(matches!(
            result,
            Err(TraceError::Geometry(GeometryError::Budget(_)))
        ));
    }
    for (h, n) in [
        (0., 1),
        (1., 1),
        (f64::NAN, 1),
        (0.5, 0),
        (0.5, MAX_STEPS + 1),
    ] {
        assert_eq!(
            tracer.trace(h, n).run([0.; 3], &mut meter()),
            Err(TraceError::Step)
        );
    }
    assert_eq!(
        tracer.trace(0.5, 1).run([f64::NAN; 3], &mut meter()),
        Err(TraceError::Seed)
    );
}

#[test]
fn masks_block_hidden_seeds_and_diagonal_corner_crossings() {
    let grid = Lattice::new([2, 2, 1]).unwrap();
    let mut data = [0.; 20];
    data[..12].fill(1.);
    let field = || StreamField::Flux(closed(grid, [1.; 3], &data));
    for flags in [&[0_u8; 3][..], &[0, 1, 2, 1]] {
        assert!(matches!(
            Tracer::new(field(), Some(flags), &mut meter()),
            Err(TraceError::Mask)
        ));
    }
    let tracer = Tracer::new(field(), Some(&[1, 0, 1, 1]), &mut meter()).unwrap();
    let seed = [0.9, 0.9, 0.5];
    assert_eq!(
        tracer.trace(0.5, 3).run(seed, &mut meter()).unwrap(),
        [seed]
    );
    assert_eq!(
        tracer.trace(0.5, 3).run([1.5, 0.5, 0.5], &mut meter()),
        Err(TraceError::Seed)
    );
}

#[test]
fn masked_steps_admit_the_seed_and_both_corner_checks_as_a_unit() {
    let grid = Lattice::new([2; 3]).unwrap();
    let field = StreamField::Flux(closed(grid, [1.; 3], &[1.; 36]));
    let tracer = Tracer::new(field, Some(&[1; 8]), &mut meter()).unwrap();
    let mut paid = WorkMeter::new(WorkBudget::new(29, 2, 6));
    let path = tracer.trace(0.5, 1).run([0.9; 3], &mut paid).unwrap();
    assert_eq!(path.len(), 2);
    assert!(path[1].iter().all(|&p| p > 1.));
    assert_eq!(paid.remaining(), WorkUsage::ZERO);
    for (r, n, a) in [(28, 2, 6), (29, 1, 6), (29, 2, 5)] {
        let mut short = WorkMeter::new(WorkBudget::new(r, n, a));
        assert!(matches!(
            tracer.trace(0.5, 1).run([0.9; 3], &mut short),
            Err(TraceError::Geometry(GeometryError::Budget(_)))
        ));
        assert_eq!(short.used(), WorkUsage::ZERO);
    }
}

#[test]
fn nulls_terminate_and_edge_integrals_generate_tangent_flow() {
    for sign in [0., 1.] {
        let grid = Lattice::new([1; 3]).unwrap();
        let mut data = [0.; 12];
        data[4..8].fill(sign);
        let edges = EdgeField::new(grid, [1.; 3], &data, &mut meter()).unwrap();
        let tracer = Tracer::new(StreamField::Circulation(edges), None, &mut meter()).unwrap();
        let path = tracer
            .trace(0.25, MAX_STEPS)
            .run([0.25; 3], &mut meter())
            .unwrap();
        if sign == 0. {
            assert_eq!(path, [[0.25; 3]]);
        } else {
            assert_eq!(path.last(), Some(&[0.25, 1., 0.25]));
            assert_eq!(path.len(), 4);
        }
    }
}

#[test]
fn a_rotational_null_stays_fixed_for_every_axial_coordinate() {
    let grid = Lattice::new([1; 3]).unwrap();
    let data = [0.5, -0.5, 0.5, -0.5, -0.5, 0.5, -0.5, 0.5, 0., 0., 0., 0.];
    let edges = EdgeField::new(grid, [1.; 3], &data, &mut meter()).unwrap();
    let tracer = Tracer::new(StreamField::Circulation(edges), None, &mut meter()).unwrap();
    for z in [0., 0.1, 0.1_f64.next_up(), 0.5, 0.9, 1.] {
        let seed = [0.5, 0.5, z];
        assert_eq!(
            tracer.trace(0.5, 4).run(seed, &mut meter()).unwrap(),
            [seed]
        );
    }
    let nearby = [0.5_f64.next_up(), 0.5, 0.1];
    assert_eq!(
        tracer
            .trace(0.125, 1)
            .run(nearby, &mut meter())
            .unwrap()
            .len(),
        2
    );
}

#[test]
fn a_diagonal_landing_on_a_corner_cannot_skip_the_masked_neighbor() {
    let grid = Lattice::new([2, 2, 1]).unwrap();
    let mut data = [0.; 20];
    data[..6].fill(1.);
    data[6..12].fill(-1.);
    let seed = [0.875, 1.125, 0.5];
    for flags in [[0, 1, 1, 1], [1, 1, 1, 0]] {
        let field = StreamField::Flux(closed(grid, [1.; 3], &data));
        let tracer = Tracer::new(field, Some(&flags), &mut meter()).unwrap();
        for divisor in [4., 8.] {
            let step = std::f64::consts::SQRT_2 / divisor;
            assert_eq!(
                tracer.trace(step, 2).run(seed, &mut meter()).unwrap(),
                [seed]
            );
        }
    }
}

#[test]
fn a_tiny_lattice_displacement_survives_uniform_rescaling() {
    let grid = Lattice::new([1; 3]).unwrap();
    let data = [1., 1., 0., 0., 0., 0.];
    let step = 2_f64.powi(-1000);
    for width in [2_f32.powi(-100), 1., 2_f32.powi(100)] {
        let field = StreamField::Flux(closed(grid, [width; 3], &data));
        let tracer = Tracer::new(field, None, &mut meter()).unwrap();
        assert_eq!(
            tracer.trace(step, 1).run([0.; 3], &mut meter()).unwrap(),
            [[0.; 3], [step, 0., 0.]]
        );
    }
}

#[test]
fn anisotropic_tangent_motion_stays_on_the_selected_facet() {
    // XYZ and YXZ have opposite tangential directions on x = y.
    let seed = [0.25, 0.25, 0.0625];
    let grid = Lattice::new([1; 3]).unwrap();
    let flux = closed(grid, [2., 3., 1.], &[-2., 1., 2., -1., 0., 0.]);
    let tracer = Tracer::new(StreamField::Flux(flux), None, &mut meter()).unwrap();
    let trace = tracer.trace(0.5, 4).run(seed, &mut meter()).unwrap();
    assert_eq!(trace.len(), 5);
    for (i, &[x, y, z]) in trace.iter().enumerate() {
        assert_eq!(x, y);
        assert_eq!(z, seed[2]);
        assert!((x - (seed[0] + 0.5 * i as f64 / 13_f64.sqrt())).abs() <= f64::EPSILON);
    }

    let grid = Lattice::new([2, 1, 1]).unwrap();
    let flux = closed(
        grid,
        [2., 3., 1.],
        &[-2., -2., 1., 0., 2., 0., -1., 0., 0., 0., 0.],
    );
    let tracer = Tracer::new(StreamField::Flux(flux), None, &mut meter()).unwrap();
    let trace = tracer
        .trace(0.5, 4)
        .run([1.25, 0.25, 0.0625], &mut meter())
        .unwrap();
    assert_eq!(trace.len(), 5);
    for (i, &[x, y, z]) in trace.iter().enumerate() {
        let expected = 0.25 + 0.5 * i as f64 / 13_f64.sqrt();
        assert!((y - expected).abs() <= f64::EPSILON);
        assert!((x - 1. - y).abs() <= f64::EPSILON);
        assert_eq!(z, 0.0625);
    }
}

#[test]
fn an_opposing_midpoint_cannot_reverse_the_accepted_segment() {
    let grid = Lattice::new([2, 1, 1]).unwrap();
    let mut data = [0.; 20];
    data[..8].copy_from_slice(&[1., -1., 1., -1., 1., -1., 1., -1.]);
    let field = EdgeField::new(grid, [1.; 3], &data, &mut meter()).unwrap();
    let tracer = Tracer::new(StreamField::Circulation(field), None, &mut meter()).unwrap();
    for seed in [[0.875, 0.5, 0.5], [1.125, 0.5, 0.5]] {
        assert_eq!(
            tracer.trace(0.5, 1).run(seed, &mut meter()).unwrap(),
            [seed]
        );
        let backward = tracer.trace(-0.5, 1).run(seed, &mut meter()).unwrap();
        assert_eq!(backward.len(), 2);
        assert!((backward[1][0] - 1.).abs() > (seed[0] - 1.).abs());
    }
}

#[test]
fn an_anisotropic_edge_covector_follows_the_selected_facet() {
    let grid = Lattice::new([1; 3]).unwrap();
    let edges = [25., 0., 25., 0., 61., 36., 61., 36., 0., 0., 0., 0.];
    let field = EdgeField::new(grid, [5., 6., 3.], &edges, &mut meter()).unwrap();
    let tracer = Tracer::new(StreamField::Circulation(field), None, &mut meter()).unwrap();
    let path = tracer
        .trace(0.5, 2)
        .run([0.25, 0.25, 0.0625], &mut meter())
        .unwrap();
    assert_eq!(path.len(), 3);
    for (i, &[x, y, z]) in path.iter().enumerate() {
        assert_eq!(x, y);
        assert_eq!(z, 0.0625);
        assert!((x - (0.25 + 1.5 * i as f64 / 61_f64.sqrt())).abs() < f64::EPSILON);
    }
}

#[test]
fn outward_motion_is_checked_before_tie_rounding_at_either_boundary() {
    let grid = Lattice::new([1; 3]).unwrap();
    let d = 2_f32.powi(-60);
    let data = [-d, -d, -d, -d, 1., 1.];
    let field = closed(grid, [1.; 3], &data);
    let tracer = Tracer::new(StreamField::Flux(field), None, &mut meter()).unwrap();
    for (step, seed) in [(0.25, [0., 1., 0.25]), (-0.25, [1., 0., 0.25])] {
        assert_eq!(
            tracer.trace(step, 1).run(seed, &mut meter()).unwrap(),
            [seed]
        );
    }
}

#[test]
fn perpendicular_midpoints_stop_but_forward_turns_advance() {
    let grid = Lattice::new([2, 1, 1]).unwrap();
    let seed = [0.9375, 0.25, 0.25];
    for (x, expected) in [(-5., 1), ((-5_f32).next_down(), 1), ((-5_f32).next_up(), 2)] {
        let mut data = [1.; 20];
        data[..8].as_chunks_mut::<2>().0.fill([2., x]);
        data[14..].fill(3.);
        let field = EdgeField::new(grid, [1.; 3], &data, &mut meter()).unwrap();
        let tracer = Tracer::new(StreamField::Circulation(field), None, &mut meter()).unwrap();
        let path = tracer.trace(0.5, 1).run(seed, &mut meter()).unwrap();
        assert_eq!(path.len(), expected);
    }
}

#[test]
fn rescaling_an_axial_approach_preserves_the_midpoint_tie() {
    let seed = [0.125, 0.375, 0.0625];
    let grid = Lattice::new([1; 3]).unwrap();
    let trace = |scale: f32| {
        let data = [0., 28., 7., -49., 0., 28.].map(|x| x * scale);
        let field = StreamField::Flux(closed(grid, [1.; 3], &data));
        let tracer = Tracer::new(field, None, &mut meter()).unwrap();
        tracer.trace(0.5, 1).run(seed, &mut meter()).unwrap()
    };
    let path = trace(1.);
    assert_eq!(path, trace(3.));
    assert_eq!(path.len(), 2);
    for (v, expected) in path[1].into_iter().zip([0.525, 0.075, 0.0625]) {
        assert!((v - expected).abs() < f64::EPSILON);
    }
}

#[test]
fn a_rounded_away_forward_component_cannot_leave_a_backward_segment() {
    let grid = Lattice::new([2, 1, 1]).unwrap();
    let seed = [0.9375, 0.25, 0.25];
    let mut data = [0.; 20];
    data[..8].as_chunks_mut::<2>().0.fill([1., -1.]);
    data[8..14].fill(2_f32.powi(61));
    let field = EdgeField::new(grid, [1., 2_f32.powi(60), 1.], &data, &mut meter()).unwrap();
    let tracer = Tracer::new(StreamField::Circulation(field), None, &mut meter()).unwrap();
    assert_eq!(
        tracer.trace(0.5, 1).run(seed, &mut meter()).unwrap(),
        [seed]
    );
    let reverse = tracer.trace(-0.5, 1).run(seed, &mut meter()).unwrap();
    assert!(reverse[1][0] < seed[0]);
}

#[test]
fn a_long_axis_approach_chooses_the_same_chain_at_every_amplitude() {
    let seed = [0.125, 0.28125, 0.0625];
    let grid = Lattice::new([1; 3]).unwrap();
    let trace = |scale: f32| {
        let data = [0., 2., 0., -4., 0., 2.].map(|x| x * scale);
        let flux = StreamField::Flux(closed(grid, [5., 8., 5.], &data));
        let tracer = Tracer::new(flux, None, &mut meter()).unwrap();
        tracer.trace(0.5, 1).run(seed, &mut meter()).unwrap()
    };
    let original = trace(1.);
    assert_eq!(original.len(), 2);
    for scale in [3., 17., 0.125, f32::from_bits(1), 2_f32.powi(120)] {
        assert_eq!(trace(scale), original);
    }
}

#[test]
fn an_exact_diagonal_boundary_landing_survives_normalization() {
    let grid = Lattice::new([1; 3]).unwrap();
    let seed = [0.375, 0.109375, 0.125];
    let h = 0.390625_f64;
    for scale in [1., 3., 5., -1., f32::from_bits(1), 2_f32.powi(120)] {
        let data = [-24., -24., -7., -7., 0., 0.].map(|x| x * scale);
        let flux = StreamField::Flux(closed(grid, [1.; 3], &data));
        let tracer = Tracer::new(flux, None, &mut meter()).unwrap();
        let trace = |step: f64| {
            tracer
                .trace(step.copysign(f64::from(scale)), 1)
                .run(seed, &mut meter())
                .unwrap()
        };
        assert_eq!(trace(h), [seed, [0., 0., 0.125]]);
        assert_eq!(trace(h.next_up()), [seed]);
        assert!(trace(h.next_down())[1].iter().all(|x| *x > 0.));
    }
}

#[test]
fn subnormal_motion_is_rounded_once_at_the_endpoint() {
    let grid = Lattice::new([1; 3]).unwrap();
    let field = StreamField::Flux(closed(grid, [2., 1., 1.], &[1., 1., 0., 0., 0., 0.]));
    let tracer = Tracer::new(field, None, &mut meter()).unwrap();
    let tiny = f64::from_bits(1);
    for (seed, dx) in [(0., 0.), (tiny, tiny), (2. * tiny, 0.), (3. * tiny, tiny)] {
        let path = tracer
            .trace(tiny, 1)
            .run([seed, 0., 0.], &mut meter())
            .unwrap();
        assert_eq!(path.last().unwrap()[0], seed + dx);
    }
}

#[test]
fn an_arrival_from_unequal_velocities_uses_the_same_translated_simplex() {
    let h = [4., 3., 3.];
    let single = closed(
        Lattice::new([1; 3]).unwrap(),
        h,
        &[0., 2., 0., -1., 0., -1.],
    );
    let translated = closed(
        Lattice::new([2, 1, 1]).unwrap(),
        h,
        &[0., 0., 2., 0., 0., 0., -1., 0., 0., 0., -1.],
    );
    for (x, field) in [(0., single), (1., translated)] {
        let tracer = Tracer::new(StreamField::Flux(field), None, &mut meter()).unwrap();
        let seed = [x + 0.125, 0.299, 0.0625];
        let path = tracer.trace(0.29, 1).run(seed, &mut meter()).unwrap();
        assert_eq!(path.len(), 2);
        assert_eq!(path[1], [0.29_f64.mul_add(0.75, seed[0]), 0.299, 0.0625]);
        let upper = tracer
            .trace(0.29, 1)
            .run([seed[0], seed[1].next_up(), seed[2]], &mut meter())
            .unwrap();
        assert!(upper[1][1] < 0.2);
    }
}

#[test]
fn translated_tangent_motion_keeps_the_precision_of_each_physical_axis() {
    let grid = Lattice::new([2, 1, 1]).unwrap();
    let width = 2_f32.powi(54);
    for z in [0., 2_f32.powi(50)] {
        let mut data = [1.; 11];
        data[7..].fill(z);
        let field = closed(grid, [1., width, 1.], &data);
        let tracer = Tracer::new(StreamField::Flux(field), None, &mut meter()).unwrap();
        let path = tracer
            .trace(0.5, 8)
            .run([1., 0., 0.25], &mut meter())
            .unwrap();
        assert_eq!(path.len(), 9);
        let expected = 0.5 / 1_f64.hypot(f64::from(z) / f64::from(width));
        for segment in path.windows(2) {
            let dy = (segment[1][1] - segment[0][1]) * f64::from(width);
            assert!((dy - expected).abs() < 4. * f64::EPSILON);
        }
    }
}

#[test]
fn direct_flux_and_integral_evaluation_share_the_physical_denominator() {
    let grid = Lattice::new([1; 3]).unwrap();
    let b = closed(grid, [11., 1., 1.], &[0., -1., 0., 1., 0., 0.]);
    let tet = cube()[0];
    let direct = b.vector([0; 3], tet, &mut meter()).unwrap();
    let integral = b.field().lift([0; 3], tet, &mut meter()).unwrap();
    assert_eq!(direct, integral.at([0.75, 0.5, 0.25]).unwrap());
}

proptest! {
    #[test]
    fn rescaling_integer_fluxes_preserves_every_represented_endpoint(
        components in prop::array::uniform3(-200_i16..=200),
        widths in prop::array::uniform3(1_u8..=20),
        scale in 1_u8..=220,
        seed in prop::array::uniform3(0_u8..=32),
    ) {
        let grid = Lattice::new([1;3]).unwrap();
        let trace = |factor: u8| {
            let data = core::array::from_fn::<_,6,_>(|i| f32::from(components[i/2])*f32::from(factor));
            let flux = StreamField::Flux(closed(grid,widths.map(f32::from),&data));
            let tracer = Tracer::new(flux,None,&mut meter()).unwrap();
            tracer.trace(0.125,3).run(seed.map(|k| f64::from(k)/32.),&mut meter()).unwrap()
        };
        prop_assert_eq!(trace(1),trace(scale));
    }

    #[test]
    fn the_fast_closed_field_matches_the_oriented_integrals(
        [x, y, z, p, q] in any::<[i16; 5]>(),
        widths in prop::array::uniform3(1_u8..=24),
    ) {
        let [x, y, z, p, q] = [x, y, z, p, q].map(f32::from);
        let data = [x, x + p, y, y + q, z, z - p - q];
        let proof = closed(Lattice::new([1; 3]).unwrap(), widths.map(f32::from), &data);
        for tet in cube() {
            let center = core::array::from_fn(|i| {
                tet.vertices().iter().filter(|p| p[i]).count() as f64 / 4.
            });
            prop_assert!(tet.contains(center));
            prop_assert_eq!(cube().iter().filter(|t| t.contains(center)).count(), 1);
            let expected = proof.field().lift([0; 3], tet, &mut meter()).unwrap().at(center).unwrap();
            let actual = proof.vector([0; 3], tet, &mut meter()).unwrap();
            for (a, b) in actual.into_iter().zip(expected) {
                prop_assert_eq!(a,b);
            }
        }
    }
}
