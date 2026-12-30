use std::collections::BTreeMap;
use std::num::NonZeroU32;

use helena::{SampleRate, TimeBase};
use proptest::prelude::*;

use super::*;
use crate::control::LatentControlSurface;

fn clock() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        NonZeroU32::new(480).unwrap(),
    )
}

fn span(origin: u64, frames: u64) -> FrameSpan {
    FrameSpan::new(clock(), FramePosition::new(origin), Frames(frames)).unwrap()
}

fn limits() -> ControlTrajectoryLimits {
    ControlTrajectoryLimits::new(32, 128, Frames(128), 512).unwrap()
}

fn knot(position: u64, coordinates: &[f32]) -> ControlKnot {
    ControlKnot::new(FramePosition::new(position), coordinates)
}

fn trajectory(
    origin: u64,
    frames: u64,
    dim: usize,
    interpolation: ControlInterpolation,
    knots: Vec<ControlKnot>,
) -> ControlTrajectory {
    ControlTrajectory::new(span(origin, frames), dim, interpolation, knots, limits()).unwrap()
}

fn bits(values: &[f32]) -> Vec<u32> {
    values.iter().map(|value| value.to_bits()).collect()
}

#[test]
fn hold_changes_at_exact_knots_and_holds_the_final_value() {
    let plan = trajectory(
        10,
        8,
        2,
        ControlInterpolation::Hold,
        vec![
            knot(10, &[1.0, -1.0]),
            knot(13, &[2.0, -2.0]),
            knot(16, &[3.0, -3.0]),
        ],
    );
    let controls = plan.render(FramePosition::new(10), Frames(8)).unwrap();
    assert_eq!(controls.shape(), &[8, 2]);
    assert_eq!(
        controls.data(),
        &[
            1.0, -1.0, 1.0, -1.0, 1.0, -1.0, 2.0, -2.0, 2.0, -2.0, 2.0, -2.0, 3.0, -3.0, 3.0, -3.0,
        ]
    );
    assert_eq!(plan.span().time_base(), clock());
    assert_eq!(plan.control_dim(), 2);
    assert_eq!(plan.interpolation(), ControlInterpolation::Hold);
    assert_eq!(plan.limits(), limits());
    assert_eq!(plan.knots()[1].position(), FramePosition::new(13));
    assert_eq!(plan.knots()[1].coordinates(), &[2.0, -2.0]);
}

#[test]
fn linear_ramp_reverses_at_the_declared_knot() {
    let plan = trajectory(
        0,
        11,
        1,
        ControlInterpolation::Linear,
        vec![knot(0, &[0.0]), knot(4, &[4.0]), knot(8, &[-4.0])],
    );
    assert_eq!(
        plan.render(FramePosition::new(0), Frames(11))
            .unwrap()
            .data(),
        &[0.0, 1.0, 2.0, 3.0, 4.0, 2.0, 0.0, -2.0, -4.0, -4.0, -4.0]
    );
}

#[test]
fn large_nonzero_origin_uses_exact_integer_segment_offsets() {
    let origin = (1 << 54) + 17;
    let plan = trajectory(
        origin,
        7,
        1,
        ControlInterpolation::Linear,
        vec![knot(origin, &[2.0]), knot(origin + 3, &[8.0])],
    );
    assert_eq!(
        plan.render(FramePosition::new(origin), Frames(7))
            .unwrap()
            .data(),
        &[2.0, 4.0, 6.0, 8.0, 8.0, 8.0, 8.0]
    );
    let near_end = trajectory(
        u64::MAX - 4,
        4,
        1,
        ControlInterpolation::Linear,
        vec![knot(u64::MAX - 4, &[1.0]), knot(u64::MAX - 2, &[3.0])],
    );
    assert_eq!(
        near_end
            .render(FramePosition::new(u64::MAX - 4), Frames(4))
            .unwrap()
            .data(),
        &[1.0, 2.0, 3.0, 3.0]
    );
}

#[test]
fn render_end_never_becomes_an_interpolation_endpoint() {
    let plan = trajectory(
        8,
        10,
        1,
        ControlInterpolation::Linear,
        vec![knot(8, &[0.0]), knot(14, &[6.0])],
    );
    assert_eq!(
        plan.render(FramePosition::new(10), Frames(2))
            .unwrap()
            .data(),
        &[2.0, 3.0]
    );
    assert_eq!(
        plan.render(FramePosition::new(14), Frames(4))
            .unwrap()
            .data(),
        &[6.0; 4]
    );
    // Evaluating a later request cannot supply new knots or advance an earlier one.
    assert_eq!(
        plan.render(FramePosition::new(10), Frames(2))
            .unwrap()
            .data(),
        &[2.0, 3.0]
    );
}

#[test]
fn exact_knots_preserve_sample_bits_and_extreme_interpolation_stays_finite() {
    for interpolation in [ControlInterpolation::Hold, ControlInterpolation::Linear] {
        let plan = trajectory(
            0,
            7,
            2,
            interpolation,
            vec![knot(0, &[-0.0, f32::MAX]), knot(4, &[0.0, f32::MIN])],
        );
        let controls = plan.render(FramePosition::new(0), Frames(7)).unwrap();
        assert!(controls.is_finite());
        assert_eq!(bits(&controls.data()[..2]), bits(&[-0.0, f32::MAX]));
        assert_eq!(bits(&controls.data()[8..10]), bits(&[0.0, f32::MIN]));
        assert_eq!(bits(&controls.data()[12..14]), bits(&[0.0, f32::MIN]));
    }
}

#[test]
fn single_knot_is_constant_for_both_modes() {
    for interpolation in [ControlInterpolation::Hold, ControlInterpolation::Linear] {
        let plan = trajectory(7, 5, 1, interpolation, vec![knot(7, &[-0.0])]);
        let controls = plan.render(FramePosition::new(7), Frames(5)).unwrap();
        assert_eq!(bits(controls.data()), vec![(-0.0f32).to_bits(); 5]);
    }
}

#[test]
fn zero_dimensional_trajectory_projects_to_the_existing_surface_mean() {
    let surface = LatentControlSurface::new([1.0, -2.0], Vec::<Vec<f32>>::new()).unwrap();
    for interpolation in [ControlInterpolation::Hold, ControlInterpolation::Linear] {
        let plan = ControlTrajectory::new(
            span(4, 6),
            surface.control_dim(),
            interpolation,
            vec![knot(4, &[]), knot(7, &[])],
            ControlTrajectoryLimits::new(2, 0, Frames(6), 0).unwrap(),
        )
        .unwrap();
        let controls = plan.render(FramePosition::new(4), Frames(6)).unwrap();
        assert_eq!(controls.shape(), &[6, 0]);
        assert!(controls.data().is_empty());
        let projected = surface.project_path(&controls).unwrap();
        assert_eq!((projected.frames(), projected.dim()), (6, 2));
        assert_eq!(projected.values(), &[1.0, -2.0].repeat(6));
    }
}

#[test]
fn rejects_missing_and_invalid_knot_positions() {
    let build = |knots| {
        ControlTrajectory::new(
            span(10, 5),
            1,
            ControlInterpolation::Linear,
            knots,
            limits(),
        )
    };
    assert!(matches!(
        build(vec![]),
        Err(ControlTrajectoryError::MissingKnots)
    ));
    assert!(matches!(
        build(vec![knot(11, &[1.0])]),
        Err(ControlTrajectoryError::FirstKnot { .. })
    ));
    assert!(matches!(
        build(vec![knot(9, &[1.0])]),
        Err(ControlTrajectoryError::FirstKnot { .. })
    ));
    for position in [9, 15, 16] {
        assert!(matches!(
            build(vec![knot(10, &[1.0]), knot(position, &[2.0])]),
            Err(ControlTrajectoryError::KnotOutsideSpan { index: 1, .. })
        ));
    }
    for positions in [[10, 10], [13, 12]] {
        assert!(matches!(
            build(vec![
                knot(10, &[0.0]),
                knot(positions[0], &[1.0]),
                knot(positions[1], &[2.0])
            ]),
            Err(ControlTrajectoryError::UnorderedKnot { .. })
        ));
    }
}

#[test]
fn rejects_width_mismatch_and_nonfinite_coordinates() {
    for coordinates in [vec![], vec![1.0, 2.0]] {
        assert!(matches!(
            ControlTrajectory::new(
                span(0, 4),
                1,
                ControlInterpolation::Hold,
                vec![ControlKnot::new(FramePosition::new(0), coordinates)],
                limits(),
            ),
            Err(ControlTrajectoryError::KnotWidth { index: 0, .. })
        ));
    }
    assert!(matches!(
        ControlTrajectory::new(
            span(0, 4),
            0,
            ControlInterpolation::Hold,
            vec![knot(0, &[1.0])],
            limits(),
        ),
        Err(ControlTrajectoryError::KnotWidth { expected: 0, .. })
    ));
    for value in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY] {
        assert!(matches!(
            ControlTrajectory::new(
                span(0, 4),
                2,
                ControlInterpolation::Linear,
                vec![knot(0, &[1.0, value])],
                limits(),
            ),
            Err(ControlTrajectoryError::NonFiniteKnot {
                index: 0,
                coordinate: 1
            })
        ));
    }
}

#[test]
fn span_and_render_requests_reject_empty_overflowing_or_outside_extents() {
    assert!(FrameSpan::new(clock(), FramePosition::new(0), Frames(0)).is_err());
    assert!(FrameSpan::new(clock(), FramePosition::new(u64::MAX), Frames(1)).is_err());
    let plan = trajectory(10, 5, 1, ControlInterpolation::Hold, vec![knot(10, &[1.0])]);
    assert!(matches!(
        plan.render(FramePosition::new(10), Frames(0)),
        Err(ControlTrajectoryError::FrameSpan(_))
    ));
    assert!(matches!(
        plan.render(FramePosition::new(u64::MAX), Frames(2)),
        Err(ControlTrajectoryError::FrameSpan(_))
    ));
    for (start, count) in [(9, 1), (14, 2), (15, 1)] {
        assert!(matches!(
            plan.render(FramePosition::new(start), Frames(count)),
            Err(ControlTrajectoryError::RenderOutsideSpan { .. })
        ));
    }
    assert_eq!(
        plan.render(FramePosition::new(14), Frames(1))
            .unwrap()
            .data(),
        &[1.0]
    );
}

#[test]
fn limit_constructor_rejects_zero_counts_and_unrepresentable_allocations() {
    assert!(matches!(
        ControlTrajectoryLimits::new(0, 0, Frames(1), 0),
        Err(ControlTrajectoryError::InvalidLimit {
            resource: ControlTrajectoryResource::Knots
        })
    ));
    assert!(matches!(
        ControlTrajectoryLimits::new(1, 0, Frames(0), 0),
        Err(ControlTrajectoryError::InvalidLimit {
            resource: ControlTrajectoryResource::RenderFrames
        })
    ));
    for (knots, stored, rendered, expected) in [
        (usize::MAX, 0, 0, ControlTrajectoryResource::Knots),
        (1, usize::MAX, 0, ControlTrajectoryResource::StoredScalars),
        (1, 0, usize::MAX, ControlTrajectoryResource::RenderedScalars),
    ] {
        assert!(matches!(
            ControlTrajectoryLimits::new(knots, stored, Frames(1), rendered),
            Err(ControlTrajectoryError::InvalidLimit { resource }) if resource == expected
        ));
    }
}

#[test]
fn retained_knot_and_scalar_counts_are_bounded_before_scanning_values() {
    assert!(matches!(
        ControlTrajectory::new(
            span(0, 3),
            1,
            ControlInterpolation::Hold,
            vec![knot(0, &[f32::NAN]), knot(1, &[1.0])],
            ControlTrajectoryLimits::new(1, 2, Frames(3), 3).unwrap(),
        ),
        Err(ControlTrajectoryError::ResourceLimit {
            resource: ControlTrajectoryResource::Knots,
            actual: 2,
            maximum: 1
        })
    ));
    assert!(matches!(
        ControlTrajectory::new(
            span(0, 3),
            2,
            ControlInterpolation::Hold,
            vec![knot(0, &[0.0, 1.0]), knot(1, &[2.0, 3.0])],
            ControlTrajectoryLimits::new(2, 3, Frames(3), 6).unwrap(),
        ),
        Err(ControlTrajectoryError::ResourceLimit {
            resource: ControlTrajectoryResource::StoredScalars,
            actual: 4,
            maximum: 3
        })
    ));
    assert!(matches!(
        ControlTrajectory::new(
            span(0, 3),
            usize::MAX,
            ControlInterpolation::Hold,
            vec![knot(0, &[]), knot(1, &[])],
            limits(),
        ),
        Err(ControlTrajectoryError::ResourceOverflow {
            resource: ControlTrajectoryResource::StoredScalars
        })
    ));
}

#[test]
fn excess_input_capacity_is_discarded_without_changing_geometry_or_samples() {
    for dim in [0, 2] {
        let rows = if dim == 0 {
            [Vec::new(), Vec::new()]
        } else {
            [vec![-0.0, 2.0], vec![4.0, -2.0]]
        };
        let mut reserved_knots = Vec::with_capacity(1024);
        for (position, row) in [10, 12].into_iter().zip(&rows) {
            let mut reserved_coordinates = Vec::with_capacity(4096);
            reserved_coordinates.extend_from_slice(row);
            assert!(reserved_coordinates.capacity() > reserved_coordinates.len());
            reserved_knots.push(ControlKnot::new(
                FramePosition::new(position),
                reserved_coordinates,
            ));
        }
        assert!(reserved_knots.capacity() > reserved_knots.len());
        let bounds = ControlTrajectoryLimits::new(2, 2 * dim, Frames(4), 4 * dim).unwrap();
        let reserved = ControlTrajectory::new(
            span(10, 4),
            dim,
            ControlInterpolation::Linear,
            reserved_knots,
            bounds,
        )
        .unwrap();
        let compact = ControlTrajectory::new(
            span(10, 4),
            dim,
            ControlInterpolation::Linear,
            vec![knot(10, &rows[0]), knot(12, &rows[1])],
            bounds,
        )
        .unwrap();
        assert_eq!(reserved.span(), compact.span());
        assert_eq!(reserved.knots(), compact.knots());
        assert_eq!(reserved.limits(), bounds);
        assert_eq!(
            bits(
                reserved
                    .render(FramePosition::new(10), Frames(4))
                    .unwrap()
                    .data()
            ),
            bits(
                compact
                    .render(FramePosition::new(10), Frames(4))
                    .unwrap()
                    .data()
            )
        );
    }
}

#[test]
fn render_scalar_and_frame_limits_apply_before_allocation() {
    let plan = ControlTrajectory::new(
        span(0, 8),
        2,
        ControlInterpolation::Hold,
        vec![knot(0, &[1.0, 2.0])],
        ControlTrajectoryLimits::new(1, 2, Frames(8), 3).unwrap(),
    )
    .unwrap();
    assert!(matches!(
        plan.render(FramePosition::new(0), Frames(2)),
        Err(ControlTrajectoryError::ResourceLimit {
            resource: ControlTrajectoryResource::RenderedScalars,
            actual: 4,
            maximum: 3
        })
    ));
    let zero_width = ControlTrajectory::new(
        span(0, 8),
        0,
        ControlInterpolation::Linear,
        vec![knot(0, &[])],
        ControlTrajectoryLimits::new(1, 0, Frames(2), 0).unwrap(),
    )
    .unwrap();
    assert!(matches!(
        zero_width.render(FramePosition::new(0), Frames(3)),
        Err(ControlTrajectoryError::ResourceLimit {
            resource: ControlTrajectoryResource::RenderFrames,
            actual: 3,
            maximum: 2
        })
    ));
}

#[test]
fn overflowing_render_shape_is_rejected_without_allocation() {
    let count = (usize::MAX / 2) as u64 + 1;
    let plan = ControlTrajectory::new(
        span(0, count),
        2,
        ControlInterpolation::Hold,
        vec![knot(0, &[0.0, 1.0])],
        ControlTrajectoryLimits::new(1, 2, Frames(count), 2).unwrap(),
    )
    .unwrap();
    assert!(matches!(
        plan.render(FramePosition::new(0), Frames(count)),
        Err(ControlTrajectoryError::ResourceOverflow {
            resource: ControlTrajectoryResource::RenderedScalars
        })
    ));
}

type TrajectoryCase = (u64, usize, u64, bool, Vec<(u64, Vec<f32>)>, Vec<u64>);

fn trajectory_cases() -> impl Strategy<Value = TrajectoryCase> {
    (any::<u64>(), 0usize..5, 1u64..128, any::<bool>())
        .prop_flat_map(|(raw_origin, dim, count, linear)| {
            let origin = raw_origin.min(u64::MAX - count);
            let coordinates = prop::collection::vec(-1.0e12f32..1.0e12f32, dim);
            (
                Just(origin),
                Just(dim),
                Just(count),
                Just(linear),
                coordinates.clone(),
                prop::collection::vec((0u64..count, coordinates), 0..20),
                prop::collection::vec(0u64..=count, 0..32),
            )
        })
        .prop_map(|(origin, dim, count, linear, initial, knots, cuts)| {
            let mut ordered = knots.into_iter().collect::<BTreeMap<_, _>>();
            ordered.insert(0, initial);
            (
                origin,
                dim,
                count,
                linear,
                ordered.into_iter().collect(),
                cuts,
            )
        })
}

fn case_plan(
    origin: u64,
    dim: usize,
    count: u64,
    linear: bool,
    knots: &[(u64, Vec<f32>)],
) -> ControlTrajectory {
    ControlTrajectory::new(
        span(origin, count),
        dim,
        if linear {
            ControlInterpolation::Linear
        } else {
            ControlInterpolation::Hold
        },
        knots
            .iter()
            .map(|(offset, coordinates)| {
                ControlKnot::new(FramePosition::new(origin + offset), coordinates.clone())
            })
            .collect(),
        ControlTrajectoryLimits::new(32, 32 * dim, Frames(128), 128 * dim).unwrap(),
    )
    .unwrap()
}

proptest! {
    #[test]
    fn arbitrary_chunk_partitions_preserve_exact_control_bits(
        (origin, dim, count, linear, knots, mut cuts) in trajectory_cases()
    ) {
        let plan = case_plan(origin, dim, count, linear, &knots);
        let whole = plan.render(FramePosition::new(origin), Frames(count)).unwrap();
        cuts.extend([0, count]);
        cuts.sort_unstable();
        cuts.dedup();
        let mut joined = Vec::new();
        for pair in cuts.windows(2) {
            let chunk = plan.render(
                FramePosition::new(origin + pair[0]),
                Frames(pair[1] - pair[0]),
            ).unwrap();
            prop_assert_eq!(chunk.shape(), &[(pair[1] - pair[0]) as usize, dim]);
            joined.extend(bits(chunk.data()));
        }
        prop_assert_eq!(joined, bits(whole.data()));
    }

    #[test]
    fn translating_a_trajectory_preserves_exact_control_bits(
        (origin, dim, count, linear, knots, _) in trajectory_cases()
    ) {
        let shifted = case_plan(origin, dim, count, linear, &knots);
        let unshifted = case_plan(0, dim, count, linear, &knots);
        let a = shifted.render(FramePosition::new(origin), Frames(count)).unwrap();
        let b = unshifted.render(FramePosition::new(0), Frames(count)).unwrap();
        prop_assert_eq!(bits(a.data()), bits(b.data()));
    }
}
