//! Exact event order, single ownership, barycentric interpolation and ray budgets.
use fusion::geom::{Chord, GeometryError, Lattice, Ray, RayError};
use hce::{WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;

fn trace(extents: [u32; 3], origin: [f32; 3], direction: [f32; 3]) -> Vec<Chord> {
    let grid = Lattice::new(extents).unwrap();
    grid.chords()
        .run(
            Ray::new(origin, direction).unwrap(),
            &mut WorkMeter::new(WorkBudget::UNBOUNDED),
        )
        .unwrap()
}

fn position(grid: Lattice, segment: &Chord, weights: [f64; 4]) -> [f64; 3] {
    core::array::from_fn(|k| {
        segment
            .indices
            .into_iter()
            .zip(weights)
            .map(|(index, w)| f64::from(grid.position(index).unwrap()[k]) * w)
            .sum()
    })
}

#[test]
fn a_diagonal_through_grid_corners_owns_each_crossing_once() {
    let ray = trace([3; 3], [-1.; 3], [1.; 3]);
    assert_eq!(ray.len(), 3);
    for (i, c) in ray.iter().enumerate() {
        let start = 21 * i as u32;
        assert_eq!(c.indices, [start, start + 1, start + 5, start + 21]);
        assert_eq!(c.entry, [1., 0., 0., 0.]);
        assert_eq!(c.exit, [0., 0., 0., 1.]);
        assert_eq!(c.length, 3_f64.sqrt());
    }
}

#[test]
fn axis_rays_split_only_at_distinct_local_ties() {
    let chords = trace([2; 3], [-1., 0.75, 0.25], [1., 0., -0.]);
    assert_eq!(chords.len(), 6);
    for i in 0..2 {
        let [a, b, c] = chords[3 * i..3 * i + 3] else {
            panic!()
        };
        assert_eq!([a.length, b.length, c.length], [0.25, 0.5, 0.25]);
        assert_eq!(a.entry, [0.25, 0.5, 0.25, 0.]);
        assert_eq!(c.exit, [0., 0.25, 0.5, 0.25]);
    }
    let parallel = trace([2; 3], [0., 1., 2.], [4., 0., 0.]);
    assert_eq!(parallel.len(), 2);
    assert_eq!(parallel[0].indices[0], 12);
    assert_eq!(parallel[1].indices[0], 13);
    assert_eq!(parallel[0].length, 1.);
    let seam = trace([2; 3], [0., 2., 1.], [1., 0., 0.]);
    let zero = trace([2; 3], [0., 0., 1.], [1., 0., 0.]);
    assert_eq!(seam.len(), zero.len());
    for (a, b) in seam.iter().zip(zero) {
        assert_eq!(a.length, b.length);
    }
}

#[test]
fn a_near_grazing_chord_survives_large_translations_and_subnormal_motion() {
    // Direct division produces identical entry and exit times in binary64.
    for speed in [f32::from_bits(1), 1., f32::MAX] {
        let chords = trace([1; 3], [-f32::MAX, 0.5, 0.5], [speed, 0., 0.]);
        assert_eq!(chords.len(), 2);
        for c in chords {
            assert!((c.length - 0.5).abs() <= f64::EPSILON);
        }
    }
    let y = 0.5_f32;
    let z = y.next_up();
    let ray = trace([1; 3], [0., y, z], [1., 0., 0.]);
    assert_eq!(ray.len(), 3);
    assert_eq!(ray[1].length, f64::from(z - y));
    // Enter through x = 0 just below y = 1.
    let ray = trace([1; 3], [-1., -f32::from_bits(1), 0.25], [1., 1., 0.]);
    assert_eq!(ray.len(), 1);
    assert_eq!(ray[0].length, f64::from(f32::from_bits(1)) * 2_f64.sqrt());
    assert!(trace([1; 3], [-1., 0., 0.25], [1., 1., 0.]).is_empty());
}

#[test]
fn a_slope_below_half_an_ulp_changes_the_nearest_endpoint_weights() {
    // At x = y, x = (3/4) / (1 + 3 * 2^-55). Rounding the slope
    // first would leave x at 3/4 and shift the first weight by an ulp.
    let d = 3. * 2_f32.powi(-55);
    let path = trace([1; 3], [0., 0.75, 0.], [1., -d, 0.]);
    assert_eq!(path.len(), 2);
    let tie = [0.25_f64.next_up(), 0., 0.75_f64.next_down(), 0.];
    assert_eq!(path[0].exit, tie);
    assert_eq!(path[1].entry, tie);
    assert_eq!(path[0].length, tie[2]);
    assert_eq!(path[1].length, tie[0]);
}

#[test]
fn a_ray_on_an_interior_corner_owns_only_the_forward_segment() {
    for x in [-1., 1.] {
        for y in [-1., 1.] {
            for z in [-1., 1.] {
                let grid = Lattice::new([2; 3]).unwrap();
                let direction = [x, y, z];
                let path = trace(grid.extents(), [1.; 3], direction);
                let start = direction.map(|d| u32::from(d > 0.));
                assert!(
                    path.iter()
                        .all(|s| grid.position(s.indices[0]) == Some(start))
                );
                let first = path.first().unwrap();
                let last = path.last().unwrap();
                assert_eq!(position(grid, first, first.entry), [1.; 3]);
                let corner = direction.map(|d| 1. + f64::from(d));
                assert_eq!(position(grid, last, last.exit), corner);
                assert_eq!(path.iter().map(|s| s.length).sum::<f64>(), 3_f64.sqrt());
            }
        }
    }
}

#[test]
fn four_subchords_cover_one_cell_without_crossing_an_implicit_facet() {
    let grid = Lattice::new([1; 3]).unwrap();
    let chords = trace([1; 3], [0., 0.4, 0.9], [1., 0.25, -0.5]);
    assert_eq!(chords.len(), 4);
    for pair in chords.windows(2) {
        let a = position(grid, &pair[0], pair[0].exit);
        let b = position(grid, &pair[1], pair[1].entry);
        for k in 0..3 {
            assert!((a[k] - b[k]).abs() <= f64::EPSILON);
        }
    }
}

#[test]
fn short_hits_on_long_grids_only_reserve_the_clipped_span() {
    let shape = [131_071, 1, 1];
    for (o, d) in [
        ([65536., -1., 0.], [0., 1., 0.]),
        ([65536., 0., 0.], [1., 1., 0.]),
        ([65536., 1., 0.], [-1., -1., 0.]),
        ([-f32::MAX, -f32::MAX, 0.], [1., 1., 0.]),
    ] {
        let path = trace(shape, o, d);
        assert_eq!(path.len(), 1);
        assert!(path.capacity() <= 4);
    }
    let mut ray = [0.125, 0., 0.];
    for d in [[2., 1., 0.], [-2., 1., 0.]] {
        if d[0] < 0. {
            ray[0] += 2.;
        }
        let path = trace(shape, ray, d);
        assert!(path.capacity() <= 12);
        let total: f64 = path.iter().map(|s| s.length).sum();
        assert!((total - 5_f64.sqrt()).abs() < 1e-14);
    }
}

#[test]
fn invalid_and_missing_rays_have_distinct_outcomes_and_bounded_cost() {
    for (o, d) in [
        ([0.; 3], [0.; 3]),
        ([0.; 3], [f32::NAN, 0., 0.]),
        ([f32::INFINITY; 3], [1.; 3]),
    ] {
        assert!(matches!(Ray::new(o, d), Err(RayError::Invalid)));
    }
    let grid = Lattice::new([31, 15, 15]).unwrap();
    let miss = Ray::new([-1.; 3], [-1., 0., 0.]).unwrap();
    let mut exact = WorkMeter::new(WorkBudget::new(3, 59, 236));
    assert!(grid.chords().run(miss, &mut exact).unwrap().is_empty());
    assert_eq!(exact.remaining(), WorkUsage::ZERO);
    for (r, n, a) in [(2, 59, 236), (3, 58, 236), (3, 59, 235)] {
        let mut short = WorkMeter::new(WorkBudget::new(r, n, a));
        assert!(matches!(
            grid.chords().run(miss, &mut short),
            Err(RayError::Geometry(GeometryError::Budget(_)))
        ));
        assert_eq!(short.used(), WorkUsage::ZERO);
    }
}

proptest! {
    #[test]
    fn every_finite_direction_from_the_interior_keeps_shared_vertex_weights(
        bits in any::<[u32; 3]>(),
        offset in any::<[u16; 3]>()
    ) {
        let direction = bits.map(f32::from_bits);
        prop_assume!(direction != [0.; 3] && direction.iter().all(|x| x.is_finite()));
        let origin = offset.map(|u| (f32::from(u)+0.5)*3./65536.);
        let path = trace([3; 3], origin, direction);
        prop_assert!((1..=28).contains(&path.len()));
        let support = |s: &Chord, weights: [f64; 4]| {
            s.indices.into_iter().zip(weights).filter(|(_, x)| *x>0.).collect::<Vec<_>>()
        };
        let mut last = None;
        for c in path {
            prop_assert!(c.length>0. && c.length.is_finite());
            if let Some(end) = last {
                prop_assert_eq!(end,support(&c,c.entry));
            }
            for w in [c.entry,c.exit] {
                prop_assert!(w.iter().all(|x| (0.0..=1.).contains(x)));
                prop_assert!((w.into_iter().sum::<f64>()-1.).abs()<=2.*f64::EPSILON);
            }
            last = Some(support(&c,c.exit));
        }
    }

    #[test]
    fn reversal_preserves_chords_and_integrates_an_affine_scalar(
        widths in prop::array::uniform3(1_u8..=7),
        direction in prop::array::uniform3(-7_i8..=7),
        offsets in any::<[u8;3]>()
    ){
        prop_assume!(direction!=[0;3]);
        let d=direction.map(f32::from);
        let extents=widths.map(u32::from);
        let grid=Lattice::new(extents).unwrap();
        let center:[f32;3]=core::array::from_fn(|k|f32::from(widths[k])*(f32::from(offsets[k])+0.5)/256.);
        let a=core::array::from_fn(|k|center[k]-8.*d[k]);
        let b=core::array::from_fn(|k|center[k]+8.*d[k]);
        let forward=trace(extents,a,d);
        let reverse=trace(extents,b,d.map(|v|-v));
        prop_assert_eq!(forward.len(),reverse.len());
        prop_assert!(!forward.is_empty());
        prop_assert!(forward.len()<=4*(extents.iter().sum::<u32>()-2) as usize);
        let mut near=0_f64;
        let mut far=16_f64;
        for k in 0..3 {
            if d[k]!=0.{
                let lo=-f64::from(a[k])/f64::from(d[k]);
                let hi=(f64::from(widths[k])-f64::from(a[k]))/f64::from(d[k]);
                near=near.max(lo.min(hi));
                far=far.min(lo.max(hi));
            }
        }
        let length=(far-near)*d.iter().map(|&v|f64::from(v).powi(2)).sum::<f64>().sqrt();
        let scalar=|[x,y,z]:[f64;3]| 1.+x+2.*y+3.*z;
        let at=|t:f64| core::array::from_fn(|k|f64::from(a[k])+t*f64::from(d[k]));
        let mut integral=0.;
        let mut total=0.;
        let mut point=at(near);
        for (c,r) in forward.iter().zip(reverse.iter().rev()){
            prop_assert_eq!(c.indices,r.indices);
            prop_assert_eq!(c.entry,r.exit);
            prop_assert_eq!(c.exit,r.entry);
            prop_assert_eq!(c.length,r.length);
            let entry=position(grid,c,c.entry);
            let exit=position(grid,c,c.exit);
            for k in 0..3 {prop_assert!((point[k]-entry[k]).abs()<2e-14);}
            point=exit;
            total+=c.length;
            integral+=c.length*0.5*(scalar(entry)+scalar(exit));
        }
        prop_assert!((total-length).abs()<5e-14);
        prop_assert!((integral-0.5*length*(scalar(at(near))+scalar(at(far)))).abs()<2e-12);
    }
}
