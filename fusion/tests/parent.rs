//! Metric, restriction, closure and energy laws for parent-cell fluxes.

use fusion::geom::{
    Axis, ClosedFaces, EnergyModel::*, FaceField, GeometryError, Lattice, StreamField, TraceError,
    Tracer, cube,
};
use hce::{ExactSum64, Verdict, WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;

fn meter() -> WorkMeter {
    WorkMeter::new(WorkBudget::UNBOUNDED)
}

fn closed(data: &[f32], spacing: [f32; 3]) -> ClosedFaces<'_> {
    let grid = Lattice::new([1; 3]).unwrap();
    let field = FaceField::new(grid, spacing, data, &mut meter()).unwrap();
    let Verdict::Certified(closed) = field.verify_closure(&mut meter()) else {
        panic!("unbalanced")
    };
    closed
}

#[test]
fn the_parent_preserves_a_planar_null_across_both_diagonal_choices() {
    let f = [0., 1., 0., -1., 0., 0.];
    let b = closed(&f, [1.; 3]);
    let parent = b.rt0([0; 3], &mut meter()).unwrap();
    let mut off_plane = 0;
    for t in cube() {
        let v = b.vector([0; 3], t, &mut meter()).unwrap();
        off_plane += usize::from(v[2] != 0.);
        let center =
            core::array::from_fn(|k| t.vertices().iter().filter(|p| p[k]).count() as f64 / 4.);
        assert_eq!(parent.at(center).unwrap(), [center[0], -center[1], 0.]);
    }
    assert_eq!(off_plane, 2);
    for p in [[0.; 3], [1.; 3], [0.5; 3], [0.1, 0.4, 0.53]] {
        assert_eq!(parent.at(p).unwrap(), [p[0], -p[1], 0.]);
    }
    assert_eq!(parent.at([f64::NAN; 3]), Err(GeometryError::Outside));
    let tracer = Tracer::new(StreamField::Rt0(b), None, &mut meter()).unwrap();
    let path = tracer
        .trace(0.05, 8)
        .run([0.5, 0.3, 0.4], &mut meter())
        .unwrap();
    assert_eq!(path.len(), 9);
    assert!(path.iter().all(|p| p[2] == 0.4));
}

#[test]
fn rt0_stops_before_skipping_a_null_in_either_direction() {
    // B = (1 - 2x, 2y - 1, 0). Both samples point forward even
    // though the null is between the midpoint and the proposed end.
    let b = closed(&[1., -1., -1., 1., 0., 0.], [1.; 3]);
    let tracer = Tracer::new(StreamField::Rt0(b), None, &mut meter()).unwrap();
    for (step, seed) in [
        (0.5, [0.125, 0.5, 0.5]),
        (0.5, [0.875, 0.5, 0.5]),
        (-0.5, [0.5, 0.125, 0.5]),
        (-0.5, [0.5, 0.875, 0.5]),
        (0.5, [0., 0.5, 0.5]),
    ] {
        assert_eq!(
            tracer.trace(step, 1).run(seed, &mut meter()).unwrap(),
            [seed]
        );
    }
    let near = [0.125, 0.5_f64.next_up(), 0.5];
    let path = tracer.trace(0.5, 1).run(near, &mut meter()).unwrap();
    assert_eq!(path.len(), 2);
    assert!(path[1][0] > 0.5 && path[1][1] > 0.5);
}

#[test]
fn a_null_in_the_next_cell_ends_the_step_before_the_crossing() {
    let grid = Lattice::new([2, 1, 1]).unwrap();
    for sign in [-1., 1.] {
        // Constant up to x = 1, then a null at (9/8, 1/2, z).
        let f = [1., 1., -7., 0., -4., 0., 4., 0., 0., 0., 0.].map(|x| sign * x);
        let field = FaceField::new(grid, [1.; 3], &f, &mut meter()).unwrap();
        let Verdict::Certified(b) = field.verify_closure(&mut meter()) else {
            panic!()
        };
        let tracer = Tracer::new(StreamField::Rt0(b), None, &mut meter()).unwrap();
        let seed = [0.75, 0.5, 0.5];
        assert_eq!(
            tracer
                .trace(0.5 * f64::from(sign), 1)
                .run(seed, &mut meter())
                .unwrap(),
            [seed]
        );
    }
}

#[test]
fn rt0_reserves_both_segment_boxes_before_advancing() {
    let grid = Lattice::new([2; 3]).unwrap();
    let field = FaceField::new(grid, [1.; 3], &[1.; 36], &mut meter()).unwrap();
    let Verdict::Certified(b) = field.verify_closure(&mut meter()) else {
        panic!()
    };
    let tracer = Tracer::new(StreamField::Rt0(b), Some(&[1; 8]), &mut meter()).unwrap();
    let mut paid = WorkMeter::new(WorkBudget::new(125, 18, 54));
    let path = tracer.trace(0.5, 1).run([0.9; 3], &mut paid).unwrap();
    assert_eq!(paid.remaining(), WorkUsage::ZERO);
    assert_eq!(path.len(), 2);
    assert!(path[1].iter().all(|x| *x > 1.));
    for (r, n, a) in [(124, 18, 54), (125, 17, 54), (125, 18, 53)] {
        let mut short = WorkMeter::new(WorkBudget::new(r, n, a));
        assert!(matches!(
            tracer.trace(0.5, 1).run([0.9; 3], &mut short),
            Err(TraceError::Geometry(GeometryError::Budget(_)))
        ));
        assert_eq!(short.used(), WorkUsage::ZERO);
    }
}

#[test]
fn restrict_to_oriented_child_tiles_before_any_display_rounding() {
    let b = closed(&[1., 5., 0., -4., 1., 1.], [2., 3., 4.]);
    let parent = b.rt0([0; 3], &mut meter()).unwrap();
    assert_eq!(parent.at([0.5; 3]).unwrap(), [3. / 12., -2. / 8., 1. / 6.]);
    assert_eq!(parent.tile_flux(Axis::X, 1, 1).unwrap().to_f64(), 0.75);
    assert_eq!(parent.tile_flux(Axis::Y, 1, 2).unwrap().to_f64(), -1.);
    assert_eq!(parent.tile_flux(Axis::X, 25, 1), None);
    assert_eq!(parent.tile_flux(Axis::X, 1, 3), None);
    assert!(matches!(
        b.unit_energy([0.; 3], &mut meter()),
        Err(GeometryError::NonUnit(Axis::X))
    ));
}

#[test]
fn exact_energies_separate_variation_from_the_physical_guide() {
    let b = closed(&[0., 2., 1., -1., 0., 0.], [1.; 3]);
    let mut exact = WorkMeter::new(WorkBudget::new(6, 1, 39));
    let energy = b.unit_energy([1., 0., 0.], &mut exact).unwrap();
    assert_eq!(exact.remaining(), WorkUsage::ZERO);
    for (model, scaled) in [
        (CellMean, 0.),
        (BoxAffine, 24.),
        (KuhnWhitney, 56.),
        (Staggered, 72.),
    ] {
        assert_eq!(
            energy.numerator(model),
            ExactSum64::from_f64(scaled).unwrap()
        );
        assert_eq!(energy.value(model), scaled / 72.);
    }
    let mut short = WorkMeter::new(WorkBudget::new(6, 1, 38));
    assert!(matches!(
        b.unit_energy([0.; 3], &mut short),
        Err(GeometryError::Budget(_))
    ));
    assert_eq!(short.used(), WorkUsage::ZERO);
    assert!(matches!(
        b.unit_energy([0., f32::NAN, 0.], &mut meter()),
        Err(GeometryError::NonFinite { at: 1 })
    ));
}

#[test]
fn restriction_keeps_subnormal_variation_at_large_background() {
    let d = f32::from_bits(1);
    let faces = [f32::MAX, f32::MAX, 0., d, 0., -d];
    let b = closed(&faces, [1.; 3]);
    let e = b.unit_energy([f32::MAX, 0., 0.], &mut meter()).unwrap();
    assert_eq!(e.value(Staggered), f64::from(d).powi(2) / 2.);
    let parent = b.rt0([0; 3], &mut meter()).unwrap();
    assert_eq!(
        parent.tile_flux(Axis::Y, 24, 1).unwrap().to_f64(),
        f64::from(d) * 2_f64.powi(-72)
    );
}

#[test]
fn a_subnormal_position_is_scaled_before_rounding_the_restriction() {
    let h = f32::from_bits(1);
    let data = [0., h, 0., -h, 0., 0.];
    let field = closed(&data, [h; 3]);
    let parent = field.rt0([0; 3], &mut meter()).unwrap();
    let t = f64::from_bits(1);
    let x = t / f64::from(h);
    assert_eq!(parent.at([t, t, 0.]).unwrap(), [x, -x, 0.]);
}

#[test]
fn round_the_energy_after_dividing_its_exact_numerator() {
    let b = closed(&[1., 0., 0., 1., 0., 0.], [1.; 3]);
    let guide = 67_108_864.;
    let energy = b.unit_energy([guide, 0., 0.], &mut meter()).unwrap();
    // The exact result is 2^51 - 2^25 + 1/3. Rounding the numerator
    // first moves the final result one ulp above its nearest value.
    let whole = (1_u64 << 51) - (1_u64 << 25);
    assert_eq!(energy.value(BoxAffine), whole as f64 + 0.25);
}

#[test]
fn multi_cell_energy_counts_each_parent_once() {
    let grid = Lattice::new([2, 2, 1]).unwrap();
    let mut data = [0.; 20];
    data[..6].fill(1.);
    data[6..12].fill(2.);
    let field = FaceField::new(grid, [1.; 3], &data, &mut meter()).unwrap();
    let Verdict::Certified(b) = field.verify_closure(&mut meter()) else {
        panic!()
    };
    let energy = b.unit_energy([0.; 3], &mut meter()).unwrap();
    for model in [CellMean, BoxAffine, KuhnWhitney, Staggered] {
        assert_eq!(energy.value(model), 10.);
    }
}

proptest! {
    #[test]
    fn non_dyadic_nulls_are_compared_before_rounding(
        a in 1_i32..=10000, b in 1_i32..=10000, start in 0_i32..=127
    ) {
        prop_assume!(256*a > start*(a+b));
        let h = (a+b) as f32 * 0.5;
        let f = [a as f32, -(b as f32), -h, h, 0., 0.];
        let field = closed(&f, [1.;3]);
        let tracer = Tracer::new(StreamField::Rt0(field), None, &mut meter()).unwrap();
        let seed = [f64::from(start)/256.,0.5,0.5];
        let path = tracer.trace(0.5,1).run(seed,&mut meter()).unwrap();
        prop_assert_eq!(path.len()==1, 256*a <= (start+128)*(a+b));
    }

    #[test]
    fn child_net_is_zero_and_external_tiles_recover_each_parent_face(
        [x,y,z,p,q] in any::<[i16;5]>(),depth in 1_u8..=24,
        address in any::<[u32;3]>(),
    ){
        let [x,y,z,p,q]=[x,y,z,p,q].map(f32::from);
        let faces=[x,x+p,y,y+q,z,z-p-q];
        let b=closed(&faces,[1.;3]);
        let parent=b.rt0([0;3],&mut meter()).unwrap();
        let n=1_u32<<depth;
        let mut net=ExactSum64::ZERO;
        for axis in [Axis::X,Axis::Y,Axis::Z]{
            let k=axis.index();
            let plane=address[k]%n;
            net.add_exact(&parent.tile_flux(axis,depth,plane+1).unwrap()).unwrap();
            net.sub_exact(&parent.tile_flux(axis,depth,plane).unwrap()).unwrap();
            for endpoint in [0,1]{
                let tile=parent.tile_flux(axis,depth,n*endpoint).unwrap();
                let target=faces[2*k+endpoint as usize];
                prop_assert_eq!(tile.to_f64()*f64::from(n).powi(2),f64::from(target));
            }
        }
        prop_assert!(net.is_zero());
    }

    #[test]
    fn energies_match_independent_quadrature_and_six_whitney_fields(
        [x,y,z,p,q] in any::<[i16;5]>(),guide in any::<[i8;3]>(),
    ){
        let [x,y,z,p,q]=[x,y,z,p,q].map(f32::from);
        let faces=[x,x+p,y,y+q,z,z-p-q];
        let b=closed(&faces,[1.;3]);
        let energy=b.unit_energy(guide.map(f32::from),&mut meter()).unwrap();
        let parent=b.rt0([0;3],&mut meter()).unwrap();
        let density=|v:[f64;3]|0.5*v.into_iter().zip(guide).map(|(x,g)|(x-f64::from(g)).powi(2)).sum::<f64>();
        let mean=density(parent.at([0.5;3]).unwrap());
        let lo=density(parent.at([0.;3]).unwrap());
        let hi=density(parent.at([1.;3]).unwrap());
        let whitney=cube().map(|t|density(b.vector([0;3],t,&mut meter()).unwrap())).into_iter().sum::<f64>()/6.;
        prop_assert_eq!(mean,energy.value(CellMean));
        prop_assert_eq!((lo+4.*mean+hi)/6.,energy.value(BoxAffine));
        prop_assert_eq!((lo+hi)/2.,energy.value(Staggered));
        prop_assert!((whitney-energy.value(KuhnWhitney)).abs()<=6.*f64::EPSILON*whitney);
    }
}
