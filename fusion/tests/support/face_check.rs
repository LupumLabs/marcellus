//! Independent checks in x-fastest, positive-face orientation.

use fusion::geom::{FaceField, cube};
use fusion::mhd::{Frame, Samples};
use hce::{WorkBudget, WorkMeter};

pub fn verify(frame: &Frame, fluxes: &[f32], tolerance: f64) {
    let Some(Samples::Vector(cell)) = frame.samples("magnetic_field") else {
        panic!("missing B")
    };
    let dims = frame.grid().extents().map(|v| v as usize);
    let [nx, ny, nz] = dims;
    let mut meter = WorkMeter::new(WorkBudget::UNBOUNDED);
    let faces = FaceField::new(frame.grid(), [1.; 3], fluxes, &mut meter).unwrap();
    for (i, measured) in cell.iter().enumerate() {
        let p = [i % nx, (i / nx) % ny, i / (nx * ny)];
        let mut offset = 0;
        let mut net = 0.;
        for axis in 0..3 {
            let mut shape = dims;
            shape[axis] += 1;
            let [w, h, d] = shape;
            let get = |coordinate: usize| {
                let mut q = p;
                q[axis] = coordinate;
                f64::from(fluxes[offset + q[0] + w * (q[1] + h * q[2])])
            };
            let lo = get(p[axis]);
            let hi = get(p[axis] + 1);
            if p[axis] == 0 {
                assert_eq!(lo, get(dims[axis]));
            }
            assert!(
                (0.5 * (lo + hi) - measured[axis]).abs() <= tolerance,
                "cell {i}, axis {axis}"
            );
            net += hi - lo;
            offset += w * h * d;
        }
        assert_eq!(net, 0., "cell {i}");
    }
    for pos in [[0; 3], [nx / 2, ny / 2, nz / 2], [nx - 1, ny - 1, nz - 1]] {
        for tet in cube() {
            let lifted = faces.lift(pos.map(|v| v as u32), tet, &mut meter).unwrap();
            assert!(lifted.net_flux().sixfold().is_zero());
        }
    }
}
