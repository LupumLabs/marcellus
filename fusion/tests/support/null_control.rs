//! Quantify a projection artifact independently of the optical transfer.

use super::{meter, read};
use fusion::geom::{FaceField, cube};
use fusion::mhd::{Frame, MAX_IMAGE_BYTES, MAX_SERIES_BYTES, Samples, Series, Sheet};
use hce::Verdict;
use std::path::PathBuf;

#[test]
#[ignore = "set FUSION_HALL_DIR to the verified recordings"]
fn a_planar_control_stays_planar_in_every_parent_restriction() {
    let root =
        PathBuf::from(std::env::var_os("FUSION_HALL_DIR").unwrap()).join("sheets1/sheet/resistive");
    let bytes = read(&root.join("series.pvd"), MAX_SERIES_BYTES);
    let series = Series::decode(&bytes, &mut meter()).unwrap();
    let mut tets = 0;
    let mut shifted = 0;
    let mut peak = 0_f64;
    let chains = cube().map(|t| {
        let center =
            core::array::from_fn(|k| t.vertices().iter().filter(|p| p[k]).count() as f64 / 4.);
        (t, center)
    });
    for entry in series.frames() {
        let bytes = read(&root.join(entry.file()), MAX_IMAGE_BYTES);
        let frame = Frame::decode(&bytes, &mut meter()).unwrap();
        let Some(Samples::Vector(b)) = frame.samples("magnetic_field") else {
            panic!()
        };
        assert!(b.iter().all(|v| v[2] == 0.));
        let sheet = Sheet::reconstruct(&frame, &mut meter()).unwrap();
        let mut work = meter();
        let faces = FaceField::new(frame.grid(), [1.; 3], sheet.face_fluxes(), &mut work).unwrap();
        let Verdict::Certified(field) = faces.verify_closure(&mut work) else {
            panic!()
        };
        for y in 0..64 {
            for x in 0..64 {
                let cell = [x, y, 0];
                let parent = field.rt0(cell, &mut work).unwrap();
                for (t, p) in chains {
                    assert_eq!(parent.at(p).unwrap()[2], 0.);
                    let projected = field.vector(cell, t, &mut work).unwrap()[2];
                    tets += 1;
                    shifted += usize::from(projected != 0.);
                    peak = peak.max(projected.abs());
                }
            }
        }
    }
    assert_eq!((tets, shifted), (811_008, 270_336));
    assert_eq!(peak, 0.003_202_438_354_492_187_5);
    println!(
        "Planar Bz preserved in {tets} tetrahedra. {shifted} Whitney projections leave the plane. Peak {peak} T."
    );
}
