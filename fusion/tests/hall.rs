//! Direct comparison with the verified example recordings. Only this
//! opt-in integration test opens files under the trusted fixture root.

#[path = "support/face_check.rs"]
mod face_check;

#[path = "support/null_control.rs"]
mod null_control;

#[path = "support/native.rs"]
mod native;

use fusion::geom::{Lattice, Volume};
use fusion::mhd::{
    Frame, Ledger, MAX_IMAGE_BYTES, MAX_LEDGER_BYTES, MAX_SERIES_BYTES, Packet, Run, Samples,
    Series, Sheet, Signal,
};
use hce::{WorkBudget, WorkMeter};
use std::{
    fs::File,
    io::Read,
    path::{Path, PathBuf},
};

fn read(path: &Path, cap: usize) -> Vec<u8> {
    let mut bytes = Vec::new();
    File::open(path)
        .unwrap()
        .take(cap as u64 + 1)
        .read_to_end(&mut bytes)
        .unwrap();
    assert!(bytes.len() <= cap);
    bytes
}

fn meter() -> WorkMeter {
    WorkMeter::new(WorkBudget::new(2_000_000, 2_000_000, 1_000_000))
}

fn experiment(run: Run) -> &'static str {
    if run.is_sheet() { "sheet" } else { "packet" }
}

fn ledger(root: &Path, run: Run) -> Ledger {
    let name = experiment(run);
    let csv = read(&root.join(format!("{name}s1/{name}.csv")), MAX_LEDGER_BYTES);
    Ledger::decode(&csv, &mut meter()).unwrap()
}

fn directory(root: &Path, run: Run) -> PathBuf {
    let name = experiment(run);
    root.join(format!("{name}s1/{name}")).join(run.name())
}

fn final_frame(root: &Path, run: Run) -> Frame {
    let directory = directory(root, run);
    let ledger = ledger(root, run);
    let pvd = read(&directory.join("series.pvd"), MAX_SERIES_BYTES);
    let series = Series::decode(&pvd, &mut meter()).unwrap();
    assert_eq!(series.frames().len(), usize::from(run.frames()));
    let mut tail = None;
    for (i, entry) in series.frames().iter().enumerate() {
        assert_eq!(entry.time(), i as f64 * 0.25);
        let bytes = read(&directory.join(entry.file()), MAX_IMAGE_BYTES);
        let frame = Frame::decode(&bytes, &mut meter()).unwrap();
        assert_eq!(frame.grid().extents(), run.extents());
        assert_eq!(frame.origin(), [0.; 3]);
        assert_eq!(frame.spacing(), [1.; 3]);
        assert_eq!(field(&frame).len(), frame.grid().cells() as usize);
        assert_eq!(current(&frame).len(), field(&frame).len());
        let observation = ledger.observe(run, *entry, &frame, &mut meter()).unwrap();
        assert_eq!(usize::from(observation.step()), i);
        assert_eq!(observation.run(), run);
        assert!(observation.report().reported_paired);
        if let Signal::Sheet { flux, change, .. } = observation.report().signal {
            verify_sheet(&frame, flux, change);
            assert!((observation.flux().center - flux).abs() < 1e-13);
        } else {
            let packet = Packet::reconstruct(&frame, &mut meter()).unwrap();
            face_check::verify(&frame, packet.face_fluxes(), 2e-7);
        }
        tail = Some(frame);
    }
    tail.unwrap()
}

fn verify_sheet(frame: &Frame, flux: f64, change: f64) {
    let sheet = Sheet::reconstruct(frame, &mut meter()).unwrap();
    let psi = sheet.x_to_o_flux();
    let levels = [
        sheet.potential()[32 + 64 * 16] as f32,
        sheet.potential()[32 + 64 * 48] as f32,
    ];
    let style = fusion::render::SheetStyle {
        levels: &levels,
        emphasized: 2,
        lic_steps: 28,
        zero_contour: true,
        ticks: true,
        harris_sites: true,
        ..fusion::render::SheetStyle::new(0.15)
    };
    let mut work = WorkMeter::new(WorkBudget::new(44_000_000, 32, 22_000_000));
    let draw = style.draw(&sheet, [585; 2]).run((), &mut work).unwrap();
    let [axial, potential, increments, contours] = draw.storage();
    assert_eq!(axial, sheet.axial_field());
    assert!(increments.iter().copied().eq(sheet.planar_increments()));
    assert_eq!(contours, [potential[32 + 65 * 16], potential[32 + 65 * 48]]);
    assert!((psi - flux).abs() < 1e-13);
    assert!((psi - 2. - change).abs() < 1e-13);
    face_check::verify(frame, sheet.face_fluxes(), 1.2e-7);
    for (value, measured) in sheet.axial_field().iter().zip(field(frame)) {
        assert_eq!(*value, measured[2] as f32);
    }
}

fn field(f: &Frame) -> &[[f64; 3]] {
    let Some(Samples::Vector(v)) = f.samples("magnetic_field") else {
        panic!("missing B")
    };
    v
}

fn current(f: &Frame) -> &[f64] {
    let Some(Samples::Scalar(v)) = f.samples("current_density_magnitude") else {
        panic!("missing |J|")
    };
    v
}

#[test]
#[ignore = "set FUSION_HALL_DIR to the trusted directory containing sheets1 and packets1"]
fn all_five_recordings_preserve_the_physical_comparisons() {
    let root = PathBuf::from(std::env::var_os("FUSION_HALL_DIR").expect("fixture root"));
    let [resistive, hall] = [Run::Resistive, Run::Hall].map(|run| final_frame(&root, run));
    assert!(field(&resistive).iter().all(|b| b[2] == 0.0));
    let peak = field(&hall).iter().map(|b| b[2].abs()).fold(0.0, f64::max);
    assert!((peak - 0.141_219_033_357_126_6).abs() < 1e-15);
    let [alfven, uniform, inclusion] =
        [Run::Alfven, Run::Uniform, Run::Inclusion].map(|run| final_frame(&root, run));
    assert!(field(&alfven).iter().all(|b| b[2].abs() < 1e-12));
    let (i, contrast) = field(&inclusion)
        .iter()
        .zip(field(&uniform))
        .map(|(a, b)| {
            a.iter()
                .zip(b)
                .map(|(x, y)| (x - y) * (x - y))
                .sum::<f64>()
                .sqrt()
        })
        .enumerate()
        .max_by(|a, b| a.1.total_cmp(&b.1))
        .unwrap();
    assert_eq!(i, 3835);
    assert!((contrast - 0.045_521_429_384_078_36).abs() < 1e-15);

    // Use the centers themselves as vertices. No values are extrapolated.
    let grid = Lattice::new(inclusion.grid().extents().map(|n| n - 1)).unwrap();
    let vertices: Vec<_> = (0..grid.vertices())
        .map(|i| grid.position(i).unwrap().map(|x| x as f32 + 0.5))
        .collect();
    let cells = grid.tetrahedra().run((), &mut meter()).unwrap();
    assert_eq!((vertices.len(), cells.len()), (8192, 41850));
    let j: Vec<_> = current(&inclusion).iter().map(|&v| v as f32).collect();
    let shell = Volume {
        positions: &vertices,
        tetrahedra: &cells,
        values: &j,
        vectors: None,
    }
    .contour(0.016)
    .run((), &mut meter())
    .unwrap();
    // Independent clipping with the other quadrilateral diagonal gives
    // the same area to the displayed precision.
    assert_eq!(shell.triangles().len(), 4_400);
    assert!((shell.area().to_f64() - 547.540_752_514_013).abs() < 1e-9);
    println!(
        "129 frames, peak |Bz| {peak} T, peak vector contrast {contrast} T, shell {} triangles, area {} m^2",
        shell.triangles().len(),
        shell.area().to_f64()
    );
}
