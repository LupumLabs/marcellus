//! Read only the pre-verified native fixture's three interleaved fluxes.
//! The fixture owner verifies the bundle digests before this opt-in test.

use super::{directory, experiment, ledger, meter, read};
use fusion::mhd::{FluxEstimate, Frame, MAX_IMAGE_BYTES, MAX_SERIES_BYTES, Run, Series};
use hce::ExactSum64;
use std::path::{Path, PathBuf};

fn faces(folder: &Path, run: Run, step: u8) -> Vec<[f64; 3]> {
    let n = run.extents().into_iter().product::<u32>() as usize;
    let stem = format!("{}/{}", experiment(run), run.name());
    let path = folder.join(&stem).join(format!("frame-{step:04}.mhdstate"));
    let bytes = read(&path, 104 + 56 * n);
    assert_eq!(bytes.len(), 104 + 56 * n);
    let u64_at = |i: usize| u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap());
    assert_eq!(&bytes[..8], b"MHDSTATE");
    assert_eq!(u64_at(8), 1 | (3 << 32));
    assert_eq!(u64_at(16), n as u64);
    let models = read(&folder.join("MODELS.txt"), 4096);
    let model = bytes[24..56]
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    let expected = format!("{model}  {stem}");
    assert!(
        std::str::from_utf8(&models)
            .unwrap()
            .lines()
            .any(|s| s == expected)
    );
    assert_eq!(f64::from_bits(u64_at(56)), f64::from(step) * 0.25);
    assert_eq!(u64_at(64), u64::from(step));
    (0..n)
        .map(|i| {
            std::array::from_fn(|d| {
                let value = f64::from_bits(u64_at(72 + 24 * n + 24 * i + 8 * d));
                assert!(value.is_finite());
                value
            })
        })
        .collect()
}

fn cut(run: Run, field: &[[f64; 3]]) -> ExactSum64 {
    let mut total = ExactSum64::ZERO;
    if run.is_sheet() {
        for face in &field[16 * 64..16 * 64 + 32] {
            total.sub(face[1]).unwrap();
        }
    } else {
        for k in 6..10 {
            for j in 6..10 {
                total.add(field[28 + 32 * (j + 16 * k)][0]).unwrap();
            }
        }
    }
    total
}

fn check(estimate: FluxEstimate, mut native: ExactSum64) {
    native.sub(estimate.center).unwrap();
    if native.is_negative() {
        native.negate().unwrap();
    }
    assert!(native <= ExactSum64::from_f64(estimate.radius).unwrap());
}

fn frame(root: &Path, run: Run, step: u8) -> Frame {
    let path = directory(root, run).join(format!("frame-{step:04}.vti"));
    Frame::decode(&read(&path, MAX_IMAGE_BYTES), &mut meter()).unwrap()
}

#[test]
#[ignore = "set FUSION_HALL_DIR and FUSION_CT_DIR to verified recordings and native reference roots"]
fn native_fluxes_are_inside_the_signed_readout_intervals() {
    let root = PathBuf::from(std::env::var_os("FUSION_HALL_DIR").unwrap());
    let folder = PathBuf::from(std::env::var_os("FUSION_CT_DIR").unwrap()).join("native");
    let mut counts = [0; 2];
    let mut peak = (0, 0_f64);
    for run in [
        Run::Resistive,
        Run::Hall,
        Run::Alfven,
        Run::Uniform,
        Run::Inclusion,
    ] {
        let table = ledger(&root, run);
        let pvd = read(&directory(&root, run).join("series.pvd"), MAX_SERIES_BYTES);
        let series = Series::decode(&pvd, &mut meter()).unwrap();
        for step in 0..run.frames() {
            let entry = series.frames()[usize::from(step)];
            let samples = frame(&root, run, step);
            let obs = table.observe(run, entry, &samples, &mut meter()).unwrap();
            let installed = faces(&folder, run, step);
            let mut exact = cut(run, &installed);
            check(obs.flux(), exact);
            assert!(obs.flux().radius < 9e-14);
            counts[0] += 1;
            if run == Run::Inclusion {
                let background = frame(&root, Run::Uniform, step);
                let other = table
                    .observe(Run::Uniform, entry, &background, &mut meter())
                    .unwrap();
                let delta = obs.inclusion_minus_uniform(&other).unwrap();
                exact
                    .sub_exact(&cut(Run::Uniform, &faces(&folder, Run::Uniform, step)))
                    .unwrap();
                check(delta, exact);
                if delta.center.abs() > peak.1.abs() {
                    peak = (step, delta.center);
                }
                if step == 20 {
                    assert_eq!(delta.center, -5.213_107_420_177_681e-5);
                    assert!(delta.radius < 5.71e-14);
                }
                counts[1] += 1;
            }
        }
    }
    assert_eq!(counts, [129, 21]);
    assert_eq!(peak, (17, -0.000_888_187_899_310_700_5));
    println!("129 native cuts and 21 contrasts within bounds, peak {peak:?}");
}

#[test]
#[ignore = "set FUSION_HALL_DIR and FUSION_CT_DIR to the verified recording and native reference roots"]
fn sixty_three_packet_samples_restore_all_periodic_faces_within_the_bound() {
    use fusion::mhd::{MAX_PIN_BYTES, PacketPins};
    let root = PathBuf::from(std::env::var_os("FUSION_HALL_DIR").unwrap());
    let reference = PathBuf::from(std::env::var_os("FUSION_CT_DIR").unwrap());
    let samples = read(&reference.join("results/packet-anchors.csv"), MAX_PIN_BYTES);
    let pins = PacketPins::decode(&samples, &mut meter()).unwrap();
    let table = ledger(&root, Run::Alfven);
    let mut largest = ExactSum64::ZERO;
    let mut display_bound = 0_f64;
    let mut largest_bound = 0_f64;
    let mut count = 0;
    for run in [Run::Alfven, Run::Uniform, Run::Inclusion] {
        let pvd = read(&directory(&root, run).join("series.pvd"), MAX_SERIES_BYTES);
        let series = Series::decode(&pvd, &mut meter()).unwrap();
        for step in 0..run.frames() {
            let entry = series.frames()[usize::from(step)];
            let image = frame(&root, run, step);
            let obs = table.observe(run, entry, &image, &mut meter()).unwrap();
            let installed = faces(&reference.join("native"), run, step);
            let recovered = pins.recover(&obs, &mut meter()).unwrap();
            let radius = ExactSum64::from_f64(recovered.max_error()).unwrap();
            largest_bound = largest_bound.max(recovered.max_error());
            let predicted = recovered.lower_faces();
            assert_eq!(predicted.len(), installed.len());
            let display = recovered.display(&mut meter()).unwrap();
            display_bound = display_bound.max(display.max_error());
            super::face_check::verify(&image, display.face_fluxes(), display.max_error());
            let mut largest_shift = ExactSum64::ZERO;
            let mut offset = 0;
            for (d, [w, h, l]) in [[33, 16, 16], [32, 17, 16], [32, 16, 17]]
                .into_iter()
                .enumerate()
            {
                for z in 0..16 {
                    for y in 0..16 {
                        for x in 0..32 {
                            let stored =
                                f64::from(display.face_fluxes()[offset + x + w * (y + h * z)]);
                            let i = x + 32 * (y + 16 * z);
                            let difference = |v: f64| {
                                let mut delta = ExactSum64::from_f64(v).unwrap();
                                delta.sub(stored).unwrap();
                                if delta.is_negative() {
                                    delta.negate().unwrap();
                                }
                                delta
                            };
                            largest_shift = largest_shift.max(difference(predicted[i][d]));
                            assert!(
                                difference(installed[i][d]).to_f64_bounds().1
                                    <= display.max_error()
                            );
                        }
                    }
                }
                offset += w * h * l;
            }
            assert_eq!(
                largest_shift.to_f64_bounds().1,
                display.display_displacement()
            );
            for (a, b) in predicted.iter().flatten().zip(installed.iter().flatten()) {
                let mut error = ExactSum64::from_f64(*a).unwrap();
                error.sub(*b).unwrap();
                if error.is_negative() {
                    error.negate().unwrap();
                }
                assert!(error <= radius);
                largest = largest.max(error);
                count += 1;
            }
            for k in 0..16 {
                assert_eq!(installed[k * 512][1], predicted[k * 512][1]);
                assert_eq!(installed[k * 32][2], predicted[k * 32][2]);
            }
            for i in 1..32 {
                assert_eq!(installed[i][1], predicted[i][1]);
            }
        }
    }
    assert_eq!(count, 1_548_288);
    assert!(largest.to_f64_bounds().1 < 5.33e-15);
    assert!(largest_bound < 2e-12);
    println!("largest closed-display face bound {display_bound:e} Wb");
    assert!(display_bound < 1e-6);
    println!(
        "{count} recovered packet faces, peak error {:e} Wb, largest bound {largest_bound:e} Wb",
        largest.to_f64_bounds().1
    );
}
