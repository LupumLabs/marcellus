//! Independent reconstruction of the undetectable unit-grid modes.

use super::{collection, meter, packet, table};
use fusion::mhd::{
    Ledger, MAX_PIN_BYTES, ObservationError, PacketPins, ReconstructionError, Run, Series,
};
use hce::{WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;
use std::fmt::Write;

// A unit test table uses three distinct, nonzero samples on the last
// frame of the last arm. Every other recorded face is zero.
fn lines() -> String {
    let mut csv = String::from("case,step,time_s");
    for (axis, n, stride, start) in [(1, 16, 512, 0), (2, 16, 32, 0), (1, 32, 1, 1)] {
        for i in start..n {
            write!(csv, ",{axis}_{}", i * stride).unwrap();
        }
    }
    csv.push('\n');
    for name in ["alfven", "uniform", "inclusion"] {
        for i in 0..21 {
            write!(csv, "{name},{i},{}", f64::from(i) * 0.25).unwrap();
            for j in 0..63 {
                csv.push_str(match (name, i, j) {
                    ("inclusion", 20, 0) => ",0x1.0000000000000p-2",
                    ("inclusion", 20, 20) => ",0x1.0000000000000p-3",
                    ("inclusion", 20, 62) => ",-0x1.0000000000000p-4",
                    _ => ",0x0.0p+0",
                });
            }
            csv.push('\n');
        }
    }
    csv
}

#[test]
fn incorrect_face_order_or_payload_refuses_the_entire_table() {
    let csv = lines();
    let mut denied = WorkMeter::new(WorkBudget::ZERO);
    assert!(matches!(
        PacketPins::decode(csv.as_bytes(), &mut denied),
        Err(ObservationError::Budget(_))
    ));
    assert_eq!(denied.used(), WorkUsage::ZERO);
    let mut exact = WorkMeter::new(WorkBudget::new((csv.len() as u64).div_ceil(8), 64, 63 * 63));
    PacketPins::decode(csv.as_bytes(), &mut exact).unwrap();
    for text in [
        " ".repeat(MAX_PIN_BYTES + 1),
        csv.replace("1_31", "1_30"),
        csv.replace("1_31", "1_031"),
        csv.replacen("1_31", "1_31,2_0", 1),
        csv.replacen("alfven,0,0,", "alfven,0,1e-600,", 1),
        csv.replace("p-4", "p-1023"),
        csv.lines().take(63).collect::<Vec<_>>().join("\n"),
        csv.replace("2_32,2_64", "2_64,2_32"),
        csv.replace("inclusion,20,5,", "inclusion,20,4,"),
        csv.replace("inclusion,20,5,", "uniform,20,5,"),
        csv.replace("p-4", "p+2"),
        csv.replace("-0x1.0000000000000p-4", "NaN"),
        format!("{csv}extra"),
    ] {
        assert!(PacketPins::decode(text.as_bytes(), &mut meter()).is_err());
    }
}

#[test]
fn hidden_corrections_preserve_cell_means_and_net_flux() {
    let pins = PacketPins::decode(lines().as_bytes(), &mut meter()).unwrap();
    let ledger = Ledger::decode(table("0").as_bytes(), &mut meter()).unwrap();
    let pvd = collection("frame-0020.vti", 5.);
    let series = Series::decode(pvd.as_bytes(), &mut meter()).unwrap();
    let image = packet(|_, _, _| [0.; 3]);
    let obs = ledger
        .observe(Run::Inclusion, series.frames()[1], &image, &mut meter())
        .unwrap();
    let mut none = WorkMeter::new(WorkBudget::ZERO);
    assert!(matches!(
        pins.recover(&obs, &mut none),
        Err(ReconstructionError::Budget(_))
    ));
    assert_eq!(none.used(), WorkUsage::ZERO);
    let mut short = WorkMeter::new(WorkBudget::new(6 * 8192 + 63, 34, 38 * 8192 + 62));
    assert!(matches!(
        pins.recover(&obs, &mut short),
        Err(ReconstructionError::Budget(_))
    ));
    assert_eq!(short.used(), WorkUsage::ZERO);
    let mut exact = WorkMeter::new(WorkBudget::new(6 * 8192 + 63, 34, 38 * 8192 + 63));
    let field = pins.recover(&obs, &mut exact).unwrap();
    assert!(matches!(
        field.display(&mut none),
        Err(ReconstructionError::Budget(_))
    ));
    assert_eq!(none.used(), WorkUsage::ZERO);
    let display = field.display(&mut meter()).unwrap();
    assert_eq!(display.display_displacement(), 0.);
    assert_eq!(display.max_error(), field.max_error());
    let v = field.lower_faces();
    assert_eq!(v[0][1], 0.25);
    assert_eq!(v[4 * 32][2], 0.125);
    assert_eq!(v[31][1], -0.0625);
    assert_eq!(field.max_error(), f64::from_bits(143));
    let at = |x: usize, y: usize, z: usize| v[(x % 32) + 32 * ((y % 16) + 16 * (z % 16))];
    for z in 0..16 {
        for y in 0..16 {
            for x in 0..32 {
                let lower = at(x, y, z);
                let upper = [at(x + 1, y, z)[0], at(x, y + 1, z)[1], at(x, y, z + 1)[2]];
                assert_eq!(lower, upper.map(|v| -v));
                assert_eq!(upper.iter().sum::<f64>() - lower.iter().sum::<f64>(), 0.);
            }
        }
    }
    assert_eq!(display.face_fluxes()[33 * 16 * 16], 0.25);
    let other = ledger
        .observe(Run::Uniform, series.frames()[1], &image, &mut meter())
        .unwrap();
    assert!(
        pins.recover(&other, &mut meter())
            .unwrap()
            .lower_faces()
            .iter()
            .all(|v| *v == [0.; 3])
    );
}

#[test]
fn the_guide_cannot_swallow_a_term_before_the_sample_correction() {
    let pins = PacketPins::decode(lines().as_bytes(), &mut meter()).unwrap();
    let ledger = Ledger::decode(table("0").as_bytes(), &mut meter()).unwrap();
    let pvd = collection("frame-0020.vti", 5.);
    let series = Series::decode(pvd.as_bytes(), &mut meter()).unwrap();
    let half_ulp = f64::EPSILON / 2.;
    let image = packet(|_, y, z| {
        let normal = match (y, z) {
            (0, 0) => 0.5 + half_ulp,
            (1, 0) => 0.5 - half_ulp,
            (_, 0) => 0.5,
            (_, 1) => 1.5,
            _ => 1.,
        };
        [normal, 0., 0.]
    });
    let obs = ledger
        .observe(Run::Inclusion, series.frames()[1], &image, &mut meter())
        .unwrap();
    let recovered = pins.recover(&obs, &mut meter()).unwrap();
    // Guide + half an ulp - 1/2 - 1/4, all in one sum.
    assert_eq!(recovered.lower_faces()[0][0], 0.25 + half_ulp);
}

#[test]
fn nonzero_means_retain_the_guide_and_enclose_a_hidden_imbalance() {
    let h = 2_f64.powi(-40);
    let pins = PacketPins::decode(lines().as_bytes(), &mut meter()).unwrap();
    let ledger = Ledger::decode(table(&(2. * h).to_string()).as_bytes(), &mut meter()).unwrap();
    let pvd = collection("frame-0001.vti", 0.25);
    let series = Series::decode(pvd.as_bytes(), &mut meter()).unwrap();
    let image = packet(|_, _, _| [h, 0., 0.]);
    let obs = ledger
        .observe(Run::Uniform, series.frames()[0], &image, &mut meter())
        .unwrap();
    let recovered = pins.recover(&obs, &mut meter()).unwrap();
    // Native x faces alternate between 2h and zero. Their means equal h,
    // the pins see neither, and each net has absolute value 2h.
    for (i, lower) in recovered.lower_faces().iter().enumerate() {
        let native = if i % 2 == 0 { 2. * h } else { 0. };
        assert_eq!(*lower, [h, 0., 0.]);
        assert!((native - lower[0]).abs() <= recovered.max_error());
    }
    let display = recovered.display(&mut meter()).unwrap();
    assert_eq!(display.display_displacement(), h);
    assert!(display.face_fluxes().iter().all(|&f| f == 0.));
    assert!(display.max_error() >= recovered.max_error() + h);
    assert!(display.max_error() >= 2. * h);
}

#[test]
fn recovery_requires_a_packet_and_checks_combined_magnitudes() {
    let pvd = collection("frame-0020.vti", 5.);
    let series = Series::decode(pvd.as_bytes(), &mut meter()).unwrap();
    let pins = PacketPins::decode(lines().replace("p-2", "p+1").as_bytes(), &mut meter()).unwrap();
    let shell = Ledger::decode(super::sheet_table("0").as_bytes(), &mut meter()).unwrap();
    let sheet = super::image(Run::Hall, |_, _, _| [0.; 3]);
    let mismatch = shell
        .observe(Run::Hall, series.frames()[1], &sheet, &mut meter())
        .unwrap();
    let mut none = WorkMeter::new(WorkBudget::ZERO);
    assert!(matches!(
        pins.recover(&mismatch, &mut none),
        Err(ReconstructionError::Grid)
    ));
    let ledger = Ledger::decode(table("0").as_bytes(), &mut meter()).unwrap();
    let image = packet(|_, _, _| [0.; 3]);
    let obs = ledger
        .observe(Run::Inclusion, series.frames()[1], &image, &mut meter())
        .unwrap();
    assert!(matches!(
        pins.recover(&obs, &mut meter()),
        Err(ReconstructionError::Range)
    ));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]
    #[test]
    fn an_omission_or_extra_column_never_yields_partial_pins(line in 0..64usize, col in 0..66usize, extra in any::<bool>()){
        let csv=lines();
        let mut rows:Vec<_>=csv.lines().map(String::from).collect();
        let updated={
            let mut words:Vec<_>=rows[line].split(',').collect();
            if extra { words.insert(col,words[col]); } else { words.remove(col); }
            words.join(",")
        };
        rows[line]=updated;
        prop_assert!(PacketPins::decode(rows.join("\n").as_bytes(),&mut meter()).is_err());
    }
}
