//! Recorded telemetry admission and independent signed-cut identities.

#[path = "support/pins.rs"]
mod pins;

use fusion::mhd::{Frame, Ledger, MAX_LEDGER_BYTES, ObservationError, Run, Series};
use hce::{WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;
use std::fmt::Write;

fn meter() -> WorkMeter {
    WorkMeter::new(WorkBudget::UNBOUNDED)
}

const HEADER: &str = "case,d_H_outer,d_H_target,peak_Bz_T,target_magnetic_J,downstream_magnetic_J,rotation_x,Bz_origin_T,step,time_s,peak_cell_J_A_m2,max_abs_p_Pa,max_div_B_Wb,max_div_u_m3_s,kinetic_J,magnetic_J,viscous_J,ohmic_J,defect_J,pairing_J,velocity_residual_m_s,magnetic_residual_Wb,segment_defect_J,native_ct_work";

fn table(ceiling: &str) -> String {
    let mut ledger = format!("{HEADER}\n");
    for run in ["alfven,0,0", "uniform,1.5,1.5", "inclusion,1.5,3"] {
        for step in 0..21 {
            writeln!(
                ledger,
                "{run},0,0,0,0,0,{step},{},0,0,{ceiling},0,0,4096,0,0,0,0,0,0,0,disabled",
                f64::from(step) * 0.25
            )
            .unwrap();
        }
    }
    ledger
}

fn collection(file: &str, time: f64) -> String {
    format!(
        r#"<?xml version="1.0"?>
<VTKFile type="Collection" version="0.1" byte_order="LittleEndian">
<Collection>
<DataSet timestep="0" group="" part="0" file="frame-0000.vti"/>
<DataSet timestep="{time}" group="" part="0" file="{file}"/>
</Collection>
</VTKFile>
"#
    )
}

fn packet(sample: impl Fn(usize, usize, usize) -> [f64; 3]) -> Frame {
    image(Run::Uniform, sample)
}

fn image(run: Run, sample: impl Fn(usize, usize, usize) -> [f64; 3]) -> Frame {
    let [nx, ny, nz] = run.extents().map(|n| n as usize);
    let mut xml = format!(
        r#"<?xml version="1.0"?>
<VTKFile type="ImageData" version="0.1" byte_order="LittleEndian">
<ImageData WholeExtent="0 {nx} 0 {ny} 0 {nz}" Origin="0 0 0" Spacing="1 1 1">
<Piece Extent="0 {nx} 0 {ny} 0 {nz}">
<CellData>
<DataArray type="Float64" Name="magnetic_field" NumberOfComponents="3" format="ascii">"#,
    );
    for z in 0..nz {
        for y in 0..ny {
            for x in 0..nx {
                let [a, b, c] = sample(x, y, z);
                write!(xml, "{a:e} {b:e} {c:e} ").unwrap();
            }
        }
    }
    writeln!(xml, "</DataArray>").unwrap();
    for name in ["pressure", "current_density_magnitude"] {
        writeln!(xml, r#"<DataArray type="Float64" Name="{name}" NumberOfComponents="1" format="ascii">{}</DataArray>"#,"0 ".repeat(nx*ny*nz)).unwrap();
    }
    xml.push_str("</CellData>\n</Piece>\n</ImageData>\n</VTKFile>\n");
    Frame::decode(xml.as_bytes(), &mut meter()).unwrap()
}

#[test]
fn invalid_records_cannot_leave_a_usable_prefix() {
    let csv = table("1e-15");
    let mut none = WorkMeter::new(WorkBudget::ZERO);
    assert!(matches!(
        Ledger::decode(csv.as_bytes(), &mut none),
        Err(ObservationError::Budget(_))
    ));
    assert_eq!(none.used(), WorkUsage::ZERO);
    for invalid in [
        " ".repeat(MAX_LEDGER_BYTES + 1),
        format!("{csv}\n"),
        csv.lines().take(63).collect::<Vec<_>>().join("\n"),
        csv.replace("inclusion,1.5,3", "uniform,1.5,1.5"),
        csv.replace(",20,5,", ",19,4.75,"),
        csv.replace(",20,5,", ",20,4.75,"),
        csv.replace("1e-15", "-1e-15"),
        csv.replace("1e-15", "1e-1000"),
        csv.replace("1e-15", "NaN"),
        csv.replace("4096", "inf"),
        csv.replace("disabled", "verified"),
    ] {
        assert!(Ledger::decode(invalid.as_bytes(), &mut meter()).is_err());
    }
}

fn sheet_table(ceiling: &str) -> String {
    let common = HEADER.split_once("step,time_s,").unwrap().1;
    let mut csv = format!(
        "case,d_H,peak_Bz_T,quadrupole_T,odd_defect,psi_Wb,delta_psi_Wb,axial_y_Wb2,Bz_origin_T,step,time_s,{common}\n"
    );
    for run in ["resistive,0", "hall,3"] {
        for step in 0..33 {
            writeln!(
                csv,
                "{run},0,0,0,0,0,0,0,{step},{},0,0,{ceiling},0,0,0,0,0,0,0,0,0,0,disabled",
                f64::from(step) * 0.25
            )
            .unwrap();
        }
    }
    csv
}

#[test]
fn the_resistive_sheet_is_a_signed_planar_null() {
    let csv = sheet_table("0");
    Ledger::decode(csv.as_bytes(), &mut meter()).unwrap();
    for bad in [
        csv.replacen("resistive,0,0,", "resistive,0,5e-324,", 1),
        csv.replacen("hall,3,0,0,0,0,0,0,0,", "hall,3,0,0,0,0,0,0,-1,", 1),
    ] {
        assert!(matches!(
            Ledger::decode(bad.as_bytes(), &mut meter()),
            Err(ObservationError::Row(_))
        ));
    }
}

#[test]
fn alternating_native_faces_reach_the_imbalance_term_on_both_cuts() {
    let pvd = collection("frame-0001.vti", 0.25);
    let series = Series::decode(pvd.as_bytes(), &mut meter()).unwrap();
    let height = 2_f64.powi(-40);
    let face = |i: usize| if i.is_multiple_of(2) { height } else { -height };
    let ceiling = (face(0) - face(1)).to_string();
    for (run, csv, native) in [
        (Run::Hall, sheet_table(&ceiling), -32. * face(16)),
        (Run::Uniform, table(&ceiling), 16. * face(28)),
    ] {
        let ledger = Ledger::decode(csv.as_bytes(), &mut meter()).unwrap();
        // Only the normal field is nonzero. All of its face means vanish.
        let frame = image(run, |x, y, _| {
            let mut v = [0.; 3];
            let d = usize::from(run.is_sheet());
            let i = [x, y][d];
            v[d] = (face(i) + face(i + 1)) * 0.5;
            v
        });
        let obs = ledger
            .observe(run, series.frames()[0], &frame, &mut meter())
            .unwrap();
        let cut = obs.flux();
        assert_eq!(cut.center, 0.);
        // A positive half-ulp allowance survives outward rounding.
        assert_eq!(cut.radius, native.abs().next_up());
    }
}

#[test]
fn readout_rejects_wrong_keys_summaries_and_insufficient_work() {
    let ledger = Ledger::decode(table("0").as_bytes(), &mut meter()).unwrap();
    let field = packet(|_, _, _| [0.; 3]);
    for (file, t, run) in [
        ("frame-0001.vti", 0.25, Run::Hall),
        ("frame-0002.vti", 0.25, Run::Uniform),
        ("frame-1.vti", 0.25, Run::Uniform),
        ("frame-0021.vti", 5.25, Run::Uniform),
    ] {
        let pvd = collection(file, t);
        let series = Series::decode(pvd.as_bytes(), &mut meter()).unwrap();
        assert!(matches!(
            ledger.observe(run, series.frames()[1], &field, &mut meter()),
            Err(ObservationError::Identity)
        ));
    }
    let pvd = collection("frame-0001.vti", 0.25);
    let series = Series::decode(pvd.as_bytes(), &mut meter()).unwrap();
    let entry = series.frames()[0];
    let mut short = WorkMeter::new(WorkBudget::new(5 * 8192 + 48, 2, 8192 + 47));
    assert!(matches!(
        ledger.observe(Run::Uniform, entry, &field, &mut short),
        Err(ObservationError::Budget(_))
    ));
    assert_eq!(short.used(), WorkUsage::ZERO);
    let stale = packet(|_, _, _| [0., 0., 1.]);
    assert!(matches!(
        ledger.observe(Run::Uniform, entry, &stale, &mut meter()),
        Err(ObservationError::Samples)
    ));
    let zero = ledger
        .observe(Run::Uniform, entry, &field, &mut meter())
        .unwrap();
    assert_eq!(zero.flux().radius, f64::from_bits(24));
    assert!(!zero.report().reported_paired);
}

#[test]
fn pair_the_unrounded_estimates_and_reject_swapped_or_stale_runs() {
    let ledger = Ledger::decode(table("0").as_bytes(), &mut meter()).unwrap();
    let pvd = collection("frame-0001.vti", 0.25);
    let series = Series::decode(pvd.as_bytes(), &mut meter()).unwrap();
    let unit = packet(|_, _, _| [1., 0., 0.]);
    let shifted = packet(|x, y, z| {
        [
            if [x, y, z] == [28, 6, 6] {
                1_f64.next_up()
            } else {
                1.
            },
            0.,
            0.,
        ]
    });
    let observe = |run, i, frame| {
        ledger
            .observe(run, series.frames()[i], frame, &mut meter())
            .unwrap()
    };
    let a = observe(Run::Inclusion, 0, &shifted);
    let b = observe(Run::Uniform, 0, &unit);
    let c = observe(Run::Uniform, 1, &unit);
    assert_eq!(a.flux().center, b.flux().center);
    let difference = a.inclusion_minus_uniform(&b).unwrap();
    assert_eq!(difference.center, f64::EPSILON);
    assert_eq!(difference.radius, (16. * f64::EPSILON).next_up());
    assert_eq!(b.inclusion_minus_uniform(&a), None);
    assert_eq!(a.inclusion_minus_uniform(&c), None);
    assert_eq!(a.inclusion_minus_uniform(&a), None);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]
    #[test]
    fn signed_packet_cut_matches_flux_of_a_periodic_curl(
        data in proptest::collection::vec(-512_i16..512,67)
    ) {
        let a = |x:usize,y:usize,z:usize| f64::from(data[(x%32+32*(y%16+16*(z%16)))%67])/1024.;
        let bx = |x,y,z| a(x,y+1,z)-a(x,y,z);
        let by = |x,y,z| a(x,y,z)-a(x+1,y,z);
        let field=packet(|x,y,z|[0.5*(bx(x,y,z)+bx(x+1,y,z)),0.5*(by(x,y,z)+by(x,y+1,z)),0.]);
        let ledger=Ledger::decode(table("0").as_bytes(),&mut meter()).unwrap();
        let pvd=collection("frame-0001.vti",0.25);
        let series=Series::decode(pvd.as_bytes(),&mut meter()).unwrap();
        let obs = ledger.observe(Run::Inclusion,series.frames()[1],&field,&mut meter()).unwrap();
        let target=(6..10).map(|z|a(28,10,z)-a(28,6,z)).sum::<f64>();
        prop_assert_eq!(obs.flux().center,target);
    }

    #[test]
    fn non_numeric_or_negative_divergence_is_rejected(word in "-[1-9][0-9]{0,12}|[a-zA-Z!]{1,12}") {
        prop_assert!(Ledger::decode(table(&word).as_bytes(),&mut meter()).is_err());
    }
}
