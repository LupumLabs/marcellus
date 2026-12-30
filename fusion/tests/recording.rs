//! Corpus and mutation tests for the recording boundary.
use fusion::mhd::{
    Frame, MAX_FIELDS, MAX_FRAMES, MAX_IMAGE_BYTES, MAX_SERIES_BYTES, MAX_VALUES, RecordError,
    Samples, Series,
};
use hce::{WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;

fn meter() -> WorkMeter {
    WorkMeter::new(WorkBudget::UNBOUNDED)
}

fn collection(entries: &[(&str, &str)]) -> String {
    let mut out = String::from(
        "<?xml version=\"1.0\"?>\n<VTKFile type=\"Collection\" version=\"0.1\" byte_order=\"LittleEndian\">\n<Collection>\n",
    );
    for (time, name) in entries {
        out.push_str(&format!(
            "<DataSet timestep=\"{time}\" group=\"\" part=\"0\" file=\"{name}\"/>\n"
        ));
    }
    out.push_str("</Collection>\n</VTKFile>\n");
    out
}

fn image(n: u32, binary: bool, arrays: &[(&str, usize, &str)]) -> String {
    let format = if binary { "binary" } else { "ascii" };
    let header = if binary {
        " header_type=\"UInt32\""
    } else {
        ""
    };
    let mut out = format!(
        r#"<?xml version="1.0"?>
<VTKFile type="ImageData" version="0.1" byte_order="LittleEndian"{header}>
  <ImageData WholeExtent="0 {n} 0 1 0 1" Origin="-2.5 0 0" Spacing="0.25 1 1">
    <Piece Extent="0 {n} 0 1 0 1">
      <CellData>
"#
    );
    for (name, count, values) in arrays {
        out.push_str(&format!(r#"        <DataArray type="Float64" Name="{name}" NumberOfComponents="{count}" format="{format}">{values}</DataArray>
"#));
    }
    out.push_str("      </CellData>\n    </Piece>\n  </ImageData>\n</VTKFile>\n");
    out
}

#[test]
fn collection_preserves_order_and_seeks_without_overflow_or_false_ties() {
    let text = collection(&[("-1e308", "lo.vti"), ("1e308", "hi.vti")]);
    let series = Series::decode(text.as_bytes(), &mut meter()).unwrap();
    assert_eq!(series.nearest(1.).unwrap().file(), "hi.vti");
    assert_eq!(series.nearest(0.).unwrap().file(), "lo.vti");
    assert!(series.nearest(f64::NAN).is_none());
    let entries: Vec<_> = (0..=MAX_FRAMES).map(|i| i.to_string()).collect();
    let names: Vec<_> = entries.iter().map(|n| (n.as_str(), "f.vti")).collect();
    assert!(Series::decode(collection(&names[..MAX_FRAMES]).as_bytes(), &mut meter()).is_ok());
    assert!(matches!(
        Series::decode(collection(&names).as_bytes(), &mut meter()),
        Err(RecordError::Frames)
    ));
}

#[test]
fn collection_rejects_escape_spelling_multipart_timestamps_and_excess_bytes() {
    for file in [
        "",
        ".vti",
        ".hidden.vti",
        "../field.vti",
        "a/b.vti",
        r"a\b.vti",
        "C:field.vti",
        "field%2fv.vti",
        "field&#47;v.vti",
        "field.vti\0",
        "a.vti\"/>\n<!ENTITY x \"hidden",
    ] {
        let text = collection(&[("0", file)]);
        assert!(Series::decode(text.as_bytes(), &mut meter()).is_err());
    }
    for time in ["-0", "-1", "NaN", "inf", "1e9999", "1e-9999"] {
        let text = collection(&[("0", "a.vti"), (time, "b.vti")]);
        assert!(matches!(
            Series::decode(text.as_bytes(), &mut meter()),
            Err(RecordError::Time(5))
        ));
    }
    let part = collection(&[("0", "a.vti")]).replace("part=\"0\"", "part=\"1\"");
    assert!(Series::decode(part.as_bytes(), &mut meter()).is_err());
    let mut zero = WorkMeter::new(WorkBudget::ZERO);
    assert!(matches!(
        Series::decode(&vec![0; MAX_SERIES_BYTES + 1], &mut zero),
        Err(RecordError::Bytes)
    ));
    assert_eq!(zero.used(), WorkUsage::ZERO);
}

const VECTOR: &str = "GAAAAAAAAAAAAPA/AAAAAAAAAEAAAAAAAAAIQA==";

#[test]
fn binary_and_ascii_share_the_same_checked_interleaved_layout() {
    for input in [
        image(
            1,
            true,
            &[
                ("pressure", 1, "CAAAAAAAAAAAAOA/"),
                ("magnetic_field", 3, VECTOR),
            ],
        ),
        image(
            1,
            false,
            &[("pressure", 1, "0.5"), ("magnetic_field", 3, "1 2 3")],
        ),
    ] {
        let mut exact = WorkMeter::new(WorkBudget::new((input.len() as u64).div_ceil(8), 4, 7));
        let frame = Frame::decode(input.as_bytes(), &mut exact).unwrap();
        assert_eq!(frame.grid().extents(), [1, 1, 1]);
        assert_eq!(frame.origin(), [-2.5, 0., 0.]);
        assert_eq!(frame.spacing(), [0.25, 1., 1.]);
        assert!(matches!(
            frame.samples("pressure"),
            Some(Samples::Scalar([0.5]))
        ));
        assert!(matches!(
            frame.samples("magnetic_field"),
            Some(Samples::Vector([[1., 2., 3.]]))
        ));
        assert!(frame.samples("velocity").is_none());
        assert_eq!(exact.remaining(), WorkUsage::ZERO);
        let mut short = WorkMeter::new(WorkBudget::new(u64::MAX, 4, 6));
        assert!(matches!(
            Frame::decode(input.as_bytes(), &mut short),
            Err(RecordError::Budget(_))
        ));
        assert_eq!(short.used().actions, 4);
    }
    let pair = image(2, true, &[("Bz", 1, "EAAAAAAAAAAAAPA/AAAAAAAAAMA=")]);
    assert!(matches!(
        Frame::decode(pair.as_bytes(), &mut meter())
            .unwrap()
            .samples("Bz"),
        Some(Samples::Scalar([1., -2.]))
    ));
}

#[test]
fn nonfinite_samples_identify_the_same_field_in_both_encodings() {
    for (token, value) in [
        ("NaN", f64::NAN),
        ("inf", f64::INFINITY),
        ("-inf", f64::NEG_INFINITY),
        ("1e9999", f64::INFINITY),
    ] {
        let binary = encode(&[value.to_bits()]);
        for input in [
            image(1, true, &[("v", 3, VECTOR), ("p", 1, &binary)]),
            image(1, false, &[("v", 3, "1 2 3"), ("p", 1, token)]),
        ] {
            assert!(matches!(
                Frame::decode(input.as_bytes(), &mut meter()),
                Err(RecordError::NonFinite(1))
            ));
        }
    }
    for token in ["NaNtail", "1e-9999", "--1"] {
        let input = image(1, false, &[("p", 1, token)]);
        assert!(matches!(
            Frame::decode(input.as_bytes(), &mut meter()),
            Err(RecordError::Payload(0))
        ));
    }
}

#[test]
fn image_byte_admission_precedes_work_or_parsing() {
    let mut zero = WorkMeter::new(WorkBudget::ZERO);
    assert!(matches!(
        Frame::decode(&vec![0; MAX_IMAGE_BYTES + 1], &mut zero),
        Err(RecordError::Bytes)
    ));
    assert_eq!(zero.used(), WorkUsage::ZERO);
}

#[test]
fn values_are_limited_across_fields_before_charging_the_next_array() {
    let scalar = "0 ".repeat(64 * 64 * 64);
    let vector = scalar.repeat(3);
    let fields = [
        ("b", 3, vector.as_str()),
        ("u", 3, vector.as_str()),
        ("j", 1, scalar.as_str()),
        ("p", 1, scalar.as_str()),
        ("extra", 1, scalar.as_str()),
    ];
    for count in [4, 5] {
        let input = image(64, false, &fields[..count]).replace("0 64 0 1 0 1", "0 64 0 64 0 64");
        let mut work = WorkMeter::new(WorkBudget::new(
            (input.len() as u64).div_ceil(8),
            6,
            3 * 64 + MAX_VALUES as u64,
        ));
        let frame = Frame::decode(input.as_bytes(), &mut work);
        if count == 4 {
            let frame = frame.unwrap();
            assert!(
                matches!(frame.samples("p"), Some(Samples::Scalar(v)) if v.len() == 64 * 64 * 64)
            );
        } else {
            assert!(matches!(frame, Err(RecordError::Values)));
        }
        assert_eq!(work.remaining(), WorkUsage::ZERO);
    }
}

#[test]
fn refuses_malformed_xml_grid_counts_and_noncanonical_payloads() {
    let good = image(1, true, &[("B", 3, VECTOR)]);
    for input in [
        good.replace("WholeExtent=\"0 1", "WholeExtent=\"0 2"),
        good.replace("Spacing=\"0.25", "Spacing=\"NaN"),
        good.replace("Spacing=\"0.25", "Spacing=\"0"),
        good.replace("0 1 0 1", "0\u{c}1 0 1"),
        good.replace("0 1 0 1", "0\u{b}1 0 1"),
        good.replace("LittleEndian", "BigEndian"),
        good.replace("Float64", "Float32"),
        good.replace("CellData", "PointData"),
        good.replace("QA==", "QB=="),
        good.replace("QA==", "QA=A"),
        good.replace("QA==", "QA="),
        good.replace("GAAA", "HAAA"),
        good.replace("</Piece>", ""),
        format!("{good}<tail/>"),
        image(u32::MAX, false, &[("x", 1, "0")]),
        image(1, false, &[("x", 1, "1"), ("x", 1, "0")]),
        image(1, false, &[("v", 3, "0 1 2 3")]),
        image(1, false, &[("v", 1, "-1e-999")]),
        image(1, true, &[("v", 1, "CAAAAAAAAAAAAPh/")]),
    ] {
        assert!(Frame::decode(input.as_bytes(), &mut meter()).is_err());
    }
    let names: Vec<_> = (0..=MAX_FIELDS).map(|i| format!("f{i}")).collect();
    let arrays: Vec<_> = names.iter().map(|n| (n.as_str(), 1, "0")).collect();
    assert!(matches!(
        Frame::decode(image(1, false, &arrays).as_bytes(), &mut meter()),
        Err(RecordError::Fields)
    ));
}

#[test]
fn a_grid_must_distinguish_both_boundaries_and_every_cell_center() {
    let grid = image(4, false, &[("x", 1, "1 2 3 4")]).replace("-2.5 0 0", "9007199254740992 0 0");
    for spacing in ["1.5", "2", "3"] {
        let input = grid.replace("0.25 1 1", &format!("{spacing} 1 1"));
        assert!(matches!(
            Frame::decode(input.as_bytes(), &mut meter()),
            Err(RecordError::Grid)
        ));
    }
    let exact = grid.replace("0.25 1 1", "4 1 1");
    assert!(Frame::decode(exact.as_bytes(), &mut meter()).is_ok());
}

fn encode(bits: &[u64]) -> String {
    const SYMBOLS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let len = u32::try_from(bits.len() * 8).unwrap().to_le_bytes();
    let mut text = String::new();
    let mut buffer = 0_u16;
    let mut pending = 0;
    for octet in len
        .into_iter()
        .chain(bits.iter().flat_map(|word| word.to_le_bytes()))
    {
        buffer = (buffer << 8) | u16::from(octet);
        pending += 8;
        while pending >= 6 {
            pending -= 6;
            text.push(char::from(SYMBOLS[usize::from((buffer >> pending) & 63)]));
        }
    }
    if pending > 0 {
        text.push(char::from(
            SYMBOLS[usize::from((buffer << (6 - pending)) & 63)],
        ));
    }
    while !text.len().is_multiple_of(4) {
        text.push('=');
    }
    text
}

proptest! {
    #[test]
    fn arbitrary_binary_words_round_trip_or_refuse_the_whole_field(
        bits in proptest::collection::vec(any::<u64>(),1..=32)
    ){
        let encoded=encode(&bits);
        let text=image(bits.len() as u32,true,&[("x",1,&encoded)]);
        let frame=Frame::decode(text.as_bytes(), &mut meter());
        if bits.iter().all(|&x|f64::from_bits(x).is_finite()) {
            let frame=frame.unwrap();
            let Some(Samples::Scalar(actual))=frame.samples("x") else { unreachable!() };
            prop_assert_eq!(actual.iter().map(|v|v.to_bits()).collect::<Vec<_>>(),bits);
        } else {
            prop_assert!(matches!(frame, Err(RecordError::NonFinite(0))));
        }
    }

    #[test]
    fn finite_binary64_ascii_samples_round_trip(v in any::<f64>().prop_filter("finite", |v| v.is_finite())) {
        let text = image(1,false,&[("Bz",1,&v.to_string())]);
        let frame = Frame::decode(text.as_bytes(), &mut meter()).unwrap();
        let Some(Samples::Scalar([read])) = frame.samples("Bz") else { unreachable!() };
        prop_assert_eq!(read.to_bits(), v.to_bits());
    }

    #[test]
    fn no_directory_separator_can_become_a_frame_basename(left in "[a-z]{0,8}", right in "[a-z]{1,8}", sep in prop::sample::select(&['/', '\\', ':', '\0', '&'])) {
        let name = format!("{left}{sep}{right}.vti");
        let doc = collection(&[("0", &name)]);
        prop_assert!(Series::decode(doc.as_bytes(),&mut meter()).is_err());
    }

    #[test]
    fn mutated_recordings_fail_closed_without_panics(
        mutations in proptest::collection::vec((any::<usize>(), any::<u8>()),0..32),
        truncate in any::<bool>(),
    ) {
        for mut input in [image(1,true,&[("B",3,VECTOR)]).into_bytes(), collection(&[("0","a.vti")]).into_bytes()] {
            let len = input.len();
            for &(i,value) in &mutations { input[i%len] = value; }
            if truncate && !mutations.is_empty() { input.truncate(mutations[0].0%len); }
            if let Ok(frame) = Frame::decode(&input, &mut meter()) {
                prop_assert!(frame.spacing().iter().all(|&h| h>0. && h.is_finite()));
            }
            if let Ok(series) = Series::decode(&input, &mut meter()) {
                for entry in series.frames() {
                    prop_assert!(entry.time().is_finite());
                    prop_assert!(!entry.file().contains(['/', '\\', ':', '\0']));
                }
            }
        }
    }
}
