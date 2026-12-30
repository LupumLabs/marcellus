use std::path::Path;

use helena::Error;
use serde::Deserialize;

use super::parse_config_bytes;

#[derive(Debug, Deserialize, PartialEq, Eq)]
struct Record {
    name: String,
    count: u32,
}

#[test]
fn parse_config_bytes_accepts_json() {
    let record: Record = parse_config_bytes(
        Path::new("record.json"),
        br#"{"name":"alpha","count":3}"#,
        "record",
    )
    .unwrap();

    assert_eq!(
        record,
        Record {
            name: "alpha".to_owned(),
            count: 3,
        }
    );
}

#[test]
fn parse_config_bytes_accepts_toml_and_extensionless_inputs() {
    let record: Record = parse_config_bytes(
        Path::new("record"),
        b"name = \"alpha\"\ncount = 3\n",
        "record",
    )
    .unwrap();

    assert_eq!(
        record,
        Record {
            name: "alpha".to_owned(),
            count: 3,
        }
    );
}

#[test]
fn parse_config_bytes_rejects_non_utf8_input() {
    let err = match parse_config_bytes::<Record>(Path::new("record.toml"), &[0xff], "record") {
        Ok(_) => panic!("non-UTF-8 input was accepted"),
        Err(err) => err,
    };

    assert!(matches!(err, Error::Validation(_)));
    assert!(err.to_string().contains("not valid UTF-8"));
}

#[test]
fn parse_config_bytes_rejects_unknown_extension() {
    let err = match parse_config_bytes::<Record>(Path::new("record.yaml"), b"", "record") {
        Ok(_) => panic!("unsupported extension was accepted"),
        Err(err) => err,
    };

    assert!(matches!(err, Error::Unsupported(_)));
    assert!(err.to_string().contains("expected .toml or .json"));
}
