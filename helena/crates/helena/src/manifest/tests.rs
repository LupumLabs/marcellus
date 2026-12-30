use super::*;

#[test]
fn parses_prd_example() {
    let json = r#"{
        "dataset_id": "sensor_texture_demo_v1",
        "version": "1.0.0",
        "source_type": "time_series",
        "paired_audio": true,
        "sample_rate": 44100,
        "items": [
            {
                "id": "item_0001",
                "source_path": "source/item_0001.parquet",
                "audio_path": "audio/item_0001.wav",
                "duration_seconds": 10.0,
                "metadata": { "class": "normal", "split": "train" }
            }
        ]
    }"#;
    let raw = RawDatasetManifest::from_json_slice(json.as_bytes()).expect("parse");
    assert_eq!(raw.source_type, SourceKind::TimeSeries);
    let m = raw.validate().expect("validate");
    assert_eq!(m.items().len(), 1);
    assert_eq!(m.items()[0].id(), "item_0001");
    assert!(m.paired_audio());
    assert_eq!(m.sample_rate().get(), 44_100);
    assert_eq!(m.source_type(), SourceKind::TimeSeries);
}

#[test]
fn deny_unknown_fields_rejects_typos() {
    // A misplaced or misspelled key fails at parse, which let
    // the CLI drop its mirrored strict schema.
    let json = r#"{
        "dataset_id": "d", "version": "1.0.0", "source_type": "tabular",
        "sample_rate": 44100, "typo_field": true
    }"#;
    assert!(RawDatasetManifest::from_json_slice(json.as_bytes()).is_err());
}

#[test]
fn source_kind_serde_matches_historical_strings() {
    for (s, kind) in [
        ("tabular", SourceKind::Tabular),
        ("time_series", SourceKind::TimeSeries),
        ("embeddings", SourceKind::Embeddings),
    ] {
        let parsed: SourceKind = serde_json::from_str(&format!("\"{s}\"")).unwrap();
        assert_eq!(parsed, kind);
        assert_eq!(serde_json::to_string(&kind).unwrap(), format!("\"{s}\""));
    }
    // An unknown modality is a parse error, not a silent fallback.
    assert!(serde_json::from_str::<SourceKind>("\"midi\"").is_err());
}

fn valid_manifest() -> RawDatasetManifest {
    RawDatasetManifest {
        dataset_id: "d".into(),
        version: "1.0.0".into(),
        source_type: SourceKind::TimeSeries,
        paired_audio: true,
        sample_rate: 44_100,
        items: vec![RawDatasetItem {
            id: "item_0001".into(),
            source_path: ItemPath::new("source/item_0001.parquet").unwrap(),
            audio_path: Some(ItemPath::new("audio/item_0001.wav").unwrap()),
            duration_seconds: Some(10.0),
            metadata: Metadata::default(),
        }],
    }
}

#[test]
fn validate_accepts_a_well_formed_manifest() {
    assert!(valid_manifest().validate().is_ok());
}

#[test]
fn validate_rejects_zero_sample_rate() {
    let mut m = valid_manifest();
    m.sample_rate = 0;
    assert!(matches!(m.validate(), Err(Error::Validation(_))));
}

#[test]
fn validate_rejects_paired_item_without_audio() {
    let mut m = valid_manifest();
    m.items[0].audio_path = None;
    assert!(matches!(m.validate(), Err(Error::Validation(_))));
}

#[test]
fn validate_rejects_duplicate_ids() {
    let mut m = valid_manifest();
    let dup = m.items[0].clone();
    m.items.push(dup);
    assert!(matches!(m.validate(), Err(Error::Validation(_))));
}

#[test]
fn validate_rejects_nonpositive_duration() {
    let mut m = valid_manifest();
    m.items[0].duration_seconds = Some(0.0);
    assert!(matches!(m.validate(), Err(Error::Validation(_))));
}

#[test]
fn item_path_rejects_escapes() {
    // Parent-directory escape.
    assert!(ItemPath::new("../source.json").is_err());
    // A `..` buried mid-path.
    assert!(ItemPath::new("audio/../outside.wav").is_err());
    // Absolute path.
    assert!(ItemPath::new("/etc/passwd").is_err());
    // Empty.
    assert!(ItemPath::new("").is_err());
    // A bare current-directory reference reduces to no real component.
    assert!(ItemPath::new(".").is_err());
}

#[test]
fn validate_rejects_source_path_escape() {
    // Escaping paths fail at the serde/`ItemPath` gate, before validate.
    let json = r#"{
        "dataset_id": "d", "version": "1.0.0", "source_type": "time_series",
        "paired_audio": false, "sample_rate": 44100,
        "items": [{ "id": "a", "source_path": "../source.json" }]
    }"#;
    assert!(RawDatasetManifest::from_json_slice(json.as_bytes()).is_err());

    // An absolute source path likewise fails the gate.
    let abs = std::env::current_dir().unwrap().join("source.json");
    let json = format!(
        r#"{{ "dataset_id": "d", "version": "1.0.0", "source_type": "time_series",
             "paired_audio": false, "sample_rate": 44100,
             "items": [{{ "id": "a", "source_path": {:?} }}] }}"#,
        abs.to_string_lossy()
    );
    assert!(RawDatasetManifest::from_json_slice(json.as_bytes()).is_err());
}

#[test]
fn validate_rejects_audio_path_escape() {
    let json = r#"{
        "dataset_id": "d", "version": "1.0.0", "source_type": "time_series",
        "paired_audio": true, "sample_rate": 44100,
        "items": [{ "id": "a", "source_path": "source/a.json",
                    "audio_path": "audio/../outside.wav" }]
    }"#;
    assert!(RawDatasetManifest::from_json_slice(json.as_bytes()).is_err());
}

#[test]
fn validate_accepts_current_directory_components() {
    let mut m = valid_manifest();
    m.items[0].source_path = ItemPath::new("./source/item.json").unwrap();
    m.items[0].audio_path = Some(ItemPath::new("audio/./item.wav").unwrap());
    assert!(m.validate().is_ok());
}

#[test]
fn resolve_item_paths_are_root_relative() {
    let m = valid_manifest().validate().unwrap();
    let root = Path::new("/dataset");
    let item = &m.items()[0];
    assert_eq!(
        item.source_path().join(root),
        PathBuf::from("/dataset/source/item_0001.parquet")
    );
    assert_eq!(
        item.audio_path().unwrap().join(root),
        PathBuf::from("/dataset/audio/item_0001.wav")
    );
}

#[test]
fn validate_allows_unpaired_item_without_audio() {
    // `paired_audio = false` lifts the audio-path requirement.
    let mut m = valid_manifest();
    m.paired_audio = false;
    m.items[0].audio_path = None;
    assert!(m.validate().is_ok());
}
