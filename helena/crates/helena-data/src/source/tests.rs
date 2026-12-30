use helena::manifest::RawDatasetItem;
use helena::{Error, ItemPath, Manifest, RawDatasetManifest, SourceKind};
use proptest::prelude::*;

use super::parse::{parse_matrix, parse_vector};
use super::*;

fn finite_f32() -> impl Strategy<Value = f32> {
    any::<f32>().prop_filter("finite", |x| x.is_finite())
}

/// Build a validated embeddings manifest over `(id, source_path)` pairs.
fn embeddings_manifest(items: &[(&str, &str)]) -> Manifest {
    RawDatasetManifest {
        dataset_id: "d".into(),
        version: "1.0.0".into(),
        source_type: SourceKind::Embeddings,
        paired_audio: false,
        sample_rate: 44_100,
        items: items
            .iter()
            .map(|(id, path)| RawDatasetItem {
                id: (*id).into(),
                source_path: ItemPath::new(*path).unwrap(),
                audio_path: None,
                duration_seconds: None,
                metadata: Default::default(),
            })
            .collect(),
    }
    .validate()
    .expect("valid manifest")
}

#[test]
fn for_kind_selects_a_reader_for_every_kind() {
    assert_eq!(
        BuiltinReader::for_kind(SourceKind::Tabular),
        BuiltinReader::Tabular
    );
    assert_eq!(
        BuiltinReader::for_kind(SourceKind::TimeSeries),
        BuiltinReader::TimeSeries
    );
    assert_eq!(
        BuiltinReader::for_kind(SourceKind::Embeddings),
        BuiltinReader::Embedding
    );
}

#[test]
fn reads_embedding_vector() {
    let t = BuiltinReader::Embedding
        .read_item(b"[1.0, 2.0, 3.0]")
        .unwrap();
    assert_eq!(t.shape(), &[3]);
    assert_eq!(t.data(), &[1.0, 2.0, 3.0]);
}

#[test]
fn reads_time_series_matrix() {
    let t = BuiltinReader::TimeSeries
        .read_item(b"[[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]")
        .unwrap();
    assert_eq!(t.shape(), &[3, 2]);
    assert_eq!(t.data(), &[1.0, 2.0, 3.0, 4.0, 5.0, 6.0]);
}

#[test]
fn rejects_empty_and_ragged_and_nonfinite() {
    assert!(BuiltinReader::Tabular.read_item(b"[]").is_err());
    assert!(BuiltinReader::TimeSeries.read_item(b"[]").is_err());
    assert!(
        BuiltinReader::TimeSeries
            .read_item(b"[[1.0, 2.0], [3.0]]")
            .is_err()
    );
    // `1e40` parses as a finite f64 but overflows f32 to infinity, so the
    // finiteness gate (not the JSON parser) rejects it.
    assert!(matches!(
        BuiltinReader::Embedding.read_item(b"[1.0, 1e40]"),
        Err(Error::NonFinite { .. })
    ));
}

#[test]
fn reads_a_manifest_batch_from_disk() {
    let dir = std::env::temp_dir().join("helena_source_batch_test");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.json"), b"[1.0, 2.0]").unwrap();
    std::fs::write(dir.join("b.json"), b"[3.0, 4.0]").unwrap();

    let manifest = embeddings_manifest(&[("a", "a.json"), ("b", "b.json")]);

    let batch = read_source_batch(&manifest, &dir).unwrap();
    assert_eq!(batch.len(), 2);
    assert_eq!(batch.items()[0].data(), &[1.0, 2.0]);
    assert_eq!(batch.items()[1].data(), &[3.0, 4.0]);

    let _ = std::fs::remove_dir_all(&dir);
}

// The old `read_source_batch_rejects_manifest_path_escape` test is deleted:
// path confinement is now carried by `ItemPath`, which rejects an escaping
// string at the serde/validation gate, so a `Manifest` holding `../outside.json`
// is unrepresentable and cannot reach `read_source_batch`. The confinement is
// exercised by `helena::manifest`'s own `ItemPath` tests; re-proving it here
// would require constructing an invalid manifest, which no longer type-checks.

proptest! {
    #[test]
    fn vector_round_trips(values in proptest::collection::vec(finite_f32(), 1..16)) {
        let json = serde_json::to_vec(&values).unwrap();
        let t = parse_vector(&json).unwrap();
        prop_assert_eq!(t.shape(), &[values.len()]);
        prop_assert_eq!(t.data(), &values[..]);
    }

    #[test]
    fn matrix_round_trips(
        (steps, channels) in (1usize..6, 1usize..6),
        seed in any::<u64>(),
    ) {
        let rows: Vec<Vec<f32>> = (0..steps)
            .map(|r| {
                (0..channels)
                    .map(|c| ((seed ^ (r * channels + c) as u64) % 97) as f32)
                    .collect()
            })
            .collect();
        let json = serde_json::to_vec(&rows).unwrap();
        let t = parse_matrix(&json).unwrap();
        prop_assert_eq!(t.shape(), &[steps, channels]);
        let flat: Vec<f32> = rows.into_iter().flatten().collect();
        prop_assert_eq!(t.data(), &flat[..]);
    }

    #[test]
    fn ragged_matrix_is_rejected(
        first in 1usize..6,
        second in 1usize..6,
    ) {
        prop_assume!(first != second);
        let rows = vec![vec![0.0f32; first], vec![0.0f32; second]];
        let json = serde_json::to_vec(&rows).unwrap();
        prop_assert!(parse_matrix(&json).is_err());
    }
}
