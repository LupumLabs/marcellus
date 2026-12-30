use super::*;

#[test]
fn alignment_counts_pairing_over_a_validated_manifest() {
    // A *paired* validated manifest cannot contain a missing-audio item (the
    // invariant moved to construction), so every paired item carries audio and
    // `missing_audio_when_paired` is structurally zero.
    let m = manifest(
        "time_series",
        true,
        vec![raw_item("a", Some(1.0), true), raw_item("b", None, true)],
    );
    let batch = SourceBatch::new(vec![Tensor::vector([0.0])]);
    let p = alignment_profile(&m, &batch);
    assert_eq!(p.manifest_items, 2);
    assert_eq!(p.source_items, 1);
    assert!(p.paired_audio);
    assert_eq!(p.with_audio_path, 2);
    assert_eq!(p.with_duration, 1);
    assert_eq!(p.missing_audio_when_paired, 0);
}

#[test]
fn alignment_unpaired_counts_audio_gaps_without_flagging() {
    // Unpaired manifests may freely mix audio-bearing and audio-less items;
    // `missing_audio_when_paired` never fires because the manifest is not paired.
    let m = manifest(
        "tabular",
        false,
        vec![raw_item("a", None, true), raw_item("b", None, false)],
    );
    let batch = SourceBatch::new(vec![Tensor::vector([0.0])]);
    let p = alignment_profile(&m, &batch);
    assert_eq!(p.missing_audio_when_paired, 0);
    assert_eq!(p.with_audio_path, 1);
}
