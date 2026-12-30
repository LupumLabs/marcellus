use super::*;

#[test]
fn compute_round_trips_through_json() {
    let m = manifest("time_series", true, vec![raw_item("a", Some(2.0), true)]);
    let batch = SourceBatch::new(vec![Tensor::new([4, 2], vec![1.0; 8]).unwrap()]);
    let profile = DatasetProfile::compute(&m, &batch);
    let back: DatasetProfile =
        serde_json::from_str(&serde_json::to_string(&profile).unwrap()).unwrap();
    assert_eq!(profile, back);
    assert_eq!(profile.dataset_id, "d");
    assert_eq!(profile.source_type, "time_series");
}
