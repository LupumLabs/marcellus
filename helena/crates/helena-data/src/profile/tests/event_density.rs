use super::*;

#[test]
fn event_density_steps_per_second_for_time_series() {
    let m = manifest(
        "time_series",
        false,
        vec![
            raw_item("a", Some(2.0), false),
            raw_item("b", Some(2.0), false),
        ],
    );
    let batch = SourceBatch::new(vec![
        Tensor::new([4, 1], vec![0.0; 4]).unwrap(),
        Tensor::new([6, 1], vec![0.0; 6]).unwrap(),
    ]);
    let p = event_density_profile(&m, &batch);
    assert_eq!(p.measured, 2);
    assert_eq!(p.skipped, 0);
    let s = p.steps_per_second.unwrap();
    assert_eq!(s.min, 2.0);
    assert_eq!(s.max, 3.0);
}

#[test]
fn event_density_skips_non_temporal_and_durationless() {
    let m = manifest(
        "tabular",
        false,
        vec![raw_item("a", Some(2.0), false), raw_item("b", None, false)],
    );
    let batch = SourceBatch::new(vec![
        Tensor::vector([1.0, 2.0]),
        Tensor::new([3, 1], vec![0.0; 3]).unwrap(),
    ]);
    let p = event_density_profile(&m, &batch);
    assert_eq!(p.measured, 0);
    assert_eq!(p.skipped, 2);
    assert!(p.steps_per_second.is_none());
}
